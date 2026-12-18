module

public import SteklovLean.WeakW12CompactSmoothApprox
public import SteklovLean.WeakCompactScalarPairing

@[expose] public section

/-! # A common physical compact for weak fields and smooth approximations

The weak differential has compact support almost everywhere by scalar
uniqueness and an actual smooth cutoff. No pointwise locality is asserted for
arbitrary representatives of weak derivatives.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakCompactSupport
open WeakW12Carrier WeakW12Cutoff WeakW12Classical

section General
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  {rho : M → ℝ} {δ : ℝ}

/-- A compactly supported weak scalar has its actual differential zero almost
everywhere off one compact, obtained from the original geometry. -/
theorem exists_fields_support (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (v : Carrier I μ b rho δ) {S : Set M} (hS : IsCompact S)
    (hs : ∀ p, p ∉ S → (raw I μ b v).1 p = 0) :
    ∃ K : Set M, IsCompact K ∧ S ⊆ K ∧
      (∀ p, p ∉ K → (raw I μ b v).1 p = 0) ∧
      ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b), p ∉ K → (raw I μ b v).2 p = 0 := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK, hSK, _⟩ := exists_compact_between hS isOpen_univ (subset_univ S)
  obtain ⟨χ, hχone, hχzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hS.isClosed hSK
  have hχK : tsupport (χ : M → ℝ) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hn
    exact hp (hχzero p hn)
  have hχc : HasCompactSupport (χ : M → ℝ) := hK.of_isClosed_subset (isClosed_tsupport _) hχK
  let w := cutoffRaw I μ b χ.contMDiff hχc hrho hpos v
  have he : (raw I μ b w).1 = (raw I μ b v).1 := by
    funext p
    change χ p * (raw I μ b v).1 p = (raw I μ b v).1 p
    by_cases hp : p ∈ S
    · rw [(eventually_nhdsSet_iff_forall.mp hχone p hp).self_of_nhds, one_mul]
    · rw [hs p hp, mul_zero]
  have hg := (data I μ b w).weak.gradient_unique I μ b (data I μ b v).weak
    hrho.measurable hpos (2 * δ) (Eventually.of_forall fun p ↦ congrFun he p) 1
  rw [withDensity_one] at hg
  refine ⟨K, hK, hSK.trans interior_subset, fun p hp ↦ hs p (fun h ↦ hp (interior_subset (hSK h))), ?_⟩
  filter_upwards [hg] with p hp hn
  have hz := cutoffRaw_zero_off_support I μ b χ.contMDiff hχc hrho hpos v
    (fun h ↦ hn (hχK h))
  exact hp.symm.trans (congrArg Prod.snd hz)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)] in
/-- The original classical differential vanishes off the function's topological support. -/
theorem differential_zero_off_support {f : M → ℝ} {p : M} (hp : p ∉ tsupport f) :
    mvfderiv I f p = 0 := by
  have he : f =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hp
  have hd : mfderiv I 𝓘(ℝ, ℝ) f p = 0 := by
    rw [he.mfderiv_eq, show mfderiv I 𝓘(ℝ, ℝ) (fun _ : M ↦ (0 : ℝ)) p = 0 from mfderiv_const,
      ContinuousLinearMap.comp_zero]
  change (NormedSpace.fromTangentSpace (f p)).toContinuousLinearMap ∘L
    mfderiv I 𝓘(ℝ, ℝ) f p = 0
  rw [hd]
  exact ContinuousLinearMap.comp_zero _
end General

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => FullChartAffineWeakJet.halfSpaceBasis e

/-- One physical compact supports the actual weak test fields and every
classical approximant, with the original weak norm convergence. -/
theorem exists_supported_approx (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (v : Carrier I μ b rho δ) {S : Set M} (hS : IsCompact S)
    (hs : ∀ p, p ∉ S → (raw I μ b v).1 p = 0) :
    ∃ K : Set M, IsCompact K ∧
      (∀ p, p ∉ K → (raw I μ b v).1 p = 0) ∧
      (∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b), p ∉ K → (raw I μ b v).2 p = 0) ∧
      ∃ s : ℕ → MS.C1dT I μ b rho δ,
        (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (MS.C1dT.fn I μ b rho δ (s n)) ∧
          tsupport (MS.C1dT.fn I μ b rho δ (s n)) ⊆ K) ∧
        Tendsto (fun n ↦ ‖toWeakRaw I μ b (s n) - v‖) atTop (𝓝 0) := by
  obtain ⟨K, hK, _, hv, hg⟩ := exists_fields_support I μ b hrho hpos v hS hs
  obtain ⟨T, hT, s, hsmooth, hlim⟩ := WeakW12CompactSmoothApprox.exists_approx e μ hrho hpos v hS hs
  refine ⟨K ∪ T, hK.union hT, fun p hp ↦ hv p (fun h ↦ hp (Or.inl h)), ?_, s, ?_, hlim⟩
  · exact hg.mono fun p hp hn ↦ hp (fun h ↦ hn (Or.inl h))
  · exact fun n ↦ ⟨(hsmooth n).1, (hsmooth n).2.trans subset_union_right⟩

end SteklovLean.WeakCompactSupport

/-- info: 'SteklovLean.WeakCompactSupport.exists_fields_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactSupport.exists_fields_support

/-- info: 'SteklovLean.WeakCompactSupport.differential_zero_off_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactSupport.differential_zero_off_support

/-- info: 'SteklovLean.WeakCompactSupport.exists_supported_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactSupport.exists_supported_approx
