module

public import SteklovLean.FullChartCoherentWeakJet
public import SteklovLean.CompatibleInteriorTargetWeak

@[expose] public section

/-! # The original localized jet where the cutoff has germ one
Weak uniqueness identifies the original stored chart coefficients with the
canonical readings of the original covector and compatible Hessian. The old
localization formulas then lose every cutoff derivative on its unit germ.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartCoreJet
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas WeakDeriv ClosableManifold CompatibleInteriorCanonicalReadings
open FullChartCoherentWeakJet FullChartWeakDomainExtension

private theorem cutoff_derivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} {z : E} (h : ψ =ᶠ[𝓝 z] 1) (v w : E) :
    ψ z = 1 ∧ fderiv ℝ ψ z v = 0 ∧
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z w = 0 := by
  have hfirst : (fun y ↦ fderiv ℝ ψ y v) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    simp [hy]
  exact ⟨h.self_of_nhds, hfirst.self_of_nhds, by simp [hfirst.fderiv_eq]⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)

include hrho hpos in
/-- The old stored derivatives are exactly the canonical original intrinsic
readings almost everywhere in the original open chart. -/
theorem stored_eq_canonical (i j : Fin 2) :
    ∀ᵐ z ∂μ, z ∈ chartU I (C.centres n) →
      gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z =
        first I μ b F rho δ hE C (C.centres n) u i z ∧
      rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j z =
        second I μ b F rho δ hE C (C.centres n) u i j z := by
  have H := (InvariantWeakW22T.data I μ b u.1).weak_reading n i j
  rw [C.testDomain_fullAtlas I n] at H
  have he := H.unique_on (isOpen_chartU I (C.centres n))
    (CompatibleInteriorTargetWeak.weak_second_on_chart I μ b F rho δ hE C (C.centres n) u
      hrho.measurable hpos i j)
  filter_upwards [he.1, he.2] with z hz1 hz2 hz
  exact ⟨hz1 hz, hz2 hz⟩

variable {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

/-- Where the cutoff has germ one, each original coherent jet triple reads
the same scalar, covector and Levi-corrected second derivative. -/
theorem coherentJet_coe_on_one (i j : Fin 2) :
    let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
    ∀ᵐ z ∂μ, z ∈ chartU I (C.centres n) → z ∈ K → ψ =ᶠ[𝓝 z] 1 →
      v.1 z = (InvariantWeakW22T.raw I μ b u.1).fn ((extChartAt I (C.centres n)).symm z) ∧
      v.2.1 i z = first I μ b F rho δ hE C (C.centres n) u i z ∧
      v.2.2 i j z = second I μ b F rho δ hE C (C.centres n) u i j z := by
  let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
    (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
  have hp := coherentJet_pair I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j
    (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
  have hv := congrArg (fun q : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦ q.1) hp
  have hg := congrArg (fun q : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦ q.2.1) hp
  have hs := congrArg (fun q : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦ q.2.2) hp
  dsimp only at hv hg hs ⊢
  rw [hv, hg, hs]
  filter_upwards [extendedReadings_coe_ae I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ u,
    stored_eq_canonical I μ b C F rho δ hE hrho hpos n u i j] with z hz hc hzU hzK hone
  obtain ⟨hval, hdi, hdij⟩ := cutoff_derivatives hone (b i) (b j)
  have hdj := (cutoff_derivatives hone (b j) (b i)).2.1
  simpa only [indicator_of_mem hzK, hval, hdi, hdj, hdij, mul_zero, add_zero, one_mul,
    (hc hzU).1, (hc hzU).2] using hz

end SteklovLean.FullChartCoreJet

/-- info: 'SteklovLean.FullChartCoreJet.stored_eq_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreJet.stored_eq_canonical

/-- info: 'SteklovLean.FullChartCoreJet.coherentJet_coe_on_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreJet.coherentJet_coe_on_one
