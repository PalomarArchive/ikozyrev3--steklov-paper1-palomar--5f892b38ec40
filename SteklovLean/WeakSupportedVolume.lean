module

public import SteklovLean.WeakCompactSupport

@[expose] public section

/-! # Unrestricted physical volume limits for supported weak tests

Almost-everywhere support of the weak covector suffices to remove the compact
restriction. Both integrals are in the original physical measure on all M.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakSupportedVolume
open WeakW12Carrier WeakW12Classical WeakCovectorPairing

/-- An a.e. supported integrand inherits its global integral from the actual compact restriction. -/
theorem integrable_integral_of_zero_off {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {K : Set Y} (hK : MeasurableSet K) {f : Y → ℝ}
    (hf : Integrable f (ν.restrict K)) (hz : ∀ᵐ p ∂ν, p ∉ K → f p = 0) :
    Integrable f ν ∧ (∫ p, f p ∂ν) = ∫ p in K, f p ∂ν := by
  have he : K.indicator f =ᵐ[ν] f := by
    filter_upwards [hz] with p hp
    by_cases h : p ∈ K
    · exact indicator_of_mem h f
    · rw [indicator_of_notMem h, hp h]
  exact ⟨((integrable_indicator_iff hK).mpr hf).congr he,
    (integral_congr_ae he).symm.trans (integral_indicator hK)⟩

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
local notation "rm" => Pointwise.riemannianMeasure I μ b

/-- The actual volume terms pass from smooth tests to a weak test on all M,
with both global integrabilities proved from the common compact support. -/
theorem integrable_and_limits (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (t : ℝ) (f : M → ℝ) (hf : MemLp f 2 ((rm).withDensity (Pointwise.wt rho t)))
    (u v : Carrier I μ b rho δ) {K : Set M} (hK : IsCompact K)
    (hv : ∀ p, p ∉ K → (raw I μ b v).1 p = 0)
    (hg : ∀ᵐ p ∂rm, p ∉ K → (raw I μ b v).2 p = 0)
    (s : ℕ → MS.C1dT I μ b rho δ)
    (hs : ∀ n, tsupport (MS.C1dT.fn I μ b rho δ (s n)) ⊆ K)
    (hlim : Tendsto (fun n ↦ ‖toWeakRaw I μ b (s n) - v‖) atTop (𝓝 0)) :
    Integrable (fun p ↦ pair I p ((raw I μ b u).2 p) ((raw I μ b v).2 p)) rm ∧
    Integrable (fun p ↦ f p * (raw I μ b v).1 p) rm ∧
    Tendsto (fun n ↦ ∫ p, pair I p ((raw I μ b u).2 p)
      ((raw I μ b (toWeakRaw I μ b (s n))).2 p) ∂rm) atTop
      (𝓝 (∫ p, pair I p ((raw I μ b u).2 p) ((raw I μ b v).2 p) ∂rm)) ∧
    Tendsto (fun n ↦ ∫ p, f p * MS.C1dT.fn I μ b rho δ (s n) p ∂rm) atTop
      (𝓝 (∫ p, f p * (raw I μ b v).1 p ∂rm)) := by
  obtain ⟨_, _, hscalar⟩ := WeakCompactScalarPairing.exists_pair_bound I μ b hrho hpos t hK (δ := δ)
  have hEv := integrable_integral_of_zero_off rm hK.measurableSet
    (WeakCompactEnergy.integrable_pair I μ b hrho hpos hK u v) (hg.mono fun p hp hn ↦ by
      have he := pair_symm I p ((raw I μ b u).2 p) ((raw I μ b v).2 p)
      exact he.trans (congrArg (fun α : TangentSpace I p →L[ℝ] ℝ ↦
        α (dual I p ((raw I μ b u).2 p))) (hp hn)))
  have hLv := integrable_integral_of_zero_off rm hK.measurableSet (hscalar f hf v).1
    (Eventually.of_forall fun p hp ↦ by rw [hv p hp, mul_zero])
  have hEn (n : ℕ) := integrable_integral_of_zero_off rm hK.measurableSet
    (WeakCompactEnergy.integrable_pair I μ b hrho hpos hK u (toWeakRaw I μ b (s n)))
    (Eventually.of_forall fun p hp ↦ by
      have hd : (raw I μ b (toWeakRaw I μ b (s n))).2 p = 0 :=
        WeakCompactSupport.differential_zero_off_support I (fun h ↦ hp (hs n h))
      have he := pair_symm I p ((raw I μ b u).2 p) ((raw I μ b (toWeakRaw I μ b (s n))).2 p)
      exact he.trans (congrArg (fun α : TangentSpace I p →L[ℝ] ℝ ↦
        α (dual I p ((raw I μ b u).2 p))) hd))
  have hLn (n : ℕ) := integrable_integral_of_zero_off rm hK.measurableSet
    (hscalar f hf (toWeakRaw I μ b (s n))).1
    (Eventually.of_forall fun p hp ↦ by
      have hz : MS.C1dT.fn I μ b rho δ (s n) p = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hs n h))
      change f p * MS.C1dT.fn I μ b rho δ (s n) p = 0
      rw [hz, mul_zero])
  refine ⟨hEv.1, hLv.1, ?_, ?_⟩
  · have h := WeakCompactEnergy.tendsto_energy I μ b hrho hpos hK u v
      (fun n ↦ toWeakRaw I μ b (s n)) hlim
    rw [← hEv.2] at h
    exact h.congr (fun n ↦ (hEn n).2.symm)
  · have h := WeakCompactScalarPairing.tendsto_pair I μ b hrho hpos t hK f hf v
      (fun n ↦ toWeakRaw I μ b (s n)) hlim
    rw [← hLv.2] at h
    exact h.congr (fun n ↦ (hLn n).2.symm)

end SteklovLean.WeakSupportedVolume

/-- info: 'SteklovLean.WeakSupportedVolume.integrable_integral_of_zero_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSupportedVolume.integrable_integral_of_zero_off

/-- info: 'SteklovLean.WeakSupportedVolume.integrable_and_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSupportedVolume.integrable_and_limits
