module

public import SteklovLean.WeakCompactEnergy

@[expose] public section

/-! # The compact volume term against an original weighted scalar

This applies in particular to the original completed Laplacian, whose value
lies in the weight-shifted scalar L² slot. The scalar is allowed any real weight
exponent, independently of the test's first-order weight.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakCompactScalarPairing
open WeakW12Carrier GenuineWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  {rho : M → ℝ} {δ : ℝ}

/-- The volume product is integrable, with one bound before the scalar and weak test. -/
theorem exists_pair_bound (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (t : ℝ) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : M → ℝ,
      MemLp f 2 ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)) →
      ∀ v : Carrier I μ b rho δ,
        Integrable (fun p ↦ f p * (raw I μ b v).1 p)
          ((Pointwise.riemannianMeasure I μ b).restrict K) ∧
        (∫ p in K, ‖f p * (raw I μ b v).1 p‖ ∂(Pointwise.riemannianMeasure I μ b)) ≤
          C * weakLpTerm f ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)) * ‖v‖ := by
  obtain ⟨A, hA, ha⟩ := CompactWeightedL2.exists_norm_bound
    (Pointwise.riemannianMeasure I μ b) hrho hpos t hK
  obtain ⟨B, hB, hb⟩ := WeakCompactEnergy.exists_slot_bounds I μ b hrho hpos hK (δ := δ)
  refine ⟨A * B, mul_pos hA hB, fun f hf v ↦ ?_⟩
  have hF := ha f hf
  have hV := hb v
  refine ⟨hF.1.integrable_mul hV.1, ?_⟩
  calc
    _ = ∫ p in K, ‖f p‖ * ‖(raw I μ b v).1 p‖ ∂(Pointwise.riemannianMeasure I μ b) :=
      integral_congr_ae (Eventually.of_forall fun p ↦ norm_mul _ _)
    _ ≤ _ := (CompactWeightedL2.integral_mul_le_terms _ hF.1.norm hV.1.norm).trans (by
      have hh := mul_le_mul hF.2 hV.2.2.1 ENNReal.toReal_nonneg
        (mul_nonneg hA.le ENNReal.toReal_nonneg)
      simpa only [weakLpTerm, eLpNorm_norm _ hF.1.aestronglyMeasurable,
        eLpNorm_norm _ hV.1.aestronglyMeasurable, mul_assoc, mul_left_comm, mul_comm] using hh)

/-- The Laplacian-type volume term passes to the limit in the original weak test norm. -/
theorem tendsto_pair (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (t : ℝ) {K : Set M} (hK : IsCompact K) (f : M → ℝ)
    (hf : MemLp f 2 ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)))
    (v : Carrier I μ b rho δ) (s : ℕ → Carrier I μ b rho δ)
    (hs : Tendsto (fun n ↦ ‖s n - v‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ p in K, f p * (raw I μ b (s n)).1 p ∂(Pointwise.riemannianMeasure I μ b))
      atTop (𝓝 (∫ p in K, f p * (raw I μ b v).1 p ∂(Pointwise.riemannianMeasure I μ b))) := by
  obtain ⟨C, _, hC⟩ := exists_pair_bound I μ b hrho hpos t hK (δ := δ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n ↦ norm_nonneg _) _ (by
    simpa using hs.const_mul (C * weakLpTerm f
      ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t))))
  intro n
  have he : (∫ p in K, f p * (raw I μ b (s n)).1 p ∂(Pointwise.riemannianMeasure I μ b)) -
      (∫ p in K, f p * (raw I μ b v).1 p ∂(Pointwise.riemannianMeasure I μ b)) =
      ∫ p in K, f p * (raw I μ b (s n - v)).1 p ∂(Pointwise.riemannianMeasure I μ b) := by
    rw [← integral_sub (hC f hf (s n)).1 (hC f hf v).1]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ (mul_sub _ _ _).symm)
  rw [he]
  exact (norm_integral_le_integral_norm _).trans (hC f hf (s n - v)).2

end SteklovLean.WeakCompactScalarPairing

/-- info: 'SteklovLean.WeakCompactScalarPairing.exists_pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactScalarPairing.exists_pair_bound

/-- info: 'SteklovLean.WeakCompactScalarPairing.tendsto_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactScalarPairing.tendsto_pair
