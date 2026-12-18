module

public import SteklovLean.WeakCovectorPairing
public import SteklovLean.CompactWeightedL2

@[expose] public section

/-! # Continuous physical energy on compact sets for the full weak graph

The old weighted first-order norm controls the original, unweighted physical
energy on each compact set. These estimates justify limits of volume terms;
they do not yet assert a weak Green identity or remove a compact restriction.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakCompactEnergy
open WeakW12Carrier WeakW12Quadratic GenuineWeakW22 WeakCovectorPairing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  {rho : M → ℝ} {δ : ℝ}

/-- The weak norm bounds the intrinsic weighted differential slot with constant one. -/
theorem gradient_term_le_norm (u : Carrier I μ b rho δ) :
    weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ) ≤ ‖u‖ := by
  rw [norm_eq_energyNorm]
  have h := energyNorm_sq I μ b u
  have hn : 0 ≤ energyNorm I μ b u := Real.sqrt_nonneg _
  nlinarith [Real.sqrt_nonneg (weakLpTerm (raw I μ b u).1 (MS.mu0 I μ b rho δ) ^ 2 +
    weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ) ^ 2),
    sq_nonneg (weakLpTerm (raw I μ b u).1 (MS.mu0 I μ b rho δ))]

/-- One compact-dependent constant controls both physical L² slots, for every weak input. -/
theorem exists_slot_bounds (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {K : Set M} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : Carrier I μ b rho δ,
      let ν := (Pointwise.riemannianMeasure I μ b).restrict K
      MemLp (raw I μ b u).1 2 ν ∧
      MemLp (fun p ↦ ‖(raw I μ b u).2 p‖) 2 ν ∧
      weakLpTerm (raw I μ b u).1 ν ≤ B * ‖u‖ ∧
      weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) ν ≤ B * ‖u‖ := by
  obtain ⟨B₀, hB₀, h₀⟩ := CompactWeightedL2.exists_norm_bound
    (Pointwise.riemannianMeasure I μ b) hrho hpos (2 * δ) hK
  obtain ⟨B₁, hB₁, h₁⟩ := CompactWeightedL2.exists_norm_bound
    (Pointwise.riemannianMeasure I μ b) hrho hpos (2 * δ + 2) hK
  refine ⟨B₀ + B₁, add_pos hB₀ hB₁, fun u ↦ ?_⟩
  have hv := h₀ _ (data I μ b u).value_mem
  have hg := h₁ _ (data I μ b u).gradient_mem
  refine ⟨hv.1, hg.1, hv.2.trans ?_, hg.2.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left (WeakW12ScalarClasses.value_term_le_norm I μ b u) hB₀.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB₁.le) (norm_nonneg u))
  · exact (mul_le_mul_of_nonneg_left (gradient_term_le_norm I μ b u) hB₁.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₀.le) (norm_nonneg u))

/-- Every pair of actual weak differentials has an integrable physical compact energy. -/
theorem integrable_pair (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {K : Set M} (hK : IsCompact K) (u v : Carrier I μ b rho δ) :
    Integrable (fun p ↦ pair I p ((raw I μ b u).2 p) ((raw I μ b v).2 p))
      ((Pointwise.riemannianMeasure I μ b).restrict K) := by
  obtain ⟨_, _, h⟩ := exists_slot_bounds I μ b hrho hpos hK (δ := δ)
  have hm := WeakCovectorPairing.measurable I μ b (data I μ b u).weak (data I μ b v).weak 1
  rw [withDensity_one] at hm
  exact ((h u).2.1.integrable_mul (h v).2.1).mono' hm.restrict
    (Eventually.of_forall fun p ↦ norm_pair_le I p ((raw I μ b u).2 p) ((raw I μ b v).2 p))

/-- Cauchy--Schwarz in the old physical measure, with the constant chosen before both inputs. -/
theorem exists_energy_bound (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : Carrier I μ b rho δ,
      (∫ p in K, ‖pair I p ((raw I μ b u).2 p) ((raw I μ b v).2 p)‖
        ∂(Pointwise.riemannianMeasure I μ b)) ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨B, hB, h⟩ := exists_slot_bounds I μ b hrho hpos hK (δ := δ)
  refine ⟨B * B, mul_pos hB hB, fun u v ↦ ?_⟩
  have hp := integrable_pair I μ b hrho hpos hK u v
  calc
    _ ≤ ∫ p in K, ‖(raw I μ b u).2 p‖ * ‖(raw I μ b v).2 p‖
        ∂(Pointwise.riemannianMeasure I μ b) :=
      integral_mono hp.norm ((h u).2.1.integrable_mul (h v).2.1)
        (fun p ↦ norm_pair_le I p ((raw I μ b u).2 p) ((raw I μ b v).2 p))
    _ ≤ _ := (CompactWeightedL2.integral_mul_le_terms _ (h u).2.1 (h v).2.1).trans (by
      have hh := mul_le_mul (h u).2.2.2 (h v).2.2.2 ENNReal.toReal_nonneg
        (mul_nonneg hB.le (norm_nonneg u))
      nlinarith [hh])

/-- Physical compact energies converge when the test converges in the original weak norm. -/
theorem tendsto_energy (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {K : Set M} (hK : IsCompact K) (u v : Carrier I μ b rho δ)
    (s : ℕ → Carrier I μ b rho δ)
    (hs : Tendsto (fun n ↦ ‖s n - v‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ p in K, pair I p ((raw I μ b u).2 p) ((raw I μ b (s n)).2 p)
      ∂(Pointwise.riemannianMeasure I μ b)) atTop
      (𝓝 (∫ p in K, pair I p ((raw I μ b u).2 p) ((raw I μ b v).2 p)
        ∂(Pointwise.riemannianMeasure I μ b))) := by
  obtain ⟨C, _, hC⟩ := exists_energy_bound I μ b hrho hpos hK (δ := δ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n ↦ norm_nonneg _) _ (by simpa using hs.const_mul (C * ‖u‖))
  intro n
  have he : (∫ p in K, pair I p ((raw I μ b u).2 p) ((raw I μ b (s n)).2 p)
      ∂(Pointwise.riemannianMeasure I μ b)) -
      (∫ p in K, pair I p ((raw I μ b u).2 p) ((raw I μ b v).2 p)
        ∂(Pointwise.riemannianMeasure I μ b)) =
      ∫ p in K, pair I p ((raw I μ b u).2 p) ((raw I μ b (s n - v)).2 p)
        ∂(Pointwise.riemannianMeasure I μ b) := by
    rw [← integral_sub (integrable_pair I μ b hrho hpos hK u (s n))
      (integrable_pair I μ b hrho hpos hK u v)]
    exact integral_congr_ae (Eventually.of_forall fun p ↦
      (pair_sub_right I p ((raw I μ b u).2 p) ((raw I μ b (s n)).2 p) ((raw I μ b v).2 p)).symm)
  rw [he]
  exact (norm_integral_le_integral_norm _).trans (hC u (s n - v))

end SteklovLean.WeakCompactEnergy

/-- info: 'SteklovLean.WeakCompactEnergy.gradient_term_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactEnergy.gradient_term_le_norm

/-- info: 'SteklovLean.WeakCompactEnergy.exists_slot_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactEnergy.exists_slot_bounds

/-- info: 'SteklovLean.WeakCompactEnergy.integrable_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactEnergy.integrable_pair

/-- info: 'SteklovLean.WeakCompactEnergy.exists_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactEnergy.exists_energy_bound

/-- info: 'SteklovLean.WeakCompactEnergy.tendsto_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactEnergy.tendsto_energy
