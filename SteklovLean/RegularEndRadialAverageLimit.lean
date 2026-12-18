module

public import SteklovLean.RegularEndRadialKernel

@[expose] public section

/-! # The original radial averages preserve a genuine ordinary limit
All kernel properties are proved for the existing psiB coefficient. Eventual
weighted integrability is retained explicitly, as already supplied for the
full weak physical cut flux by RegularEndRadialCutGreen. Ordinary convergence
is an input to this implication, never inferred from averaged convergence.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SteklovLean.RegularEndRadialAverageLimit
open RegularEndRadialProduct RegularEndRadialFlux RegularEndRadialKernel

/-- Quantitative error control for the actual radial kernel from an error bound on its support. -/
theorem average_error_le (R : ℝ) (n : ℕ) (u : RadialDomain R → ℝ) (L ε : ℝ)
    (hε : 0 ≤ ε)
    (hmass : (∫ t : RadialDomain R, logWeight n t.1 ∂radialMeasure R) = 1)
    (hi : Integrable (fun t ↦ logWeight n t.1 * u t) (radialMeasure R))
    (hbound : ∀ t : RadialDomain R, logWeight n t.1 ≠ 0 → ‖u t - L‖ ≤ ε) :
    ‖(∫ t, logWeight n t.1 * u t ∂radialMeasure R) - L‖ ≤ derivativeVariation * ε := by
  have hk := integrable_radial_logWeight R n
  have he : (∫ t, logWeight n t.1 * (u t - L) ∂radialMeasure R) =
      (∫ t, logWeight n t.1 * u t ∂radialMeasure R) - L := by
    simp_rw [mul_sub]
    rw [integral_sub hi (hk.mul_const L), integral_mul_const, hmass, one_mul]
  rw [← he]
  calc
    _ ≤ ∫ t : RadialDomain R, ‖logWeight n t.1‖ * ε ∂radialMeasure R := by
      apply norm_integral_le_of_norm_le (hk.norm.mul_const ε)
      apply Eventually.of_forall
      intro t
      by_cases ht : logWeight n t.1 = 0
      · simp [ht]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound t ht) (norm_nonneg _)
    _ = (∫ t : RadialDomain R, ‖logWeight n t.1‖ ∂radialMeasure R) * ε :=
      integral_mul_const _ _
    _ ≤ derivativeVariation * ε :=
      mul_le_mul_of_nonneg_right (radial_integral_norm_logWeight_le R n) hε

/-- An existing ordinary limit on the unchanged radial domain is preserved by the actual averages. -/
theorem tendsto_average_of_tendsto (R : ℝ) (u : RadialDomain R → ℝ) (L : ℝ)
    (hlim : Tendsto u atTop (𝓝 L))
    (hi : ∀ᶠ n : ℕ in atTop,
      Integrable (fun t ↦ logWeight n t.1 * u t) (radialMeasure R)) :
    Tendsto (fun n ↦ ∫ t, logWeight n t.1 * u t ∂radialMeasure R) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hK : 0 < derivativeVariation + 1 := by linarith [derivativeVariation_nonneg]
  have heps : 0 < ε / (derivativeVariation + 1) := div_pos hε hK
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) _ heps)
  filter_upwards [eventually_integral_radial_logWeight R,
    eventually_logWeight_zero_below R T.1, hi] with n hmass hzero hin
  change ‖(∫ t, logWeight n t.1 * u t ∂radialMeasure R) - L‖ < ε
  have hb : ∀ t : RadialDomain R, logWeight n t.1 ≠ 0 →
      ‖u t - L‖ ≤ ε / (derivativeVariation + 1) := by
    intro t ht
    have hTt : T ≤ t := by
      by_contra h
      exact ht (hzero t (le_of_lt (lt_of_not_ge h)))
    simpa only [Real.dist_eq, Real.norm_eq_abs] using (hT t hTt).le
  have hn := average_error_le R n u L _ heps.le hmass hin hb
  apply hn.trans_lt
  have he := div_mul_cancel₀ ε hK.ne'
  nlinarith

/-- Two independently obtained limits agree: this identifies the average only after an ordinary limit is proved. -/
theorem ordinary_limit_eq_average_limit (R : ℝ) (u : RadialDomain R → ℝ) (L B : ℝ)
    (hlim : Tendsto u atTop (𝓝 L))
    (hi : ∀ᶠ n : ℕ in atTop,
      Integrable (fun t ↦ logWeight n t.1 * u t) (radialMeasure R))
    (haverage : Tendsto (fun n ↦ ∫ t, logWeight n t.1 * u t ∂radialMeasure R) atTop (𝓝 B)) :
    L = B :=
  tendsto_nhds_unique (tendsto_average_of_tendsto R u L hlim hi) haverage

/-- The true radius exp(t) goes to infinity on the exact logarithmic radial domain. -/
theorem tendsto_exp_radial_atTop (R : ℝ) :
    Tendsto (fun t : RadialDomain R ↦ Real.exp t.1) atTop atTop :=
  tendsto_comp_val_Ioi_atTop.mpr Real.tendsto_exp_atTop

/-- An ordinary limit expressed in the article's physical radius also passes to these logarithmic averages. -/
theorem tendsto_average_of_radius_limit (R : ℝ) (u : ℝ → ℝ) (L : ℝ)
    (hlim : Tendsto u atTop (𝓝 L))
    (hi : ∀ᶠ n : ℕ in atTop, Integrable
      (fun t : RadialDomain R ↦ logWeight n t.1 * u (Real.exp t.1)) (radialMeasure R)) :
    Tendsto (fun n ↦ ∫ t : RadialDomain R, logWeight n t.1 * u (Real.exp t.1)
      ∂radialMeasure R) atTop (𝓝 L) :=
  tendsto_average_of_tendsto R _ L (hlim.comp (tendsto_exp_radial_atTop R)) hi

end SteklovLean.RegularEndRadialAverageLimit

/-- info: 'SteklovLean.RegularEndRadialAverageLimit.average_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAverageLimit.average_error_le

/-- info: 'SteklovLean.RegularEndRadialAverageLimit.tendsto_average_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAverageLimit.tendsto_average_of_tendsto

/-- info: 'SteklovLean.RegularEndRadialAverageLimit.ordinary_limit_eq_average_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAverageLimit.ordinary_limit_eq_average_limit

/-- info: 'SteklovLean.RegularEndRadialAverageLimit.tendsto_exp_radial_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAverageLimit.tendsto_exp_radial_atTop

/-- info: 'SteklovLean.RegularEndRadialAverageLimit.tendsto_average_of_radius_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAverageLimit.tendsto_average_of_radius_limit
