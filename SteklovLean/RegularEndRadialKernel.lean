module

public import SteklovLean.RegularEndSectionRepresentative
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! # The actual logarithmic cutoff is a bounded averaging kernel
The profile is the existing psiB. Unit mass and escape of the support are
derived, and the integral of the absolute value is uniformly bounded by the
variation of this fixed profile. No monotonicity or positivity of its
derivative is assumed.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SteklovLean.RegularEndRadialKernel
open RegularEndRadialProduct RegularEndRadialFlux CutoffInfinity.Witness

private def profile (n : ℕ) (t : ℝ) : ℝ := psiB (t / ((n : ℝ) + 1))

private theorem profile_contDiff (n : ℕ) : ContDiff ℝ 1 (profile n) :=
  (psiB.contDiff (n := 1)).comp (contDiff_id.div_const _)

private theorem profile_hasCompactSupport (n : ℕ) : HasCompactSupport (profile n) := by
  change HasCompactSupport (fun t : ℝ ↦ psiB (t / ((n : ℝ) + 1)))
  simpa only [profile, div_eq_mul_inv, mul_comm, smul_eq_mul] using
    psiB_hasCompactSupport.comp_smul (inv_ne_zero (npos n).ne')

private theorem logWeight_eq_neg_deriv (n : ℕ) (t : ℝ) :
    logWeight n t = -deriv (profile n) t := by
  have h := ((psiB.contDiff (n := 1)).differentiable one_ne_zero
    (t / ((n : ℝ) + 1))).hasDerivAt.comp t ((hasDerivAt_id t).div_const ((n : ℝ) + 1))
  have hd : deriv (profile n) t =
      deriv (psiB : ℝ → ℝ) (t / ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
    change deriv (fun x : ℝ ↦ psiB (x / ((n : ℝ) + 1))) t = _
    simpa only [Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using h.deriv
  rw [hd, logWeight]
  ring

/-- The fixed profile has finite total variation, used as an actual uniform bound. -/
def derivativeVariation : ℝ := ∫ t : ℝ, ‖deriv (psiB : ℝ → ℝ) t‖

theorem derivativeVariation_nonneg : 0 ≤ derivativeVariation :=
  integral_nonneg (fun _ ↦ norm_nonneg _)

/-- Continuity of the original averaging coefficient. -/
theorem continuous_logWeight (n : ℕ) : Continuous (logWeight n) :=
  ((continuous_deriv_psiB.comp (continuous_id.div_const _)).neg).div_const _

/-- The actual coefficient is integrable on the whole real logarithmic axis. -/
theorem integrable_logWeight (n : ℕ) : Integrable (logWeight n) := by
  have h : Integrable (deriv (profile n)) :=
    ((profile_contDiff n).continuous_deriv le_rfl).integrable_of_hasCompactSupport
    (profile_hasCompactSupport n).deriv
  change Integrable (fun t : ℝ ↦ logWeight n t)
  simp_rw [logWeight_eq_neg_deriv]
  exact h.neg

/-- The actual coefficient is integrable for the unchanged radial subtype measure. -/
theorem integrable_radial_logWeight (R : ℝ) (n : ℕ) :
    Integrable (fun t : RadialDomain R ↦ logWeight n t.1) (radialMeasure R) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp (integrable_logWeight n).integrableOn

/-- The derivative vanishes before the inner positive cutoff radius. -/
theorem logWeight_eq_zero_of_lt (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (hsmall : t < (n : ℝ) + 1) :
    logWeight n t = 0 := by
  have hm : t / ((n : ℝ) + 1) ∈ Metric.ball (0 : ℝ) psiB.rIn := by
    change dist (t / ((n : ℝ) + 1)) 0 < 1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ht (npos n).le)]
    exact (div_lt_one (npos n)).mpr hsmall
  have hd : deriv (psiB : ℝ → ℝ) (t / ((n : ℝ) + 1)) = 0 := by
    simpa using (psiB.eventuallyEq_one_of_mem_ball hm).deriv_eq
  simp only [logWeight, hd, neg_zero, zero_div]

/-- The radial mass is exactly the value of the original cutoff at the finite lower endpoint. -/
theorem integral_radial_logWeight (R : ℝ) (n : ℕ) :
    (∫ t : RadialDomain R, logWeight n t.1 ∂radialMeasure R) =
      psiB (max (Real.log R) 0 / ((n : ℝ) + 1)) := by
  rw [radialMeasure, integral_subtype_comap measurableSet_Ioi]
  simp_rw [logWeight_eq_neg_deriv]
  rw [integral_neg, HasCompactSupport.integral_Ioi_deriv_eq (profile_contDiff n)
    (profile_hasCompactSupport n), neg_neg]
  rfl

/-- Unit mass is derived once the true radial lower endpoint lies in the plateau of psiB. -/
theorem eventually_integral_radial_logWeight (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, (∫ t : RadialDomain R, logWeight n t.1 ∂radialMeasure R) = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (Real.log R) 0)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [integral_radial_logWeight]
  apply psiB.one_of_mem_closedBall
  change dist (max (Real.log R) 0 / ((n : ℝ) + 1)) 0 ≤ 1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (le_max_right _ _) (npos n).le),
    div_le_one (npos n)]
  exact hN.trans ((Nat.cast_le.mpr hn).trans (by linarith))

/-- Dilating the actual derivative leaves its full L1 norm unchanged. -/
theorem integral_norm_logWeight (n : ℕ) :
    (∫ t : ℝ, ‖logWeight n t‖) = derivativeVariation := by
  simp_rw [logWeight, norm_div, norm_neg, Real.norm_eq_abs, abs_of_pos (npos n)]
  rw [integral_div]
  have h := Measure.integral_comp_mul_right
    (fun t : ℝ ↦ ‖deriv (psiB : ℝ → ℝ) t‖) (((n : ℝ) + 1)⁻¹)
  simp only [abs_of_pos (npos n), inv_inv, smul_eq_mul, Real.norm_eq_abs] at h
  simp_rw [div_eq_mul_inv]
  rw [h]
  change (((n : ℝ) + 1) * derivativeVariation) * ((n : ℝ) + 1)⁻¹ = _
  field_simp

/-- The L1 mass on the exact original radial domain has the same fixed bound for every n. -/
theorem radial_integral_norm_logWeight_le (R : ℝ) (n : ℕ) :
    (∫ t : RadialDomain R, ‖logWeight n t.1‖ ∂radialMeasure R) ≤ derivativeVariation := by
  rw [radialMeasure, integral_subtype_comap measurableSet_Ioi
    (fun t : ℝ ↦ ‖logWeight n t‖), ← integral_norm_logWeight n]
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_logWeight n).norm

/-- For each fixed radial threshold, every later kernel vanishes below it on the original domain. -/
theorem eventually_logWeight_zero_below (R A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : RadialDomain R, t.1 ≤ A → logWeight n t.1 = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt A
  filter_upwards [eventually_ge_atTop N] with n hn
  intro t ht
  apply logWeight_eq_zero_of_lt n
  · exact le_of_lt ((max_lt_iff.mp (show max (Real.log R) 0 < t.1 from t.2)).2)
  · have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith

end SteklovLean.RegularEndRadialKernel

/-- info: 'SteklovLean.RegularEndRadialKernel.derivativeVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialKernel.derivativeVariation

/-- info: 'SteklovLean.RegularEndRadialKernel.derivativeVariation_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialKernel.derivativeVariation_nonneg

/-- info: 'SteklovLean.RegularEndRadialKernel.continuous_logWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialKernel.continuous_logWeight

/-- info: 'SteklovLean.RegularEndRadialKernel.integrable_logWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialKernel.integrable_logWeight

/-- info: 'SteklovLean.RegularEndRadialKernel.integrable_radial_logWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialKernel.integrable_radial_logWeight

/-- info: 'SteklovLean.RegularEndRadialKernel.logWeight_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialKernel.logWeight_eq_zero_of_lt

/-- info: 'SteklovLean.RegularEndRadialKernel.integral_radial_logWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialKernel.integral_radial_logWeight

/-- info: 'SteklovLean.RegularEndRadialKernel.eventually_integral_radial_logWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialKernel.eventually_integral_radial_logWeight

/-- info: 'SteklovLean.RegularEndRadialKernel.integral_norm_logWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialKernel.integral_norm_logWeight

/-- info: 'SteklovLean.RegularEndRadialKernel.radial_integral_norm_logWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialKernel.radial_integral_norm_logWeight_le

/-- info: 'SteklovLean.RegularEndRadialKernel.eventually_logWeight_zero_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialKernel.eventually_logWeight_zero_below
