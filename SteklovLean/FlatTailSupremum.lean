module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

public import SteklovLean.PositiveTailDerivative

@[expose] public section

/-!
# Genuine suprema for the flat positive Fourier tail

The positive Fourier tail is an explicitly constructed function on the round flat cylinder.
This file packages its already-proved pointwise estimates as actual suprema over the circle.
It does not identify this flat circle with a cross-section of a geometric regular end, nor do
these functionals equal the `supAbs` and `supGrad` fields of `ExhaustionSetup`.
-/

open MeasureTheory

noncomputable section

namespace SteklovLean.CircleFourierL2

/-- The actual angular supremum of the norm of the constructed flat positive tail. -/
noncomputable def flatTailSupAbs
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (t : ℝ) : ℝ :=
  sSup (Set.range fun θ : AddCircle (2 * Real.pi) ↦
    ‖positiveTailDampedFourierPointwise f t θ‖)

/-- The actual angular supremum of the sum of the two constructed flat coordinate derivatives. -/
noncomputable def flatTailCoordinateGradSup
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (t : ℝ) : ℝ :=
  sSup (Set.range fun θ : AddCircle (2 * Real.pi) ↦
    ‖positiveTailDampedFourierDerivPointwise f t θ‖ +
      ‖positiveTailDampedFourierAngularDerivPointwise f t θ‖)

/-- The actual angular supremum after a pointwise conformal scaling of the two flat coordinate
derivatives.  This is an envelope for a supplied scalar conformal factor; it is not yet the
Riemannian gradient supremum of a geometric end. -/
noncomputable def flatTailConformalCoordinateGradSup
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (lam : ℝ → AddCircle (2 * Real.pi) → ℝ) (t : ℝ) : ℝ :=
  sSup (Set.range fun θ : AddCircle (2 * Real.pi) ↦
    (‖positiveTailDampedFourierDerivPointwise f t θ‖ +
      ‖positiveTailDampedFourierAngularDerivPointwise f t θ‖) / Real.sqrt (lam t θ))

/-- Beyond `log 2`, the constructed flat tail has a genuine angular-supremum rate-two bound. -/
theorem flatTailSupAbs_le_two_mul_norm_mul_exp_neg_two
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : Real.log 2 ≤ t) :
    flatTailSupAbs f t ≤ 2 * ‖f‖ * Real.exp (-2 * t) := by
  apply csSup_le
  · exact Set.range_nonempty _
  · rintro x ⟨θ, rfl⟩
    exact norm_positiveTailDampedFourierPointwise_le_two_mul_norm_mul_exp_neg_two f ht θ

/-- Beyond `log 2`, the constructed flat coordinate-gradient envelope has rate-two decay. -/
theorem flatTailCoordinateGradSup_le_twelve_mul_norm_mul_exp_neg_two
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : Real.log 2 ≤ t) :
    flatTailCoordinateGradSup f t ≤ 12 * ‖f‖ * Real.exp (-2 * t) := by
  apply csSup_le
  · exact Set.range_nonempty _
  · rintro x ⟨θ, rfl⟩
    exact norm_positiveTailDampedFourierDerivPointwise_add_norm_angularDeriv_le_twelve_mul_norm_mul_exp_neg_two
      f ht θ

/-- The flat-cylinder rate `exp (-2t)` becomes the polar rate `R⁻²` at `t = log R`. -/
theorem exp_neg_two_log_eq_inv_sq {R : ℝ} (hR : 0 < R) :
    Real.exp (-2 * Real.log R) = (R ^ 2)⁻¹ := by
  have hexp : Real.exp (2 * Real.log R) = R ^ 2 := by
    rw [show 2 * Real.log R = Real.log R + Real.log R by ring, Real.exp_add,
      Real.exp_log hR]
    ring
  rw [show -2 * Real.log R = -(2 * Real.log R) by ring, Real.exp_neg, hexp]

/-- The genuine flat tail supremum has the polar `R⁻²` rate after the logarithmic substitution. -/
theorem flatTailSupAbs_at_log_le_two_mul_norm_div_sq
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {R : ℝ} (hR : 2 ≤ R) :
    flatTailSupAbs f (Real.log R) ≤ 2 * ‖f‖ / R ^ 2 := by
  have hRpos : 0 < R := by linarith
  have hlog : Real.log 2 ≤ Real.log R :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hRpos hR
  calc
    flatTailSupAbs f (Real.log R) ≤ 2 * ‖f‖ * Real.exp (-2 * Real.log R) :=
      flatTailSupAbs_le_two_mul_norm_mul_exp_neg_two f hlog
    _ = 2 * ‖f‖ / R ^ 2 := by
      rw [exp_neg_two_log_eq_inv_sq hRpos]
      ring

/-- The genuine flat coordinate-gradient supremum has the polar `R⁻²` rate after `t = log R`. -/
theorem flatTailCoordinateGradSup_at_log_le_twelve_mul_norm_div_sq
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {R : ℝ} (hR : 2 ≤ R) :
    flatTailCoordinateGradSup f (Real.log R) ≤ 12 * ‖f‖ / R ^ 2 := by
  have hRpos : 0 < R := by linarith
  have hlog : Real.log 2 ≤ Real.log R :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hRpos hR
  calc
    flatTailCoordinateGradSup f (Real.log R) ≤ 12 * ‖f‖ * Real.exp (-2 * Real.log R) :=
      flatTailCoordinateGradSup_le_twelve_mul_norm_mul_exp_neg_two f hlog
    _ = 12 * ‖f‖ / R ^ 2 := by
      rw [exp_neg_two_log_eq_inv_sq hRpos]
      ring

/-- The genuine flat coordinate-gradient supremum has the expected conformally scaled rate. -/
theorem flatTailCoordinateGradSup_div_sqrt_conformal_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {lam : ℝ → ℝ} {t : ℝ}
    (ht : Real.log 2 ≤ t) (hlam : c₀ * Real.exp (2 * t) ≤ lam t) :
    flatTailCoordinateGradSup f t / Real.sqrt (lam t) ≤
      (12 * ‖f‖) / Real.sqrt c₀ * Real.exp t ^ (-3 : ℝ) := by
  have hbound := flatTailCoordinateGradSup_le_twelve_mul_norm_mul_exp_neg_two f ht
  have hbdd : BddAbove (Set.range fun θ : AddCircle (2 * Real.pi) ↦
      ‖positiveTailDampedFourierDerivPointwise f t θ‖ +
        ‖positiveTailDampedFourierAngularDerivPointwise f t θ‖) := by
    refine ⟨12 * ‖f‖ * Real.exp (-2 * t), ?_⟩
    rintro x ⟨θ, rfl⟩
    exact norm_positiveTailDampedFourierDerivPointwise_add_norm_angularDeriv_le_twelve_mul_norm_mul_exp_neg_two
      f ht θ
  have hnonneg : 0 ≤ flatTailCoordinateGradSup f t := by
    unfold flatTailCoordinateGradSup
    calc
      0 ≤ ‖positiveTailDampedFourierDerivPointwise f t (0 : AddCircle (2 * Real.pi))‖ +
          ‖positiveTailDampedFourierAngularDerivPointwise f t (0 : AddCircle (2 * Real.pi))‖ :=
        add_nonneg (norm_nonneg _) (norm_nonneg _)
      _ ≤ sSup (Set.range fun θ : AddCircle (2 * Real.pi) ↦
          ‖positiveTailDampedFourierDerivPointwise f t θ‖ +
            ‖positiveTailDampedFourierAngularDerivPointwise f t θ‖) :=
        le_csSup hbdd (Set.mem_range_self (0 : AddCircle (2 * Real.pi)))
  simpa using EndDecay.coordinate_sum_le_of_conformal_lower
    (a := flatTailCoordinateGradSup f t) (b := 0) (K := 12 * ‖f‖)
    hnonneg (by norm_num) hc₀ hlam (by simpa using hbound)

/-- A uniform lower comparison for a possibly angle-dependent conformal factor controls the
actual conformally scaled circle envelope.  The result supplies only the scalar arithmetic of
the conformal metric formula; no regular-end chart or identification with a geometric gradient
is asserted. -/
theorem flatTailConformalCoordinateGradSup_le_of_conformal_lower
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {lam : ℝ → AddCircle (2 * Real.pi) → ℝ} {t : ℝ}
    (ht : Real.log 2 ≤ t) (hlam : ∀ θ, c₀ * Real.exp (2 * t) ≤ lam t θ) :
    flatTailConformalCoordinateGradSup f lam t ≤
      (12 * ‖f‖) / Real.sqrt c₀ * Real.exp t ^ (-3 : ℝ) := by
  apply csSup_le
  · exact Set.range_nonempty _
  · rintro x ⟨θ, rfl⟩
    exact EndDecay.coordinate_sum_le_of_conformal_lower
      (a := ‖positiveTailDampedFourierDerivPointwise f t θ‖)
      (b := ‖positiveTailDampedFourierAngularDerivPointwise f t θ‖)
      (K := 12 * ‖f‖) (norm_nonneg _) (norm_nonneg _) hc₀
      (lam := fun _ ↦ lam t θ) (t := t) (by simpa using hlam θ)
      (norm_positiveTailDampedFourierDerivPointwise_add_norm_angularDeriv_le_twelve_mul_norm_mul_exp_neg_two
        f ht θ)

/-- The scalar exponential error control in an intrinsic regular-end factor gives the uniform
circle lower comparison needed by `flatTailConformalCoordinateGradSup`.  The angular residual is
still supplied explicitly; this theorem does not construct a conformal chart or a geometric
harmonic field. -/
theorem eventually_flatTailConformalCoordinateGradSup_le_of_conformal_asymptotic
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ)
    {lam ε : ℝ → AddCircle (2 * Real.pi) → ℝ} {E : ℝ → ℝ}
    (hlam : ∀ t θ, lam t θ = c * Real.exp (2 * t) * (1 + ε t θ))
    (hE : Asymptotics.IsBigO Filter.atTop E (fun t ↦ Real.exp (-μ * t)))
    (hε : ∀ t θ, |ε t θ| ≤ E t) :
    ∀ᶠ t in Filter.atTop,
      flatTailConformalCoordinateGradSup f lam t ≤
        (12 * ‖f‖) / Real.sqrt (c / 2) * Real.exp t ^ (-3 : ℝ) := by
  filter_upwards [Filter.eventually_atTop.2 ⟨Real.log 2, fun _ ht ↦ ht⟩,
    EndDecay.eventually_conformal_lower_of_isBigO_exp_neg hc hμ hE.neg_left] with t ht hlow
  apply flatTailConformalCoordinateGradSup_le_of_conformal_lower f (by linarith) ht
  intro θ
  rw [hlam t θ]
  have hfac : 1 - E t ≤ 1 + ε t θ := by
    linarith [neg_le_of_abs_le (hε t θ)]
  calc
    (c / 2) * Real.exp (2 * t) ≤ c * Real.exp (2 * t) * (1 - E t) := by
      simpa [sub_eq_add_neg] using hlow
    _ ≤ c * Real.exp (2 * t) * (1 + ε t θ) :=
      mul_le_mul_of_nonneg_left hfac (mul_nonneg hc.le (Real.exp_nonneg _))

/-- The factor asymptotic in a multiplicity-one intrinsic regular end gives the eventual
metric-scaled flat supremum decay. This consumes exactly the scalar factor part
`λ = c e^(2t) (1 + O(e^(-μt)))`; it neither constructs a conformal chart nor identifies the
flat tail with a geometric harmonic field. -/
theorem eventually_flatTailCoordinateGradSup_div_sqrt_conformal_asymptotic
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) {lam ε : ℝ → ℝ}
    (hlam : ∀ t, lam t = c * Real.exp (2 * t) * (1 + ε t))
    (hε : Asymptotics.IsBigO Filter.atTop ε (fun t ↦ Real.exp (-μ * t))) :
    ∀ᶠ t in Filter.atTop,
      flatTailCoordinateGradSup f t / Real.sqrt (lam t) ≤
        (12 * ‖f‖) / Real.sqrt (c / 2) * Real.exp t ^ (-3 : ℝ) := by
  filter_upwards [Filter.eventually_atTop.2 ⟨Real.log 2, fun _ ht ↦ ht⟩,
    EndDecay.eventually_conformal_lower_of_isBigO_exp_neg hc hμ hε] with t ht hlow
  apply flatTailCoordinateGradSup_div_sqrt_conformal_le f (by linarith) ht
  rw [hlam t]
  exact hlow

/-- At a positive polar radius, the cylindrical `rpow (-3)` factor is exactly `R⁻³`. -/
theorem exp_log_rpow_neg_three_eq_div_cu {R : ℝ} (hR : 0 < R) :
    Real.exp (Real.log R) ^ (-3 : ℝ) = 1 / R ^ 3 := by
  rw [Real.exp_log hR, Real.rpow_neg hR.le]
  rw [show R ^ (3 : ℝ) = R ^ (3 : ℕ) by exact Real.rpow_natCast R 3]
  rw [div_eq_mul_inv, one_mul]

/-- The flat positive Fourier tail supplies the paired polar `R⁻²` value and `R⁻³` conformally
scaled coordinate-envelope estimates after one finite radius.  This is the scalar rate package
needed by a future geometric transfer; it does not identify either envelope with the paper's
`supAbs` or `supGrad` fields. -/
theorem exists_flatTail_polar_envelope_bounds_of_conformal_asymptotic
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ)
    {lam ε : ℝ → AddCircle (2 * Real.pi) → ℝ} {E : ℝ → ℝ}
    (hlam : ∀ t θ, lam t θ = c * Real.exp (2 * t) * (1 + ε t θ))
    (hE : Asymptotics.IsBigO Filter.atTop E (fun t ↦ Real.exp (-μ * t)))
    (hε : ∀ t θ, |ε t θ| ≤ E t) :
    ∃ C R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      flatTailSupAbs f (Real.log R) ≤ C / R ^ 2 ∧
      flatTailConformalCoordinateGradSup f lam (Real.log R) ≤ C / R ^ 3 := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    (eventually_flatTailConformalCoordinateGradSup_le_of_conformal_asymptotic
      f hc hμ hlam hE hε)
  let K : ℝ := (12 * ‖f‖) / Real.sqrt (c / 2)
  let R₀ : ℝ := max 2 (Real.exp T)
  refine ⟨max (2 * ‖f‖) K, R₀, ?_, ?_⟩
  · exact le_trans (by norm_num) (le_max_left _ _)
  intro R hR
  have hRtwo : 2 ≤ R := le_trans (le_max_left _ _) hR
  have hRpos : 0 < R := by linarith
  have hRexp : Real.exp T ≤ R := le_trans (le_max_right _ _) hR
  have hlog : T ≤ Real.log R := by
    calc
      T = Real.log (Real.exp T) := (Real.log_exp T).symm
      _ ≤ Real.log R := Real.strictMonoOn_log.monotoneOn (Real.exp_pos T) hRpos hRexp
  constructor
  · calc
      flatTailSupAbs f (Real.log R) ≤ 2 * ‖f‖ / R ^ 2 :=
        flatTailSupAbs_at_log_le_two_mul_norm_div_sq f hRtwo
      _ ≤ max (2 * ‖f‖) K / R ^ 2 := by
        apply div_le_div_of_nonneg_right
        · exact le_max_left _ _
        · positivity
  · calc
      flatTailConformalCoordinateGradSup f lam (Real.log R) ≤
          K * Real.exp (Real.log R) ^ (-3 : ℝ) := by
        simpa [K] using hT (Real.log R) hlog
      _ = K / R ^ 3 := by rw [exp_log_rpow_neg_three_eq_div_cu hRpos]; ring
      _ ≤ max (2 * ‖f‖) K / R ^ 3 := by
        apply div_le_div_of_nonneg_right
        · exact le_max_right _ _
        · positivity

section AxiomCheck

/-- info: 'SteklovLean.CircleFourierL2.flatTailSupAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.flatTailSupAbs
/-- info: 'SteklovLean.CircleFourierL2.flatTailCoordinateGradSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.flatTailCoordinateGradSup
/-- info: 'SteklovLean.CircleFourierL2.flatTailConformalCoordinateGradSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.flatTailConformalCoordinateGradSup
/-- info: 'SteklovLean.CircleFourierL2.flatTailSupAbs_le_two_mul_norm_mul_exp_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.flatTailSupAbs_le_two_mul_norm_mul_exp_neg_two
/-- info: 'SteklovLean.CircleFourierL2.flatTailCoordinateGradSup_le_twelve_mul_norm_mul_exp_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.flatTailCoordinateGradSup_le_twelve_mul_norm_mul_exp_neg_two
/-- info: 'SteklovLean.CircleFourierL2.exp_neg_two_log_eq_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.exp_neg_two_log_eq_inv_sq
/-- info: 'SteklovLean.CircleFourierL2.flatTailSupAbs_at_log_le_two_mul_norm_div_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.flatTailSupAbs_at_log_le_two_mul_norm_div_sq
/-- info: 'SteklovLean.CircleFourierL2.flatTailCoordinateGradSup_at_log_le_twelve_mul_norm_div_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.flatTailCoordinateGradSup_at_log_le_twelve_mul_norm_div_sq
/-- info: 'SteklovLean.CircleFourierL2.flatTailCoordinateGradSup_div_sqrt_conformal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.flatTailCoordinateGradSup_div_sqrt_conformal_le
/-- info: 'SteklovLean.CircleFourierL2.flatTailConformalCoordinateGradSup_le_of_conformal_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.flatTailConformalCoordinateGradSup_le_of_conformal_lower
/-- info: 'SteklovLean.CircleFourierL2.eventually_flatTailConformalCoordinateGradSup_le_of_conformal_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.eventually_flatTailConformalCoordinateGradSup_le_of_conformal_asymptotic
/-- info: 'SteklovLean.CircleFourierL2.eventually_flatTailCoordinateGradSup_div_sqrt_conformal_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.eventually_flatTailCoordinateGradSup_div_sqrt_conformal_asymptotic
/-- info: 'SteklovLean.CircleFourierL2.exp_log_rpow_neg_three_eq_div_cu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.exp_log_rpow_neg_three_eq_div_cu
/-- info: 'SteklovLean.CircleFourierL2.exists_flatTail_polar_envelope_bounds_of_conformal_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.exists_flatTail_polar_envelope_bounds_of_conformal_asymptotic

end AxiomCheck

end SteklovLean.CircleFourierL2
