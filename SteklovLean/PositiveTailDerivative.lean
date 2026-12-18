module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CircleFourierL2
public import SteklovLean.ComplexModeODE
public import SteklovLean.EndDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
open MeasureTheory
noncomputable section
namespace SteklovLean.CircleFourierL2

/-- The elementary smoothing bound behind the `L²` longitudinal derivative at positive time. -/
theorem intCast_mul_exp_neg_mul_le_inv {n : ℤ} {t : ℝ}
    (ht : 0 < t) :
    (n : ℝ) * Real.exp (-(n : ℝ) * t) ≤ t⁻¹ := by
  have hle : (n : ℝ) * t ≤ Real.exp ((n : ℝ) * t) := by
    calc
      (n : ℝ) * t ≤ (n : ℝ) * t + 1 := by linarith
      _ ≤ Real.exp ((n : ℝ) * t) := Real.add_one_le_exp _
  rw [← one_div]
  apply (le_div_iff₀ ht).2
  calc
    (n : ℝ) * Real.exp (-(n : ℝ) * t) * t =
        ((n : ℝ) * t) * Real.exp (-(n : ℝ) * t) := by ring
    _ ≤ Real.exp ((n : ℝ) * t) * Real.exp (-(n : ℝ) * t) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; ring_nf; simp

/-- The coefficient sequence intended to be the positive-time longitudinal derivative. -/
def positiveTailDampedDerivCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (t : ℝ) (n : ℤ) : ℂ :=
  -(n : ℂ) * positiveTailDampedCoeff f t n

/-- At strictly positive time, the candidate longitudinal derivative is an honest `ℓ²` object. -/
noncomputable def positiveTailDampedDerivLp
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 < t) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨(positiveTailDampedDerivCoeff f t : PreLp (fun _ : ℤ ↦ ℂ)), by
    change Memℓp (positiveTailDampedDerivCoeff f t) 2
    have hmem : Memℓp (fun n : ℤ ↦ fourierCoeff f n) 2 := by
      simpa only [← circleFourierEquiv_apply] using lp.memℓp (circleFourierEquiv f)
    have hscaled : Memℓp (fun n : ℤ ↦ ((t⁻¹ : ℝ) : ℂ) * fourierCoeff f n) 2 :=
      hmem.const_mul ((t⁻¹ : ℝ) : ℂ)
    apply hscaled.mono'
    intro n
    by_cases h : (2 : ℤ) ≤ n
    · have hn : (0 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show (0 : ℤ) ≤ n by omega)
      have hbound := intCast_mul_exp_neg_mul_le_inv (n := n) ht
      have hnorm_exp : ‖(Real.exp (-(n : ℝ) * t) : ℂ)‖ =
          Real.exp (-(n : ℝ) * t) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      have hnorm_n : ‖(n : ℂ)‖ = (n : ℝ) := by
        rw [Complex.norm_intCast, abs_of_nonneg hn]
      calc
        ‖positiveTailDampedDerivCoeff f t n‖ =
            ((n : ℝ) * Real.exp (-(n : ℝ) * t)) * ‖fourierCoeff f n‖ := by
          rw [positiveTailDampedDerivCoeff, positiveTailDampedCoeff, ite_eq_left h,
            norm_mul, norm_neg, hnorm_n, norm_mul, hnorm_exp]
          ring
        _ ≤ t⁻¹ * ‖fourierCoeff f n‖ :=
          mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
        _ = ‖((t⁻¹ : ℝ) : ℂ) * fourierCoeff f n‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr ht.le)]
    · simp only [positiveTailDampedDerivCoeff, positiveTailDampedCoeff, ite_eq_right h,
        mul_zero, norm_zero]
      positivity⟩

/-- The positive-time candidate longitudinal derivative synthesized as an actual circle L2 function.

This definition alone does not assert that it is the L2 derivative of the damped synthesis. -/
noncomputable def positiveTailDampedDerivSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 < t) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  circleSynthesize (positiveTailDampedDerivLp f t ht)

/-- The actual positive-time longitudinal derivative has the sharp elementary L2 smoothing
bound inherited from its Fourier multiplier.  It is a flat-circle statement and does not assert
a weighted derivative slot at the cylinder origin. -/
theorem norm_positiveTailDampedDerivSynthesize_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    ‖positiveTailDampedDerivSynthesize f t ht‖ ≤ t⁻¹ * ‖f‖ := by
  rw [positiveTailDampedDerivSynthesize]
  calc
    ‖circleSynthesize (positiveTailDampedDerivLp f t ht)‖ =
        ‖positiveTailDampedDerivLp f t ht‖ :=
      (circleFourierEquiv.symm).norm_map _
    _ ≤ ‖((t⁻¹ : ℝ) : ℂ) • circleFourierEquiv f‖ := by
      apply lp.norm_mono (by norm_num)
      intro n
      simp only [positiveTailDampedDerivLp]
      change ‖positiveTailDampedDerivCoeff f t n‖ ≤
        ‖((↑(t⁻¹) : ℂ) • circleFourierEquiv f : lp (fun _ : ℤ ↦ ℂ) 2) n‖
      rw [show ((↑(t⁻¹) : ℂ) • circleFourierEquiv f : lp (fun _ : ℤ ↦ ℂ) 2) n =
          ((t⁻¹ : ℝ) : ℂ) * circleFourierEquiv f n by rfl,
        circleFourierEquiv_apply]
      by_cases hn : (2 : ℤ) ≤ n
      · have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
        have hbound := intCast_mul_exp_neg_mul_le_inv (n := n) ht
        calc
          ‖positiveTailDampedDerivCoeff f t n‖ =
              ((n : ℝ) * Real.exp (-(n : ℝ) * t)) * ‖fourierCoeff f n‖ := by
            rw [positiveTailDampedDerivCoeff, positiveTailDampedCoeff, ite_eq_left hn,
              norm_mul, norm_neg, Complex.norm_intCast, abs_of_nonneg hn0, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
            ring
          _ ≤ t⁻¹ * ‖fourierCoeff f n‖ :=
            mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
          _ = ‖((t⁻¹ : ℝ) : ℂ) * fourierCoeff f n‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.mpr ht.le)]
      · simp [positiveTailDampedDerivCoeff, positiveTailDampedCoeff, hn]
        positivity
    _ = t⁻¹ * ‖f‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr ht.le), (circleFourierEquiv).norm_map]

/-- The full integer-indexed Fourier summand of the positive-time derivative candidate. -/
def positiveTailDampedIntFourierDerivTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (n : ℤ) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  positiveTailDampedDerivCoeff f t n • @fourierLp (2 * Real.pi) inferInstance 2 inferInstance n

/-- The synthesized derivative candidate is the `L²` sum of its full Fourier series.  It does
not by itself say that this object differentiates `positiveTailDampedSynthesize`. -/
theorem hasSum_positiveTailDampedIntFourierDerivSeries
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 < t) :
    HasSum (positiveTailDampedIntFourierDerivTerm f t)
      (positiveTailDampedDerivSynthesize f t ht) := by
  change HasSum (fun n ↦ positiveTailDampedDerivCoeff f t n • fourierLp 2 n)
    (circleSynthesize (positiveTailDampedDerivLp f t ht))
  exact hasSum_circleSynthesize_fourier_series_L2 (positiveTailDampedDerivLp f t ht)

/-- The natural positive Fourier series of derivative terms sums to the canonical derivative
candidate.  Combined with the differentiated-series theorem, this removes the former
natural-versus-integer indexing mismatch. -/
theorem hasSum_positiveTailDampedFourierDerivTerms
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ positiveTailDampedFourierDerivTerm f k t)
      (positiveTailDampedDerivSynthesize f t ht) := by
  have hvanish (n : ℤ) (hn : n < 2) :
      positiveTailDampedIntFourierDerivTerm f t n = 0 := by
    rw [positiveTailDampedIntFourierDerivTerm, positiveTailDampedDerivCoeff,
      positiveTailDampedCoeff, ite_eq_right (by omega)]
    simp
  have hsum := hasSum_nat_of_int_eq_zero_of_lt_two
    (hasSum_positiveTailDampedIntFourierDerivSeries f t ht) hvanish
  refine hsum.congr_fun (fun k ↦ ?_)
  rw [positiveTailDampedFourierDerivTerm, positiveTailDampedIntFourierDerivTerm,
    positiveTailDampedDerivCoeff, positiveTailDampedCoeff, ite_eq_left (by omega)]
  push_cast
  rfl

/-- One explicit continuous circle representative of a positive Fourier longitudinal-derivative
term. -/
noncomputable def positiveTailDampedFourierDerivContinuousTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (k : ℕ) (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  ((-((k + 2 : ℕ) : ℂ) *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ))) • fourier (↑(k + 2) : ℤ))

/-- At every positive time the explicit continuous longitudinal-derivative terms are absolutely
summable in the uniform norm. -/
theorem summable_positiveTailDampedFourierDerivContinuousTerms
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦ positiveTailDampedFourierDerivContinuousTerm f k t := by
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * (((k + 2 : ℕ) : ℝ) *
    Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 1 * Real.exp (-(t / 2) * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 (by linarith)
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)) := by
    simpa [pow_one] using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  apply Summable.of_norm
  refine hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  simpa only [positiveTailDampedFourierDerivContinuousTerm, norm_smul, fourier_norm, mul_one,
    positiveTailDampedFourierDerivTerm, orthonormal_fourier.norm_eq_one] using
    (norm_positiveTailDampedFourierDerivTerm_le f (t := t) (s := t) (by linarith) k)

/-- The uniformly convergent continuous Fourier series representing the positive-time
longitudinal derivative. -/
noncomputable def positiveTailDampedFourierDerivContinuous
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  ∑' k : ℕ, positiveTailDampedFourierDerivContinuousTerm f k t

/-- The explicit continuous longitudinal-derivative section has exactly the canonical `L²`
derivative synthesis at every positive time. This is a fixed-slice result, not yet a joint
representative or weak derivative identity. -/
theorem toLp_positiveTailDampedFourierDerivContinuous_eq
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ
      (positiveTailDampedFourierDerivContinuous f t) =
      positiveTailDampedDerivSynthesize f t ht := by
  have hsum : Summable (fun k : ℕ ↦ positiveTailDampedFourierDerivContinuousTerm f k t) :=
    summable_positiveTailDampedFourierDerivContinuousTerms f ht
  rw [positiveTailDampedFourierDerivContinuous]
  rw [(ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ).map_tsum hsum]
  rw [← (hasSum_positiveTailDampedFourierDerivTerms f t ht).tsum_eq]
  apply tsum_congr
  intro k
  simp [positiveTailDampedFourierDerivContinuousTerm, positiveTailDampedFourierDerivTerm,
    fourierLp]

/-- The explicit scalar Fourier series for the positive-time longitudinal derivative. -/
noncomputable def positiveTailDampedFourierDerivPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  ∑' k : ℕ, (-((k + 2 : ℕ) : ℂ) *
    (((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ))) * fourier (↑(k + 2) : ℤ) θ)

/-- At positive time, the concrete longitudinal-coordinate derivative representative is bounded
uniformly in the angle by the exact `ℓ¹` mass of its differentiated Fourier terms. This is only
a flat coordinate-series estimate: no Riemannian gradient or regular-end transfer is asserted. -/
theorem norm_positiveTailDampedFourierDerivPointwise_le_tsum_norm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    ‖positiveTailDampedFourierDerivPointwise f t θ‖ ≤
      ∑' k : ℕ, ‖(-((k + 2 : ℕ) : ℂ)) *
        ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
          fourierCoeff f (↑(k + 2) : ℤ))‖ := by
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * (((k + 2 : ℕ) : ℝ) *
    Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 1 * Real.exp (-(t / 2) * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 (by linarith)
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)) := by
    simpa [pow_one] using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  have hnorm : Summable (fun k : ℕ ↦ ‖((-((k + 2 : ℕ) : ℂ)) *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ))) * fourier (↑(k + 2) : ℤ) θ‖) := by
    refine hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    have hhalf : t / 2 < t := by linarith
    have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    have harg : -((k + 2 : ℕ) : ℝ) * t ≤
        -((k + 2 : ℕ) : ℝ) * (t / 2) := by nlinarith
    have hexp := Real.exp_le_exp.mpr harg
    have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), fourier_apply, Circle.norm_coe]
    calc
      ((k + 2 : ℕ) : ℝ) *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * t) *
            ‖fourierCoeff f (↑(k + 2) : ℤ)‖) * 1 =
          ((k + 2 : ℕ) : ℝ) *
            Real.exp (-((k + 2 : ℕ) : ℝ) * t) *
              ‖fourierCoeff f (↑(k + 2) : ℤ)‖ := by ring
      _ ≤ ((k + 2 : ℕ) : ℝ) *
          Real.exp (-((k + 2 : ℕ) : ℝ) * t) * ‖f‖ := by gcongr
      _ ≤ ((k + 2 : ℕ) : ℝ) *
          Real.exp (-((k + 2 : ℕ) : ℝ) * (t / 2)) * ‖f‖ := by gcongr
      _ = u k := by dsimp [u]; ring
  calc
    ‖positiveTailDampedFourierDerivPointwise f t θ‖ =
        ‖∑' k : ℕ, ((-((k + 2 : ℕ) : ℂ)) *
          ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
            fourierCoeff f (↑(k + 2) : ℤ))) * fourier (↑(k + 2) : ℤ) θ‖ := rfl
    _ ≤ ∑' k : ℕ, ‖((-((k + 2 : ℕ) : ℂ)) *
          ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
            fourierCoeff f (↑(k + 2) : ℤ))) * fourier (↑(k + 2) : ℤ) θ‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ = ∑' k : ℕ, ‖(-((k + 2 : ℕ) : ℂ)) *
          ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
            fourierCoeff f (↑(k + 2) : ℤ))‖ := by
      apply tsum_congr
      intro k
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

/-- Beyond `log 2`, the longitudinal-coordinate derivative of the explicitly constructed
positive Fourier tail has the same rate-two uniform bound as its value, with the numerical
constant `6`.  The angular-coordinate derivative has the same norm by
`norm_positiveTailDampedFourierAngularDerivPointwise`.  This is still only a flat coordinate
series estimate: it does not construct the paper's `supGrad`, a regular-end chart, or the
geometric decay field. -/
theorem norm_positiveTailDampedFourierDerivPointwise_le_six_mul_norm_mul_exp_neg_two
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : Real.log 2 ≤ t) (θ : AddCircle (2 * Real.pi)) :
    ‖positiveTailDampedFourierDerivPointwise f t θ‖ ≤
      6 * ‖f‖ * Real.exp (-2 * t) := by
  have htpos : 0 < t := lt_of_lt_of_le (Real.log_pos (by norm_num)) ht
  have hratio : Real.exp (-t) ≤ 1 / 2 := by
    calc
      Real.exp (-t) ≤ Real.exp (-Real.log 2) :=
        Real.exp_le_exp.mpr (neg_le_neg ht)
      _ = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
  have hratio_nonneg : 0 ≤ Real.exp (-t) := Real.exp_nonneg _
  have hratio_lt_one : Real.exp (-t) < 1 := lt_of_le_of_lt hratio (by norm_num)
  have hterm : ∀ k : ℕ,
      ‖(-((k + 2 : ℕ) : ℂ)) *
        ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
          fourierCoeff f (↑(k + 2) : ℤ))‖ ≤
        ‖f‖ * (((k + 2 : ℕ) : ℝ) *
          (Real.exp (-2 * t) * Real.exp (-t) ^ k)) := by
    intro k
    have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
    have hfactor : Real.exp (-((k + 2 : ℕ) : ℝ) * t) =
        Real.exp (-2 * t) * Real.exp (-t) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring_nf
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    calc
      ((k + 2 : ℕ) : ℝ) * (Real.exp (-((k + 2 : ℕ) : ℝ) * t) *
          ‖fourierCoeff f (↑(k + 2) : ℤ)‖) ≤
        ((k + 2 : ℕ) : ℝ) * (Real.exp (-((k + 2 : ℕ) : ℝ) * t) * ‖f‖) := by
          gcongr
      _ = ‖f‖ * (((k + 2 : ℕ) : ℝ) *
          (Real.exp (-2 * t) * Real.exp (-t) ^ k)) := by
          rw [hfactor]
          ring_nf
  have hleft : Summable (fun k : ℕ ↦ ‖(-((k + 2 : ℕ) : ℂ)) *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ))‖) := by
    let u : ℕ → ℝ := fun k ↦ ‖f‖ * (((k + 2 : ℕ) : ℝ) *
      Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)))
    have hbase : Summable fun n : ℕ ↦
        (n : ℝ) ^ 1 * Real.exp (-(t / 2) * (n : ℝ)) :=
      Real.summable_pow_mul_exp_neg_nat_mul 1 (by linarith)
    have htail : Summable fun k : ℕ ↦
        ((k + 2 : ℕ) : ℝ) * Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)) := by
      simpa [pow_one] using (summable_nat_add_iff 2).mpr hbase
    have hu : Summable u := htail.mul_left ‖f‖
    refine hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    have hhalf : t / 2 < t := by linarith
    have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    have harg : -((k + 2 : ℕ) : ℝ) * t ≤
        -((k + 2 : ℕ) : ℝ) * (t / 2) := by nlinarith
    have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
    have hexp : Real.exp (-((k + 2 : ℕ) : ℝ) * t) ≤
        Real.exp (-((k + 2 : ℕ) : ℝ) * (t / 2)) :=
      Real.exp_le_exp.mpr harg
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    calc
      ((k + 2 : ℕ) : ℝ) * (Real.exp (-((k + 2 : ℕ) : ℝ) * t) *
          ‖fourierCoeff f (↑(k + 2) : ℤ)‖) ≤
        ((k + 2 : ℕ) : ℝ) * (Real.exp (-((k + 2 : ℕ) : ℝ) * t) * ‖f‖) := by
          gcongr
      _ ≤ ((k + 2 : ℕ) : ℝ) *
          Real.exp (-((k + 2 : ℕ) : ℝ) * (t / 2)) * ‖f‖ := by
          have hprod : Real.exp (-((k + 2 : ℕ) : ℝ) * t) * ‖f‖ ≤
              Real.exp (-((k + 2 : ℕ) : ℝ) * (t / 2)) * ‖f‖ :=
            mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hk
      _ = u k := by dsimp [u]; ring_nf
  have hright : Summable (fun k : ℕ ↦ ‖f‖ * (((k + 2 : ℕ) : ℝ) *
      (Real.exp (-2 * t) * Real.exp (-t) ^ k))) := by
    have hpoly : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * Real.exp (-t) ^ k := by
      have hgeometric : Summable fun k : ℕ ↦ (Real.exp (-t)) ^ k :=
        summable_geometric_of_norm_lt_one (by simpa using hratio_lt_one)
      have hlinear : Summable fun k : ℕ ↦ (k : ℝ) * Real.exp (-t) ^ k :=
        (hasSum_coe_mul_geometric_of_norm_lt_one (by simpa using hratio_lt_one)).summable
      exact (hlinear.add (hgeometric.mul_left 2)).congr (fun k ↦ by
        push_cast
        ring_nf)
    exact ((hpoly.mul_left (Real.exp (-2 * t))).mul_left ‖f‖).congr (fun k ↦ by ring_nf)
  have hseries :
      (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * Real.exp (-t) ^ k) ≤ 6 := by
    have hhalf_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hhalf_lt_one : (1 / 2 : ℝ) < 1 := by norm_num
    have hpoly : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * Real.exp (-t) ^ k := by
      have hgeometric : Summable fun k : ℕ ↦ (Real.exp (-t)) ^ k :=
        summable_geometric_of_norm_lt_one (by simpa using hratio_lt_one)
      have hlinear : Summable fun k : ℕ ↦ (k : ℝ) * Real.exp (-t) ^ k :=
        (hasSum_coe_mul_geometric_of_norm_lt_one (by simpa using hratio_lt_one)).summable
      exact (hlinear.add (hgeometric.mul_left 2)).congr (fun k ↦ by
        push_cast
        ring_nf)
    have hhalfgeometric : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k :=
      summable_geometric_of_norm_lt_one (by norm_num)
    have hhalflinear : Summable fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
    have hhalfsecond : Summable fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k :=
      hhalfgeometric.mul_left 2
    have hhalfpoly : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
      exact (hhalflinear.add (hhalfgeometric.mul_left 2)).congr (fun k ↦ by
        push_cast
        ring_nf)
    calc
      (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * Real.exp (-t) ^ k) ≤
          ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
        apply Summable.tsum_le_tsum _ hpoly hhalfpoly
        intro k
        have hpow : Real.exp (-t) ^ k ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ hratio_nonneg hratio k
        gcongr
      _ = 6 := by
        rw [show (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) =
            (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k + 2 * (1 / 2 : ℝ) ^ k) by
              funext k; push_cast; ring_nf, hhalflinear.tsum_add hhalfsecond,
          tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1),
          tsum_mul_left,
          tsum_geometric_of_lt_one hhalf_nonneg hhalf_lt_one]
        norm_num
  calc
    ‖positiveTailDampedFourierDerivPointwise f t θ‖ ≤
        ∑' k : ℕ, ‖(-((k + 2 : ℕ) : ℂ)) *
          ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
            fourierCoeff f (↑(k + 2) : ℤ))‖ :=
      norm_positiveTailDampedFourierDerivPointwise_le_tsum_norm f htpos θ
    _ ≤ ∑' k : ℕ, ‖f‖ * (((k + 2 : ℕ) : ℝ) *
        (Real.exp (-2 * t) * Real.exp (-t) ^ k)) :=
      Summable.tsum_le_tsum hterm hleft hright
    _ = ‖f‖ * Real.exp (-2 * t) *
        (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * Real.exp (-t) ^ k) := by
      have hsplit :
          (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) *
              (Real.exp (-2 * t) * Real.exp (-t) ^ k)) =
            Real.exp (-2 * t) *
              (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * Real.exp (-t) ^ k) := by
        calc
          (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) *
              (Real.exp (-2 * t) * Real.exp (-t) ^ k)) =
            ∑' k : ℕ, Real.exp (-2 * t) *
              (((k + 2 : ℕ) : ℝ) * Real.exp (-t) ^ k) := by
                apply tsum_congr
                intro k
                ring_nf
          _ = Real.exp (-2 * t) *
              (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * Real.exp (-t) ^ k) := tsum_mul_left
      calc
        (∑' k : ℕ, ‖f‖ * (((k + 2 : ℕ) : ℝ) *
            (Real.exp (-2 * t) * Real.exp (-t) ^ k))) =
            ‖f‖ * (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) *
              (Real.exp (-2 * t) * Real.exp (-t) ^ k)) := tsum_mul_left
        _ = ‖f‖ * (Real.exp (-2 * t) *
            (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * Real.exp (-t) ^ k)) := by rw [hsplit]
        _ = ‖f‖ * Real.exp (-2 * t) *
            (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * Real.exp (-t) ^ k) := by
              rw [mul_assoc]
    _ ≤ ‖f‖ * Real.exp (-2 * t) * 6 := by gcongr
    _ = 6 * ‖f‖ * Real.exp (-2 * t) := by ring_nf

/-- The explicit longitudinal-derivative Fourier series is jointly continuous on every closed
positive cylinder tail. -/
theorem continuousOn_uncurry_positiveTailDampedFourierDerivPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    ContinuousOn (Function.uncurry (positiveTailDampedFourierDerivPointwise f))
      (Set.Ici s ×ˢ Set.univ) := by
  unfold positiveTailDampedFourierDerivPointwise Function.uncurry
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * (((k + 2 : ℕ) : ℝ) *
    Real.exp (-s * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 1 * Real.exp (-s * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 (by linarith)
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * Real.exp (-s * ((k + 2 : ℕ) : ℝ)) := by
    simpa [pow_one] using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  apply continuousOn_tsum (u := u)
  · intro k
    fun_prop
  · exact hu
  · intro k p hp
    rcases hp with ⟨ht, -⟩
    have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left ht hk
    have harg : -((k + 2 : ℕ) : ℝ) * p.1 ≤
        -((k + 2 : ℕ) : ℝ) * s := by
      nlinarith [hmul]
    have hexp : Real.exp (-((k + 2 : ℕ) : ℝ) * p.1) ≤
        Real.exp (-((k + 2 : ℕ) : ℝ) * s) := Real.exp_le_exp.mpr harg
    have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), fourier_apply, Circle.norm_coe]
    calc
      ((k + 2 : ℕ) : ℝ) *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * p.1) *
            ‖fourierCoeff f (↑(k + 2) : ℤ)‖) * 1 ≤
        ((k + 2 : ℕ) : ℝ) *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * p.1) * ‖f‖) * 1 := by gcongr
      _ ≤ ((k + 2 : ℕ) : ℝ) *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * s) * ‖f‖) * 1 := by gcongr
      _ = u k := by dsimp [u]; ring

/-- The continuous derivative section evaluates to the explicit scalar Fourier representative
at every positive time. -/
theorem positiveTailDampedFourierDerivContinuous_apply
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    positiveTailDampedFourierDerivContinuous f t θ =
      positiveTailDampedFourierDerivPointwise f t θ := by
  have hsum : Summable (fun k : ℕ ↦ positiveTailDampedFourierDerivContinuousTerm f k t) :=
    summable_positiveTailDampedFourierDerivContinuousTerms f ht
  rw [positiveTailDampedFourierDerivContinuous, ← ContinuousMap.tsum_apply hsum θ]
  rw [positiveTailDampedFourierDerivPointwise]
  apply tsum_congr
  intro k
  simp [positiveTailDampedFourierDerivContinuousTerm, smul_eq_mul]

/-- After every positive longitudinal shift, the explicit derivative Fourier representative is
jointly almost-everywhere strongly measurable on the actual product measure. -/
theorem aestronglyMeasurable_uncurry_positiveTailDampedFourierDerivPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2)
      ((volume.prod (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)).restrict
        (Set.Ioi 0 ×ˢ Set.univ)) := by
  let shift : ℝ × AddCircle (2 * Real.pi) → ℝ × AddCircle (2 * Real.pi) :=
    fun p ↦ (p.1 + s, p.2)
  have hshift : Continuous shift := by
    dsimp [shift]
    fun_prop
  have hmaps : Set.MapsTo shift (Set.Ioi 0 ×ˢ Set.univ) (Set.Ici s ×ˢ Set.univ) := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    change 0 < t at ht
    exact ⟨by change s ≤ t + s; linarith, hθ⟩
  have hcont : ContinuousOn
      (Function.uncurry (positiveTailDampedFourierDerivPointwise f) ∘ shift)
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuousOn_uncurry_positiveTailDampedFourierDerivPointwise f hs).comp
      hshift.continuousOn hmaps
  convert hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ) using 1
  ext p
  rfl

/-- The circle integral of the squared norm of the explicit derivative Fourier representative is
exactly the squared norm of its canonical derivative `L²` slice. -/
theorem integral_norm_sq_positiveTailDampedFourierDerivPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    (∫ θ : AddCircle (2 * Real.pi), ‖positiveTailDampedFourierDerivPointwise f t θ‖ ^ 2
      ∂@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) =
      ‖positiveTailDampedDerivSynthesize f t ht‖ ^ 2 := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  let g : C(AddCircle (2 * Real.pi), ℂ) := positiveTailDampedFourierDerivContinuous f t
  have hmem : MemLp (g : AddCircle (2 * Real.pi) → ℂ) 2 μ := ContinuousMap.memLp μ ℂ g
  have hnorm : ‖ContinuousMap.toLp 2 μ ℂ g‖ =
      Real.sqrt (∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ) := by
    calc
      ‖ContinuousMap.toLp 2 μ ℂ g‖ = ‖hmem.toLp g‖ := rfl
      _ = (eLpNorm (g : AddCircle (2 * Real.pi) → ℂ) 2 μ).toReal := Lp.norm_toLp g hmem
      _ = Real.sqrt (∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ) := by
        have hnonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ :=
          integral_nonneg fun _ ↦ sq_nonneg _
        rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
        norm_num
        rw [ENNReal.toReal_ofReal]
        · rw [Real.sqrt_eq_rpow]
        · exact Real.rpow_nonneg hnonneg _
  have hslice : ContinuousMap.toLp 2 μ ℂ g = positiveTailDampedDerivSynthesize f t ht := by
    simpa only [μ, g] using toLp_positiveTailDampedFourierDerivContinuous_eq f ht
  rw [hslice] at hnorm
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hnorm
  have hint_nonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hpoint : ∀ θ : AddCircle (2 * Real.pi),
      g θ = positiveTailDampedFourierDerivPointwise f t θ := by
    intro θ
    simpa only [g] using positiveTailDampedFourierDerivContinuous_apply f ht θ
  calc
    (∫ θ : AddCircle (2 * Real.pi), ‖positiveTailDampedFourierDerivPointwise f t θ‖ ^ 2 ∂μ) =
        ∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards with θ
          rw [hpoint θ]
    _ = ‖positiveTailDampedDerivSynthesize f t ht‖ ^ 2 := by
      nlinarith [Real.sq_sqrt hint_nonneg]

/-- The damped-tail synthesis made total by setting it to zero at negative cylinder times.
The Paper 1 end is used only at positive time; this definition lets the ordinary Lean derivative
record that domain restriction explicitly rather than hiding it in an undefined partial function. -/
noncomputable def positiveTailDampedSynthesizePos
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  if ht : 0 ≤ t then positiveTailDampedSynthesize f t ht else 0

/-- At every strictly positive cylinder time, the canonical damped-tail `L²` synthesis is
differentiable and its derivative is the separately synthesized coefficientwise derivative.
This is still a flat-circle theorem; it does not assert harmonicity or a geometric-end model. -/
theorem hasDerivAt_positiveTailDampedSynthesizePos
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (𝕜 := ℝ) (positiveTailDampedSynthesizePos f)
      (positiveTailDampedDerivSynthesize f t ht) t := by
  have hseries := hasDerivAt_tsum_positiveTailDampedFourierTerm f ht
  rw [(hasSum_positiveTailDampedFourierDerivTerms f t ht).tsum_eq] at hseries
  refine hseries.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [positiveTailDampedSynthesizePos, dite_eq_left hs.le]
  exact (hasSum_positiveTailDampedFourierSeries f s hs.le).tsum_eq.symm

/-- The second longitudinal derivative of the canonical tail, defined as the actual `L²` sum
of the already proved second-derivative Fourier modes. -/
noncomputable def positiveTailDampedSecondDerivSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  ∑' k : ℕ, positiveTailDampedFourierSecondDerivTerm f k t

/-- The angular second Fourier multiplier of the constructed damped tail. It is defined only
as an `L²` multiplier object, the negative of the separately constructed longitudinal second
derivative; no angular weak derivative is asserted here. -/
noncomputable def positiveTailDampedAngularSecondSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (t : ℝ) :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  -positiveTailDampedSecondDerivSynthesize f t

/-- One explicit continuous circle representative of a positive Fourier second-longitudinal
derivative term. -/
noncomputable def positiveTailDampedFourierSecondDerivContinuousTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (k : ℕ) (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  (((((k + 2 : ℕ) : ℂ) ^ 2) *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ))) • fourier (↑(k + 2) : ℤ))

/-- At every positive time the explicit continuous second-longitudinal derivative terms are
absolutely summable in the uniform norm. -/
theorem summable_positiveTailDampedFourierSecondDerivContinuousTerms
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦ positiveTailDampedFourierSecondDerivContinuousTerm f k t := by
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
    Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-(t / 2) * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 (by linarith)
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)) := by
    simpa using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  apply Summable.of_norm
  refine hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  simpa only [positiveTailDampedFourierSecondDerivContinuousTerm, norm_smul, fourier_norm,
    mul_one, positiveTailDampedFourierSecondDerivTerm, orthonormal_fourier.norm_eq_one] using
    (norm_positiveTailDampedFourierSecondDerivTerm_le f (t := t) (s := t) (by linarith) k)

/-- The uniformly convergent continuous Fourier series representing the positive-time second
longitudinal derivative. -/
noncomputable def positiveTailDampedFourierSecondDerivContinuous
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  ∑' k : ℕ, positiveTailDampedFourierSecondDerivContinuousTerm f k t

/-- The explicit continuous second-longitudinal derivative section has exactly the canonical
`L²` second-derivative synthesis at every positive time. This is a fixed-slice result only. -/
theorem toLp_positiveTailDampedFourierSecondDerivContinuous_eq
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ
      (positiveTailDampedFourierSecondDerivContinuous f t) =
      positiveTailDampedSecondDerivSynthesize f t := by
  have hsum : Summable (fun k : ℕ ↦ positiveTailDampedFourierSecondDerivContinuousTerm f k t) :=
    summable_positiveTailDampedFourierSecondDerivContinuousTerms f ht
  rw [positiveTailDampedFourierSecondDerivContinuous]
  rw [(ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ).map_tsum hsum]
  rw [positiveTailDampedSecondDerivSynthesize]
  apply tsum_congr
  intro k
  simp [positiveTailDampedFourierSecondDerivContinuousTerm,
    positiveTailDampedFourierSecondDerivTerm, fourierLp]

/-- The explicit scalar Fourier series for the positive-time second longitudinal derivative. -/
noncomputable def positiveTailDampedFourierSecondDerivPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  ∑' k : ℕ, (((k + 2 : ℕ) : ℂ) ^ 2) *
    (((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) θ)

/-- The explicit second-longitudinal derivative Fourier series is jointly continuous on every
closed positive cylinder tail. -/
theorem continuousOn_uncurry_positiveTailDampedFourierSecondDerivPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    ContinuousOn (Function.uncurry (positiveTailDampedFourierSecondDerivPointwise f))
      (Set.Ici s ×ˢ Set.univ) := by
  unfold positiveTailDampedFourierSecondDerivPointwise Function.uncurry
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
    Real.exp (-s * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-s * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 (by linarith)
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-s * ((k + 2 : ℕ) : ℝ)) := by
    simpa using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  apply continuousOn_tsum (u := u)
  · intro k
    fun_prop
  · exact hu
  · intro k p hp
    rcases hp with ⟨ht, -⟩
    have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left ht hk
    have harg : -((k + 2 : ℕ) : ℝ) * p.1 ≤
        -((k + 2 : ℕ) : ℝ) * s := by
      nlinarith [hmul]
    have hexp : Real.exp (-((k + 2 : ℕ) : ℝ) * p.1) ≤
        Real.exp (-((k + 2 : ℕ) : ℝ) * s) := Real.exp_le_exp.mpr harg
    have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), fourier_apply, Circle.norm_coe]
    calc
      ((k + 2 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * p.1) *
            ‖fourierCoeff f (↑(k + 2) : ℤ)‖ * 1) ≤
        ((k + 2 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * p.1) * ‖f‖ * 1) := by gcongr
      _ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * s) * ‖f‖ * 1) := by gcongr
      _ = u k := by dsimp [u]; ring

/-- The continuous second-longitudinal derivative section evaluates to the explicit scalar
Fourier representative at every positive time. -/
theorem positiveTailDampedFourierSecondDerivContinuous_apply
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    positiveTailDampedFourierSecondDerivContinuous f t θ =
      positiveTailDampedFourierSecondDerivPointwise f t θ := by
  have hsum : Summable (fun k : ℕ ↦ positiveTailDampedFourierSecondDerivContinuousTerm f k t) :=
    summable_positiveTailDampedFourierSecondDerivContinuousTerms f ht
  rw [positiveTailDampedFourierSecondDerivContinuous, ← ContinuousMap.tsum_apply hsum θ]
  rw [positiveTailDampedFourierSecondDerivPointwise]
  apply tsum_congr
  intro k
  simp [positiveTailDampedFourierSecondDerivContinuousTerm, smul_eq_mul]
  ring

/-- The scalar representative of the flat angular multiplier is the negative of the scalar
second-longitudinal representative. This definition does not assert that it is an angular weak
derivative; it only makes the already constructed Fourier multiplier pointwise available. -/
noncomputable def positiveTailDampedFourierAngularSecondPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  -positiveTailDampedFourierSecondDerivPointwise f t θ

/-- A continuous circle representative for the same scalar angular multiplier at positive time.
It is a multiplier representative, not a theorem about differentiation in the circle variable. -/
noncomputable def positiveTailDampedFourierAngularSecondContinuous
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  -positiveTailDampedFourierSecondDerivContinuous f t

/-- The pointwise angular multiplier is jointly continuous on every closed positive tail because
it is the negative of the explicit second-longitudinal Fourier representative. -/
theorem continuousOn_uncurry_positiveTailDampedFourierAngularSecondPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    ContinuousOn (Function.uncurry (positiveTailDampedFourierAngularSecondPointwise f))
      (Set.Ici s ×ˢ Set.univ) := by
  change ContinuousOn
    (-(Function.uncurry (positiveTailDampedFourierSecondDerivPointwise f)))
    (Set.Ici s ×ˢ Set.univ)
  exact (continuousOn_uncurry_positiveTailDampedFourierSecondDerivPointwise f hs).neg

/-- The continuous angular-multiplier section evaluates to its explicit scalar representative.
This is pointwise bookkeeping for the multiplier only, not angular differentiability. -/
theorem positiveTailDampedFourierAngularSecondContinuous_apply
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    positiveTailDampedFourierAngularSecondContinuous f t θ =
      positiveTailDampedFourierAngularSecondPointwise f t θ := by
  simp only [positiveTailDampedFourierAngularSecondContinuous,
    positiveTailDampedFourierAngularSecondPointwise, ContinuousMap.neg_apply]
  rw [positiveTailDampedFourierSecondDerivContinuous_apply f ht θ]

/-- On the period-`2π` coordinate cover of the additive circle, the `n`th Fourier character has
derivative `i n` times itself. This is the normalized basis calculation used below; it does not
yet differentiate an infinite Fourier series. -/
private theorem hasDerivAt_fourier_two_pi (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ fourier n (y : AddCircle (2 * Real.pi)))
      (Complex.I * (n : ℂ) * fourier n (x : AddCircle (2 * Real.pi))) x := by
  convert hasDerivAt_fourier (2 * Real.pi) n x using 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- The scalar first angular derivative suggested by termwise differentiation of the positive
Fourier tail on the period-`2π` coordinate cover.  The following theorem, rather than this
definition alone, supplies its derivative meaning. -/
noncomputable def positiveTailDampedFourierAngularDerivPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  ∑' k : ℕ, Complex.I * ((k + 2 : ℕ) : ℂ) *
    ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) θ

/-- The first angular Fourier representative is `-I` times the first longitudinal one. This is
the exact multiplier relation which transfers joint positive-tail continuity to the angular
representative; it makes no geometric assertion. -/
theorem positiveTailDampedFourierAngularDerivPointwise_eq_neg_I_mul
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    positiveTailDampedFourierAngularDerivPointwise f t θ =
      -Complex.I * positiveTailDampedFourierDerivPointwise f t θ := by
  unfold positiveTailDampedFourierAngularDerivPointwise
    positiveTailDampedFourierDerivPointwise
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  ring

/-- The flat coordinate angular and longitudinal derivative representatives have the same
pointwise norm. This multiplier equality does not identify either representative with a
Riemannian gradient on a geometric end. -/
theorem norm_positiveTailDampedFourierAngularDerivPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    ‖positiveTailDampedFourierAngularDerivPointwise f t θ‖ =
      ‖positiveTailDampedFourierDerivPointwise f t θ‖ := by
  rw [positiveTailDampedFourierAngularDerivPointwise_eq_neg_I_mul,
    norm_mul, norm_neg, Complex.norm_I, one_mul]

/-- The explicit mixed flat-coordinate representative is the longitudinal derivative of the
first angular Fourier multiplier.  This is only a chosen scalar representative until the
following derivative theorem is applied; it makes no intrinsic or geometric Hessian claim. -/
noncomputable def positiveTailDampedFourierMixedDerivPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  -Complex.I * positiveTailDampedFourierSecondDerivPointwise f t θ

/-- The mixed representative has exactly the same pointwise norm as the selected second
longitudinal representative.  This is Fourier-multiplier bookkeeping on the flat cylinder. -/
theorem norm_positiveTailDampedFourierMixedDerivPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    ‖positiveTailDampedFourierMixedDerivPointwise f t θ‖ =
      ‖positiveTailDampedFourierSecondDerivPointwise f t θ‖ := by
  simp [positiveTailDampedFourierMixedDerivPointwise, Complex.norm_I]

/-- The flat angular-coordinate derivative inherits the explicit uniform rate-two bound from
the longitudinal derivative through the exact `-I` multiplier.  This remains a coordinate-series
statement and does not identify a Riemannian gradient or the paper's `supGrad`. -/
theorem norm_positiveTailDampedFourierAngularDerivPointwise_le_six_mul_norm_mul_exp_neg_two
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : Real.log 2 ≤ t) (θ : AddCircle (2 * Real.pi)) :
    ‖positiveTailDampedFourierAngularDerivPointwise f t θ‖ ≤
      6 * ‖f‖ * Real.exp (-2 * t) := by
  rw [norm_positiveTailDampedFourierAngularDerivPointwise]
  exact norm_positiveTailDampedFourierDerivPointwise_le_six_mul_norm_mul_exp_neg_two f ht θ

/-- On the flat positive cylinder, the sum of the absolute coordinate-derivative sizes of the
explicit positive Fourier tail has uniform rate-two decay.  This combines the genuine radial and
lifted-angular bounds, but is not a Riemannian gradient estimate: no regular-end metric,
coordinate transfer, or paper `supGrad` field is constructed here. -/
theorem norm_positiveTailDampedFourierDerivPointwise_add_norm_angularDeriv_le_twelve_mul_norm_mul_exp_neg_two
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : Real.log 2 ≤ t) (θ : AddCircle (2 * Real.pi)) :
    ‖positiveTailDampedFourierDerivPointwise f t θ‖ +
        ‖positiveTailDampedFourierAngularDerivPointwise f t θ‖ ≤
      12 * ‖f‖ * Real.exp (-2 * t) := by
  calc
    ‖positiveTailDampedFourierDerivPointwise f t θ‖ +
        ‖positiveTailDampedFourierAngularDerivPointwise f t θ‖ ≤
        6 * ‖f‖ * Real.exp (-2 * t) + 6 * ‖f‖ * Real.exp (-2 * t) :=
      add_le_add
        (norm_positiveTailDampedFourierDerivPointwise_le_six_mul_norm_mul_exp_neg_two f ht θ)
        (norm_positiveTailDampedFourierAngularDerivPointwise_le_six_mul_norm_mul_exp_neg_two f ht θ)
    _ = 12 * ‖f‖ * Real.exp (-2 * t) := by ring

/-- The constructed flat tail satisfies the two-coordinate conformal scaling estimate whenever
the displayed scalar metric factor has the usual lower end comparison.  This is an application
of the scalar bridge to the actual Fourier representative, but still does not construct that
factor from a regular end or identify this coordinate sum with `|∇_g u|`. -/
theorem positiveTailDampedFourier_coordinateSum_div_sqrt_conformal_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {lam : ℝ → ℝ} {t : ℝ}
    (ht : Real.log 2 ≤ t) (hlam : c₀ * Real.exp (2 * t) ≤ lam t)
    (θ : AddCircle (2 * Real.pi)) :
    (‖positiveTailDampedFourierDerivPointwise f t θ‖ +
        ‖positiveTailDampedFourierAngularDerivPointwise f t θ‖) / Real.sqrt (lam t) ≤
      (12 * ‖f‖) / Real.sqrt c₀ * Real.exp t ^ (-3 : ℝ) := by
  exact EndDecay.coordinate_sum_le_of_conformal_lower
    (norm_nonneg (positiveTailDampedFourierDerivPointwise f t θ))
    (norm_nonneg (positiveTailDampedFourierAngularDerivPointwise f t θ)) hc₀ hlam
    (norm_positiveTailDampedFourierDerivPointwise_add_norm_angularDeriv_le_twelve_mul_norm_mul_exp_neg_two
      f ht θ)

/-- The first angular representative is jointly continuous on every closed positive flat tail.
This is a scalar flat-model regularity fact, not a two-variable weak theorem. -/
theorem continuousOn_uncurry_positiveTailDampedFourierAngularDerivPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    ContinuousOn (Function.uncurry (positiveTailDampedFourierAngularDerivPointwise f))
      (Set.Ici s ×ˢ Set.univ) := by
  have h := (continuousOn_uncurry_positiveTailDampedFourierDerivPointwise f hs).const_mul
    (-Complex.I)
  apply h.congr
  intro p hp
  exact positiveTailDampedFourierAngularDerivPointwise_eq_neg_I_mul f p.1 p.2

/-- At every positive cylinder coordinate, the explicit positive Fourier tail is classically
differentiable in the lifted angular coordinate.  This is a statement on the real coordinate
cover; it neither establishes a global circle weak derivative nor transfers the result to a
geometric regular end. -/
theorem hasDerivAt_positiveTailDampedFourierPointwise_angularCoordinate
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦
      positiveTailDampedFourierPointwise f t (y : AddCircle (2 * Real.pi)))
      (positiveTailDampedFourierAngularDerivPointwise f t (x : AddCircle (2 * Real.pi))) x := by
  unfold positiveTailDampedFourierPointwise positiveTailDampedFourierAngularDerivPointwise
  let g : ℕ → ℝ → ℂ := fun k y ↦
    ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) (y : AddCircle (2 * Real.pi))
  let g' : ℕ → ℝ → ℂ := fun k y ↦
    Complex.I * ((k + 2 : ℕ) : ℂ) *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) (y : AddCircle (2 * Real.pi))
  change HasDerivAt (fun y ↦ ∑' k : ℕ, g k y) (∑' k : ℕ, g' k x) x
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * (((k + 2 : ℕ) : ℝ) *
    Real.exp (-t * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) * Real.exp (-t * (n : ℝ)) := by
    simpa [pow_one] using Real.summable_pow_mul_exp_neg_nat_mul 1 ht
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * Real.exp (-t * ((k + 2 : ℕ) : ℝ)) := by
    simpa using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
    (t := Set.univ) (y₀ := x) (y := x) hu
    isOpen_univ isPreconnected_univ (fun k y hy ↦ ?_) (fun k y hy ↦ ?_)
    (by simp) ?_ (by simp)
  · have hchar := hasDerivAt_fourier_two_pi (↑(k + 2) : ℤ) y
    let a : ℂ := ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ))
    have ha := hchar.const_mul a
    convert ha using 1
    dsimp [g', a]
    push_cast
    ring
  · change ‖g' k y‖ ≤ u k
    have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
    dsimp only [g', u]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _), fourier_apply, Circle.norm_coe]
    calc
      ((k + 2 : ℕ) : ℝ) *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * t) * ‖fourierCoeff f (↑(k + 2) : ℤ)‖) * 1 ≤
        ((k + 2 : ℕ) : ℝ) *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * t) * ‖f‖) * 1 := by gcongr
      _ = u k := by dsimp [u]; ring
  · have hsum : Summable (fun k : ℕ ↦ positiveTailDampedFourierContinuousTerm f k t) := by
      apply Summable.of_norm
      simpa only [positiveTailDampedFourierContinuousTerm, norm_smul, fourier_norm, mul_one] using
        summable_damped_positiveTail_fourierCoeff f ht
    have heval := hsum.map (ContinuousMap.evalCLM ℂ (x : AddCircle (2 * Real.pi)))
      (ContinuousMap.evalCLM ℂ (x : AddCircle (2 * Real.pi))).continuous
    refine heval.congr ?_
    intro k
    simp [Function.comp_apply, g, positiveTailDampedFourierContinuousTerm, smul_eq_mul]

/-- The first lifted-angular representative has the existing angular-second Fourier multiplier
as its classical coordinate derivative at every positive time.  Thus the `-n²` multiplier now
has a derivative interpretation on the real coordinate cover, but this still does not descend a
global circle weak derivative, prove a two-variable weak Laplace equation, or transfer to a
geometric regular end. -/
theorem hasDerivAt_positiveTailDampedFourierAngularDerivPointwise_angularCoordinate
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦
      positiveTailDampedFourierAngularDerivPointwise f t (y : AddCircle (2 * Real.pi)))
      (positiveTailDampedFourierAngularSecondPointwise f t (x : AddCircle (2 * Real.pi))) x := by
  unfold positiveTailDampedFourierAngularDerivPointwise
    positiveTailDampedFourierAngularSecondPointwise positiveTailDampedFourierSecondDerivPointwise
  rw [← tsum_neg]
  let g : ℕ → ℝ → ℂ := fun k y ↦
    Complex.I * ((k + 2 : ℕ) : ℂ) *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) (y : AddCircle (2 * Real.pi))
  let g' : ℕ → ℝ → ℂ := fun k y ↦
    -((((k + 2 : ℕ) : ℂ) ^ 2) *
      (((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) (y : AddCircle (2 * Real.pi))))
  change HasDerivAt (fun y ↦ ∑' k : ℕ, g k y) (∑' k : ℕ, g' k x) x
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
    Real.exp (-t * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-t * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 ht
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-t * ((k + 2 : ℕ) : ℝ)) := by
    simpa using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
    (t := Set.univ) (y₀ := x) (y := x) hu
    isOpen_univ isPreconnected_univ (fun k y hy ↦ ?_) (fun k y hy ↦ ?_)
    (by simp) ?_ (by simp)
  · have hchar := hasDerivAt_fourier_two_pi (↑(k + 2) : ℤ) y
    let a : ℂ := Complex.I * ((k + 2 : ℕ) : ℂ) *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) * fourierCoeff f (↑(k + 2) : ℤ))
    have ha := hchar.const_mul a
    convert ha using 1
    dsimp [g', a]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · change ‖g' k y‖ ≤ u k
    have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
    dsimp only [g', u]
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), fourier_apply,
      Circle.norm_coe]
    calc
      ((k + 2 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * t) * ‖fourierCoeff f (↑(k + 2) : ℤ)‖ * 1) ≤
        ((k + 2 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * t) * ‖f‖ * 1) := by gcongr
      _ = u k := by dsimp [u]; ring
  · have hsum : Summable (fun k : ℕ ↦ positiveTailDampedFourierDerivContinuousTerm f k t) :=
      summable_positiveTailDampedFourierDerivContinuousTerms f ht
    have heval := hsum.map (ContinuousMap.evalCLM ℂ (x : AddCircle (2 * Real.pi)))
      (ContinuousMap.evalCLM ℂ (x : AddCircle (2 * Real.pi))).continuous
    refine (heval.mul_left (-Complex.I)).congr ?_
    intro k
    simp [Function.comp_apply, g, positiveTailDampedFourierDerivContinuousTerm, smul_eq_mul]
    ring

/-- The first longitudinal representative is exactly `I` times the first angular
representative.  This is the inverse form of the existing flat Fourier multiplier relation. -/
theorem positiveTailDampedFourierDerivPointwise_eq_I_mul_angularDeriv
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    positiveTailDampedFourierDerivPointwise f t θ =
      Complex.I * positiveTailDampedFourierAngularDerivPointwise f t θ := by
  rw [positiveTailDampedFourierAngularDerivPointwise_eq_neg_I_mul]
  rw [← mul_assoc, mul_neg, Complex.I_mul_I]
  ring

/-- At every positive flat-cylinder time, the longitudinal-first representative is classically
differentiable in the lifted angular coordinate, with the same mixed representative obtained in
the opposite order.  Thus the two displayed flat coordinate orders agree for this Fourier model;
this is not an intrinsic weak mixed derivative or a geometric Hessian statement. -/
theorem hasDerivAt_positiveTailDampedFourierDerivPointwise_angularCoordinate
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ positiveTailDampedFourierDerivPointwise f t
      (y : AddCircle (2 * Real.pi)))
      (positiveTailDampedFourierMixedDerivPointwise f t (x : AddCircle (2 * Real.pi))) x := by
  have hfun : (fun y : ℝ ↦ positiveTailDampedFourierDerivPointwise f t
      (y : AddCircle (2 * Real.pi))) =
      fun y : ℝ ↦ Complex.I * positiveTailDampedFourierAngularDerivPointwise f t
        (y : AddCircle (2 * Real.pi)) := by
    funext y
    exact positiveTailDampedFourierDerivPointwise_eq_I_mul_angularDeriv f t _
  rw [hfun]
  simpa [positiveTailDampedFourierMixedDerivPointwise,
    positiveTailDampedFourierAngularSecondPointwise] using
    (hasDerivAt_positiveTailDampedFourierAngularDerivPointwise_angularCoordinate f ht x).const_mul
      Complex.I

/-- The chosen scalar first-longitudinal Fourier representative is classically differentiable in
the cylinder direction at every positive time, with derivative the chosen scalar second-
longitudinal representative. This is a flat pointwise identity; it does not yet give a weak
two-variable derivative. -/
theorem hasDerivAt_positiveTailDampedFourierDerivPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (𝕜 := ℝ) (fun s ↦ positiveTailDampedFourierDerivPointwise f s θ)
      (positiveTailDampedFourierSecondDerivPointwise f t θ) t := by
  unfold positiveTailDampedFourierDerivPointwise positiveTailDampedFourierSecondDerivPointwise
  let g : ℕ → ℝ → ℂ := fun k s ↦
    -((k + 2 : ℕ) : ℂ) *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * s) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) θ
  let g' : ℕ → ℝ → ℂ := fun k s ↦ (((k + 2 : ℕ) : ℂ) ^ 2) *
    (((Real.exp (-((k + 2 : ℕ) : ℝ) * s) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) θ)
  change HasDerivAt (𝕜 := ℝ) (fun s ↦ ∑' k : ℕ, g k s) (∑' k : ℕ, g' k t) t
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
    Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-(t / 2) * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 (by linarith)
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)) := by
    simpa using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  have ht_mem : t ∈ Set.Ioi (t / 2) := by
    change t / 2 < t
    linarith
  refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
    (t := Set.Ioi (t / 2)) (y₀ := t) (y := t) hu
    isOpen_Ioi isPreconnected_Ioi (fun k s hs ↦ ?_) (fun k s hs ↦ ?_) ht_mem ?_ ht_mem
  · have hscalar :=
      (((Indicial.hasDerivAt_exp_mul (-((k + 2 : ℕ) : ℝ)) s).ofReal_comp).mul_const
        (fourierCoeff f (↑(k + 2) : ℤ))).const_mul (-((k + 2 : ℕ) : ℂ))
    let b : ℂ := fourier (↑(k + 2) : ℤ) θ
    let a : ℝ → ℂ := fun r ↦ -((k + 2 : ℕ) : ℂ) *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * r) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ))
    let da : ℂ := ((k + 2 : ℕ) : ℂ) ^ 2 *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * s) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ))
    have ha : HasDerivAt (𝕜 := ℝ) a da s := by
      have hda : da = -((k + 2 : ℕ) : ℂ) *
          ((↑(-((k + 2 : ℕ) : ℝ) * Real.exp (-((k + 2 : ℕ) : ℝ) * s)) : ℂ) *
            fourierCoeff f (↑(k + 2) : ℤ)) := by
        dsimp only [da]
        push_cast
        ring
      dsimp only [a]
      rw [hda]
      exact hscalar
    convert ha.mul_const b using 1
    dsimp only [g', da, b]
    ring
  · have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    change ‖g' k s‖ ≤ u k
    dsimp only [g']
    change t / 2 < s at hs
    have hmul := mul_le_mul_of_nonneg_left hs.le hk
    have harg : -((k + 2 : ℕ) : ℝ) * s ≤
        -((k + 2 : ℕ) : ℝ) * (t / 2) := by
      nlinarith [hmul]
    have hexp : Real.exp (-((k + 2 : ℕ) : ℝ) * s) ≤
        Real.exp (-((k + 2 : ℕ) : ℝ) * (t / 2)) := Real.exp_le_exp.mpr harg
    have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), fourier_apply, Circle.norm_coe]
    calc
      ((k + 2 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * s) *
            ‖fourierCoeff f (↑(k + 2) : ℤ)‖ * 1) ≤
        ((k + 2 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * s) * ‖f‖ * 1) := by gcongr
      _ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * (t / 2)) * ‖f‖ * 1) := by gcongr
      _ = u k := by dsimp [u]; ring
  · have hsum := (summable_positiveTailDampedFourierDerivContinuousTerms f ht).map
      (ContinuousMap.evalCLM ℂ θ) (ContinuousMap.evalCLM ℂ θ).continuous
    refine hsum.congr ?_
    intro k
    simp [Function.comp_apply, g, positiveTailDampedFourierDerivContinuousTerm, smul_eq_mul]

/-- At every positive flat-cylinder time, the chosen first angular representative is
classically differentiable in the longitudinal coordinate, with the explicit mixed-coordinate
representative.  This proves one ordered mixed coordinate derivative for the Fourier model; it
does not give a geometric Hessian or an intrinsic two-variable weak predicate. -/
theorem hasDerivAt_positiveTailDampedFourierAngularDerivPointwise_longitudinal
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (𝕜 := ℝ) (fun s ↦ positiveTailDampedFourierAngularDerivPointwise f s θ)
      (positiveTailDampedFourierMixedDerivPointwise f t θ) t := by
  have hfun : (fun s ↦ positiveTailDampedFourierAngularDerivPointwise f s θ) =
      fun s ↦ -Complex.I * positiveTailDampedFourierDerivPointwise f s θ := by
    funext s
    exact positiveTailDampedFourierAngularDerivPointwise_eq_neg_I_mul f s θ
  rw [hfun, positiveTailDampedFourierMixedDerivPointwise]
  exact (hasDerivAt_positiveTailDampedFourierDerivPointwise f ht θ).const_mul (-Complex.I)

/-- The chosen scalar positive Fourier representative is classically differentiable in the
cylinder direction at every positive time, with derivative the chosen scalar first-longitudinal
representative. This remains a flat pointwise identity, not a weak cylinder statement. -/
theorem hasDerivAt_positiveTailDampedFourierPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (𝕜 := ℝ) (fun s ↦ positiveTailDampedFourierPointwise f s θ)
      (positiveTailDampedFourierDerivPointwise f t θ) t := by
  unfold positiveTailDampedFourierPointwise positiveTailDampedFourierDerivPointwise
  let g : ℕ → ℝ → ℂ := fun k s ↦
    ((Real.exp (-((k + 2 : ℕ) : ℝ) * s) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) θ
  let g' : ℕ → ℝ → ℂ := fun k s ↦
    -((k + 2 : ℕ) : ℂ) *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * s) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) θ
  change HasDerivAt (𝕜 := ℝ) (fun s ↦ ∑' k : ℕ, g k s) (∑' k : ℕ, g' k t) t
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * (((k + 2 : ℕ) : ℝ) *
    Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) * Real.exp (-(t / 2) * (n : ℝ)) := by
    simpa [pow_one] using Real.summable_pow_mul_exp_neg_nat_mul 1 (by linarith)
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)) := by
    simpa using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  have ht_mem : t ∈ Set.Ioi (t / 2) := by
    change t / 2 < t
    linarith
  refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
    (t := Set.Ioi (t / 2)) (y₀ := t) (y := t) hu
    isOpen_Ioi isPreconnected_Ioi (fun k s hs ↦ ?_) (fun k s hs ↦ ?_) ht_mem ?_ ht_mem
  · have hscalar := ((Indicial.hasDerivAt_exp_mul (-((k + 2 : ℕ) : ℝ)) s).ofReal_comp).mul_const
      (fourierCoeff f (↑(k + 2) : ℤ))
    let b : ℂ := fourier (↑(k + 2) : ℤ) θ
    let a : ℝ → ℂ := fun r ↦ ((Real.exp (-((k + 2 : ℕ) : ℝ) * r) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ))
    let da : ℂ := -((k + 2 : ℕ) : ℂ) *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * s) : ℂ) * fourierCoeff f (↑(k + 2) : ℤ))
    have ha : HasDerivAt (𝕜 := ℝ) a da s := by
      have hda : da = ((↑(-((k + 2 : ℕ) : ℝ) *
          Real.exp (-((k + 2 : ℕ) : ℝ) * s)) : ℂ) *
          fourierCoeff f (↑(k + 2) : ℤ)) := by
        dsimp only [da]
        push_cast
        ring
      dsimp only [a]
      rw [hda]
      exact hscalar
    exact ha.mul_const b
  · have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    change ‖g' k s‖ ≤ u k
    dsimp only [g']
    change t / 2 < s at hs
    have hmul := mul_le_mul_of_nonneg_left hs.le hk
    have harg : -((k + 2 : ℕ) : ℝ) * s ≤ -((k + 2 : ℕ) : ℝ) * (t / 2) := by
      nlinarith [hmul]
    have hexp := Real.exp_le_exp.mpr harg
    have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), fourier_apply, Circle.norm_coe]
    calc
      ((k + 2 : ℕ) : ℝ) *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * s) *
            ‖fourierCoeff f (↑(k + 2) : ℤ)‖) * 1 ≤
        ((k + 2 : ℕ) : ℝ) *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * s) * ‖f‖) * 1 := by gcongr
      _ ≤ ((k + 2 : ℕ) : ℝ) *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * (t / 2)) * ‖f‖) * 1 := by gcongr
      _ = u k := by dsimp [u]; ring
  · have hsum : Summable (fun k : ℕ ↦ positiveTailDampedFourierContinuousTerm f k t) := by
      apply Summable.of_norm
      simpa only [positiveTailDampedFourierContinuousTerm, norm_smul, fourier_norm, mul_one] using
        summable_damped_positiveTail_fourierCoeff f ht
    have heval := hsum.map (ContinuousMap.evalCLM ℂ θ) (ContinuousMap.evalCLM ℂ θ).continuous
    refine heval.congr ?_
    intro k
    simp [Function.comp_apply, g, positiveTailDampedFourierContinuousTerm, smul_eq_mul]

/-- The explicit positive Fourier tail is classically twice differentiable in both coordinates
on the lifted positive flat cylinder, and its two coordinate second derivatives cancel.  This is
an actual pointwise flat-cylinder harmonicity statement for the constructed Fourier series; it
does not identify that series with a harmonic function on a geometric regular end or supply the
paper's weighted Sobolev/extraction theorem. -/
theorem positiveTailDampedFourierPointwise_flatCoordinateHarmonic
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ positiveTailDampedFourierPointwise f s (x : AddCircle (2 * Real.pi)))
      (positiveTailDampedFourierDerivPointwise f t (x : AddCircle (2 * Real.pi))) t ∧
    HasDerivAt (fun s ↦ positiveTailDampedFourierDerivPointwise f s (x : AddCircle (2 * Real.pi)))
      (positiveTailDampedFourierSecondDerivPointwise f t (x : AddCircle (2 * Real.pi))) t ∧
    HasDerivAt (fun y : ℝ ↦ positiveTailDampedFourierPointwise f t (y : AddCircle (2 * Real.pi)))
      (positiveTailDampedFourierAngularDerivPointwise f t (x : AddCircle (2 * Real.pi))) x ∧
    HasDerivAt (fun y : ℝ ↦ positiveTailDampedFourierAngularDerivPointwise f t
      (y : AddCircle (2 * Real.pi)))
      (positiveTailDampedFourierAngularSecondPointwise f t (x : AddCircle (2 * Real.pi))) x ∧
    positiveTailDampedFourierSecondDerivPointwise f t (x : AddCircle (2 * Real.pi)) +
      positiveTailDampedFourierAngularSecondPointwise f t (x : AddCircle (2 * Real.pi)) = 0 := by
  exact ⟨hasDerivAt_positiveTailDampedFourierPointwise f ht _,
    hasDerivAt_positiveTailDampedFourierDerivPointwise f ht _,
    hasDerivAt_positiveTailDampedFourierPointwise_angularCoordinate f ht x,
    hasDerivAt_positiveTailDampedFourierAngularDerivPointwise_angularCoordinate f ht x,
    by simp [positiveTailDampedFourierAngularSecondPointwise]⟩

/-- At a positive time, the explicit angular Fourier representative is a weak angular derivative
of the value representative against a circle test whose coordinate lift has the stated derivative.
The proof descends through the actual Haar measure on `AddCircle (2π)` and a single fundamental
interval.  It is an exact flat-circle statement for this Fourier construction, not a two-variable
Sobolev theorem or a transfer to a geometric regular end. -/
theorem integral_positiveTailDampedFourierAngularDerivPointwise_mul_eq_neg_integral
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) {phi dphi : AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ phi (y : AddCircle (2 * Real.pi)))
      (dphi (x : AddCircle (2 * Real.pi))) x)
    (hdphi : Continuous dphi) :
    ∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularDerivPointwise f t θ * phi θ =
      -∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierPointwise f t θ * dphi θ := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hperiod : (T : AddCircle (2 * Real.pi)) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mpr
    refine ⟨1, ?_⟩
    simp [T]
  let u : ℝ → ℂ := fun x ↦
    positiveTailDampedFourierPointwise f t (x : AddCircle (2 * Real.pi))
  let du : ℝ → ℂ := fun x ↦
    positiveTailDampedFourierAngularDerivPointwise f t (x : AddCircle (2 * Real.pi))
  let v : ℝ → ℂ := fun x ↦ phi (x : AddCircle (2 * Real.pi))
  let dv : ℝ → ℂ := fun x ↦ dphi (x : AddCircle (2 * Real.pi))
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt u (du x) x := by
    intro x _
    exact hasDerivAt_positiveTailDampedFourierPointwise_angularCoordinate f ht x
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt v (dv x) x := by
    intro x _
    exact hphi x
  have hducont : Continuous du := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_positiveTailDampedFourierAngularDerivPointwise_angularCoordinate f ht x).continuousAt
  have hucont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_positiveTailDampedFourierPointwise_angularCoordinate f ht x).continuousAt
  have hvcont : Continuous v := continuous_iff_continuousAt.mpr fun x ↦ (hphi x).continuousAt
  have hdvcont : Continuous dv := hdphi.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have huint : IntervalIntegrable du volume 0 T := hducont.intervalIntegrable 0 T
  have hdvint : IntervalIntegrable dv volume 0 T := hdvcont.intervalIntegrable 0 T
  have hfirstint : IntervalIntegrable (fun x ↦ du x * v x) volume 0 T :=
    (hducont.mul hvcont).intervalIntegrable 0 T
  have hsecondint : IntervalIntegrable (fun x ↦ u x * dv x) volume 0 T :=
    (hucont.mul hdvcont).intervalIntegrable 0 T
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hu hv huint hdvint
  have hcircle :
      (∫ x in (0 : ℝ)..T, du x * v x) = -∫ x in (0 : ℝ)..T, u x * dv x := by
    have huend : u T = u 0 := by
      change positiveTailDampedFourierPointwise f t (T : AddCircle (2 * Real.pi)) =
        positiveTailDampedFourierPointwise f t ((0 : ℝ) : AddCircle (2 * Real.pi))
      rw [hperiod]
      rfl
    have hvend : v T = v 0 := by
      change phi (T : AddCircle (2 * Real.pi)) = phi ((0 : ℝ) : AddCircle (2 * Real.pi))
      rw [hperiod]
      rfl
    rw [huend, hvend] at hibp
    rw [sub_self] at hibp
    have hsum : (∫ x in (0 : ℝ)..T, du x * v x) +
        ∫ x in (0 : ℝ)..T, u x * dv x = 0 := by
      rw [← intervalIntegral.integral_add hfirstint hsecondint]
      exact hibp
    calc
      ∫ x in (0 : ℝ)..T, du x * v x =
          ((∫ x in (0 : ℝ)..T, du x * v x) + ∫ x in (0 : ℝ)..T, u x * dv x) -
            ∫ x in (0 : ℝ)..T, u x * dv x := by ring
      _ = -∫ x in (0 : ℝ)..T, u x * dv x := by rw [hsum]; ring
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun θ ↦ positiveTailDampedFourierAngularDerivPointwise f t θ * phi θ),
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun θ ↦ positiveTailDampedFourierPointwise f t θ * dphi θ)]
  simpa [u, du, v, dv, T] using hcircle

/-- At a positive time, the explicit angular-second Fourier representative is the weak angular
derivative of the angular-first representative against the same coordinate-lift test class.  This
is the second member of the flat Haar-circle angular chain; it still supplies neither an intrinsic
Sobolev test space nor a two-variable or geometric-end Laplace theorem. -/
theorem integral_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) {phi dphi : AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ phi (y : AddCircle (2 * Real.pi)))
      (dphi (x : AddCircle (2 * Real.pi))) x)
    (hdphi : Continuous dphi) :
    ∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularSecondPointwise f t θ * phi θ =
      -∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularDerivPointwise f t θ * dphi θ := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hperiod : (T : AddCircle (2 * Real.pi)) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mpr
    refine ⟨1, ?_⟩
    simp [T]
  let u : ℝ → ℂ := fun x ↦
    positiveTailDampedFourierAngularDerivPointwise f t (x : AddCircle (2 * Real.pi))
  let du : ℝ → ℂ := fun x ↦
    positiveTailDampedFourierAngularSecondContinuous f t (x : AddCircle (2 * Real.pi))
  let v : ℝ → ℂ := fun x ↦ phi (x : AddCircle (2 * Real.pi))
  let dv : ℝ → ℂ := fun x ↦ dphi (x : AddCircle (2 * Real.pi))
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt u (du x) x := by
    intro x _
    simpa only [u, du, positiveTailDampedFourierAngularSecondContinuous_apply f ht] using
      hasDerivAt_positiveTailDampedFourierAngularDerivPointwise_angularCoordinate f ht x
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt v (dv x) x := by
    intro x _
    exact hphi x
  have hducont : Continuous du :=
    (positiveTailDampedFourierAngularSecondContinuous f t).continuous.comp
      (AddCircle.continuous_mk' (2 * Real.pi))
  have hucont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_positiveTailDampedFourierAngularDerivPointwise_angularCoordinate f ht x).continuousAt
  have hvcont : Continuous v := continuous_iff_continuousAt.mpr fun x ↦ (hphi x).continuousAt
  have hdvcont : Continuous dv := hdphi.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have huint : IntervalIntegrable du volume 0 T := hducont.intervalIntegrable 0 T
  have hdvint : IntervalIntegrable dv volume 0 T := hdvcont.intervalIntegrable 0 T
  have hfirstint : IntervalIntegrable (fun x ↦ du x * v x) volume 0 T :=
    (hducont.mul hvcont).intervalIntegrable 0 T
  have hsecondint : IntervalIntegrable (fun x ↦ u x * dv x) volume 0 T :=
    (hucont.mul hdvcont).intervalIntegrable 0 T
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hu hv huint hdvint
  have hcircle :
      (∫ x in (0 : ℝ)..T, du x * v x) = -∫ x in (0 : ℝ)..T, u x * dv x := by
    have huend : u T = u 0 := by
      change positiveTailDampedFourierAngularDerivPointwise f t (T : AddCircle (2 * Real.pi)) =
        positiveTailDampedFourierAngularDerivPointwise f t ((0 : ℝ) : AddCircle (2 * Real.pi))
      rw [hperiod]
      rfl
    have hvend : v T = v 0 := by
      change phi (T : AddCircle (2 * Real.pi)) = phi ((0 : ℝ) : AddCircle (2 * Real.pi))
      rw [hperiod]
      rfl
    rw [huend, hvend] at hibp
    rw [sub_self] at hibp
    have hsum : (∫ x in (0 : ℝ)..T, du x * v x) +
        ∫ x in (0 : ℝ)..T, u x * dv x = 0 := by
      rw [← intervalIntegral.integral_add hfirstint hsecondint]
      exact hibp
    calc
      ∫ x in (0 : ℝ)..T, du x * v x =
          ((∫ x in (0 : ℝ)..T, du x * v x) + ∫ x in (0 : ℝ)..T, u x * dv x) -
            ∫ x in (0 : ℝ)..T, u x * dv x := by ring
      _ = -∫ x in (0 : ℝ)..T, u x * dv x := by rw [hsum]; ring
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun θ ↦ positiveTailDampedFourierAngularSecondPointwise f t θ * phi θ),
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun θ ↦ positiveTailDampedFourierAngularDerivPointwise f t θ * dphi θ)]
  simpa only [u, v, dv, T, du, zero_add,
    positiveTailDampedFourierAngularSecondContinuous_apply f ht]
    using hcircle

/-- The angular-second weak identity in the normalized Haar convention used by the Fourier L2
model. It is obtained from the volume identity by Mathlib's exact period-normalization formula. -/
theorem integral_haar_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) {phi dphi : AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ phi (y : AddCircle (2 * Real.pi)))
      (dphi (x : AddCircle (2 * Real.pi))) x)
    (hdphi : Continuous dphi) :
    ∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularSecondPointwise f t θ * phi θ ∂AddCircle.haarAddCircle =
      -∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularDerivPointwise f t θ * dphi θ ∂AddCircle.haarAddCircle := by
  rw [AddCircle.integral_haarAddCircle, AddCircle.integral_haarAddCircle]
  rw [integral_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral f ht hphi hdphi]
  simp

/-- At a positive flat-cylinder time, the mixed representative is the weak angular derivative
of the longitudinal-first representative against the same lifted-coordinate circle tests.  This
is a fixed-time normalized-Haar identity only; it does not create an intrinsic weak mixed
derivative space or a geometric Hessian. -/
theorem integral_haar_positiveTailDampedFourierMixedDerivPointwise_mul_eq_neg_integral
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) {phi dphi : AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ phi (y : AddCircle (2 * Real.pi)))
      (dphi (x : AddCircle (2 * Real.pi))) x)
    (hdphi : Continuous dphi) :
    ∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierMixedDerivPointwise f t θ * phi θ ∂AddCircle.haarAddCircle =
      -∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f t θ * dphi θ ∂AddCircle.haarAddCircle := by
  have h := integral_haar_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral
    f ht hphi hdphi
  calc
    ∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierMixedDerivPointwise f t θ * phi θ ∂AddCircle.haarAddCircle =
        Complex.I * ∫ θ : AddCircle (2 * Real.pi),
          positiveTailDampedFourierAngularSecondPointwise f t θ * phi θ ∂AddCircle.haarAddCircle := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with θ
      simp [positiveTailDampedFourierMixedDerivPointwise,
        positiveTailDampedFourierAngularSecondPointwise]
      ring
    _ = Complex.I *
        (-(∫ θ : AddCircle (2 * Real.pi),
          positiveTailDampedFourierAngularDerivPointwise f t θ * dphi θ ∂AddCircle.haarAddCircle)) := by
      rw [h]
    _ = -(Complex.I * ∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularDerivPointwise f t θ * dphi θ ∂AddCircle.haarAddCircle) := by
      ring
    _ = -∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f t θ * dphi θ ∂AddCircle.haarAddCircle := by
      congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with θ
      rw [positiveTailDampedFourierDerivPointwise_eq_I_mul_angularDeriv]
      ring

/-- Fubini lifts the normalized-Haar angular weak identity over a compact positive cylinder.
The conclusion is deliberately iterated, so it does not conceal a second product-integrability
claim. -/
theorem integral_prod_haar_positiveTailDampedFourierAngularSecondPointwise_mul
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ t x : ℝ, HasDerivAt (fun y : ℝ ↦ phi (t, (y : AddCircle (2 * Real.pi))))
      (dphi (t, (x : AddCircle (2 * Real.pi)))) x)
    (hdphi : ∀ t, Continuous fun θ ↦ dphi (t, θ))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ)) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularSecondPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) =
      ∫ t : ℝ, -(∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularDerivPointwise f t θ * dphi (t, θ) ∂AddCircle.haarAddCircle) ∂
          (volume.restrict (Set.Ioc a b)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  have hK : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) := isCompact_Icc.prod isCompact_univ
  have hrep : IntegrableOn (fun p : ℝ × AddCircle (2 * Real.pi) ↦ positiveTailDampedFourierAngularSecondPointwise f p.1 p.2) (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    ((continuousOn_uncurry_positiveTailDampedFourierAngularSecondPointwise f ha).mono (Set.prod_mono Set.Icc_subset_Ici_self fun _ _ ↦ Set.mem_univ _)).integrableOn_compact hK
  have hprod : IntegrableOn (fun p : ℝ × AddCircle (2 * Real.pi) ↦ positiveTailDampedFourierAngularSecondPointwise f p.1 p.2 * phi p) (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) := by
    simpa only [mul_comm] using IntegrableOn.continuousOn_mul hphicont hrep hK
  have hint : Integrable (fun p : ℝ × AddCircle (2 * Real.pi) ↦ positiveTailDampedFourierAngularSecondPointwise f p.1 p.2 * phi p) ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hprod.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self fun _ _ ↦ Set.mem_univ _)
  rw [integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact integral_haar_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral f
    (phi := fun θ ↦ phi (t, θ)) (dphi := fun θ ↦ dphi (t, θ)) (lt_of_lt_of_le ha ht.1.le) (hphi t) (hdphi t)

/-- On a compact positive flat cylinder, the explicit angular-second Fourier representative is
the weak angular derivative of the angular-first representative against a coordinate-lift test
whose angular derivative is jointly continuous. This is an actual normalized-Haar product-measure
identity; it is not an intrinsic circle Sobolev test space, a two-variable `W^(2,2)` theorem, or
a transfer to a geometric regular end. -/
theorem integral_prod_haar_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral_prod
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ t x : ℝ, HasDerivAt (fun y : ℝ ↦ phi (t, (y : AddCircle (2 * Real.pi))))
      (dphi (t, (x : AddCircle (2 * Real.pi)))) x)
    (hdphi : ∀ t, Continuous fun θ ↦ dphi (t, θ))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ))
    (hdphicont : ContinuousOn dphi (Set.Icc a b ×ˢ Set.univ)) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularSecondPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) =
      -∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularDerivPointwise f p.1 p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) := by
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  have hK : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_univ
  have hrepcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierAngularDerivPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    exact (continuousOn_uncurry_positiveTailDampedFourierAngularDerivPointwise f ha).mono
      (Set.prod_mono Set.Icc_subset_Ici_self (fun _ hθ ↦ hθ))
  have hrep : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierAngularDerivPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    hrepcont.integrableOn_compact hK
  have hprod : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierAngularDerivPointwise f p.1 p.2 * dphi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hdphicont hrep hK
  have hint : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierAngularDerivPointwise f p.1 p.2 * dphi p)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hprod.mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ))
  calc
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularSecondPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) =
      ∫ t : ℝ, -(∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularDerivPointwise f t θ * dphi (t, θ) ∂μ) ∂
          (volume.restrict (Set.Ioc a b)) :=
      integral_prod_haar_positiveTailDampedFourierAngularSecondPointwise_mul
        f ha _hab hphi hdphi hphicont
    _ = -∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularDerivPointwise f p.1 p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) := by
      rw [integral_neg, integral_prod _ hint]

/-- On a compact positive flat cylinder, the mixed representative is the weak angular
derivative of the longitudinal-first representative against the stated coordinate-lift tests.
This is a genuine product-measure identity, but still does not construct an intrinsic test space,
a completed two-variable `W^(2,2)` carrier, or a geometric-end transfer. -/
theorem integral_prod_haar_positiveTailDampedFourierMixedDerivPointwise_mul_eq_neg_integral_prod
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ t x : ℝ, HasDerivAt (fun y : ℝ ↦ phi (t, (y : AddCircle (2 * Real.pi))))
      (dphi (t, (x : AddCircle (2 * Real.pi)))) x)
    (hdphi : ∀ t, Continuous fun θ ↦ dphi (t, θ))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ))
    (hdphicont : ContinuousOn dphi (Set.Icc a b ×ˢ Set.univ)) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierMixedDerivPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) =
      -∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) := by
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  have hK : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_univ
  have hmixedcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierMixedDerivPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    simpa only [positiveTailDampedFourierMixedDerivPointwise, Function.uncurry] using
      ((continuousOn_uncurry_positiveTailDampedFourierSecondDerivPointwise f ha).const_mul
        (-Complex.I)).mono (Set.prod_mono Set.Icc_subset_Ici_self (fun _ hθ ↦ hθ))
  have hmixed : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierMixedDerivPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) := hmixedcont.integrableOn_compact hK
  have hleftOn : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierMixedDerivPointwise f p.1 p.2 * phi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hphicont hmixed hK
  have hleft : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierMixedDerivPointwise f p.1 p.2 * phi p)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hleftOn.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ))
  have hlongcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) :=
    (continuousOn_uncurry_positiveTailDampedFourierDerivPointwise f ha).mono
      (Set.prod_mono Set.Icc_subset_Ici_self (fun _ hθ ↦ hθ))
  have hlong : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) := hlongcont.integrableOn_compact hK
  have hrightOn : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * dphi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hdphicont hlong hK
  have hright : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * dphi p)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hrightOn.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ))
  calc
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierMixedDerivPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) =
      ∫ t : ℝ, -(∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f t θ * dphi (t, θ) ∂μ) ∂
          (volume.restrict (Set.Ioc a b)) := by
      rw [integral_prod _ hleft]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact integral_haar_positiveTailDampedFourierMixedDerivPointwise_mul_eq_neg_integral
        f (phi := fun θ ↦ phi (t, θ)) (dphi := fun θ ↦ dphi (t, θ))
          (lt_of_lt_of_le ha ht.1.le) (hphi t) (hdphi t)
    _ = -∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) := by
      rw [integral_neg, integral_prod _ hright]

/-- After a positive longitudinal shift, Fubini lifts the mixed weak angular identity over any
compact nonnegative flat-cylinder interval.  The conclusion is deliberately iterated: it records
the exact shifted representative used by the weighted tail without asserting a global product
Sobolev completion or a transfer to a geometric end. -/
theorem integral_prod_haar_positiveTailDampedFourierMixedDerivPointwise_shift_mul
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (_hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ t x : ℝ, HasDerivAt (fun y : ℝ ↦ phi (t, (y : AddCircle (2 * Real.pi))))
      (dphi (t, (x : AddCircle (2 * Real.pi)))) x)
    (hdphi : ∀ t, Continuous fun θ ↦ dphi (t, θ))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ)) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierMixedDerivPointwise f (p.1 + s) p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) =
      ∫ t : ℝ, -(∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f (t + s) θ * dphi (t, θ)
          ∂AddCircle.haarAddCircle) ∂(volume.restrict (Set.Ioc a b)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let shift : ℝ × AddCircle (2 * Real.pi) → ℝ × AddCircle (2 * Real.pi) :=
    fun p ↦ (p.1 + s, p.2)
  have hshift : Continuous shift := by
    dsimp [shift]
    fun_prop
  have hmaps : Set.MapsTo shift (Set.Icc a b ×ˢ Set.univ) (Set.Ici s ×ˢ Set.univ) := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    change a ≤ t ∧ t ≤ b at ht
    change s ≤ t + s ∧ θ ∈ Set.univ
    have ht0 : 0 ≤ t := ha.trans ht.1
    exact ⟨by linarith, hθ⟩
  have hK : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_univ
  have hmixedcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierMixedDerivPointwise f (p.1 + s) p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    have hcont := (continuousOn_uncurry_positiveTailDampedFourierSecondDerivPointwise f hs).comp
      hshift.continuousOn hmaps
    simpa only [Function.comp_apply, Function.uncurry,
      positiveTailDampedFourierMixedDerivPointwise] using
      hcont.const_mul (-Complex.I)
  have hmixed : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierMixedDerivPointwise f (p.1 + s) p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) := hmixedcont.integrableOn_compact hK
  have hprod : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierMixedDerivPointwise f (p.1 + s) p.2 * phi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hphicont hmixed hK
  have hint : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierMixedDerivPointwise f (p.1 + s) p.2 * phi p)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hprod.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ))
  rw [integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact integral_haar_positiveTailDampedFourierMixedDerivPointwise_mul_eq_neg_integral
    f (phi := fun θ ↦ phi (t, θ)) (dphi := fun θ ↦ dphi (t, θ))
      (by linarith [ht.1]) (hphi t) (hdphi t)

/-- On a compact nonnegative flat cylinder, the positive-shift mixed representative is the weak
angular derivative of the positive-shift longitudinal representative against the displayed
coordinate tests.  The proof supplies both product integrability sides explicitly; it is still
not an intrinsic weak-Sobolev completion or a geometric-end assertion. -/
theorem integral_prod_haar_positiveTailDampedFourierMixedDerivPointwise_shift_mul_eq_neg_integral_prod
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ t x : ℝ, HasDerivAt (fun y : ℝ ↦ phi (t, (y : AddCircle (2 * Real.pi))))
      (dphi (t, (x : AddCircle (2 * Real.pi)))) x)
    (hdphi : ∀ t, Continuous fun θ ↦ dphi (t, θ))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ))
    (hdphicont : ContinuousOn dphi (Set.Icc a b ×ˢ Set.univ)) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierMixedDerivPointwise f (p.1 + s) p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) =
      -∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) := by
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let shift : ℝ × AddCircle (2 * Real.pi) → ℝ × AddCircle (2 * Real.pi) :=
    fun p ↦ (p.1 + s, p.2)
  have hshift : Continuous shift := by
    dsimp [shift]
    fun_prop
  have hmaps : Set.MapsTo shift (Set.Icc a b ×ˢ Set.univ) (Set.Ici s ×ˢ Set.univ) := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    change a ≤ t ∧ t ≤ b at ht
    change s ≤ t + s ∧ θ ∈ Set.univ
    have ht0 : 0 ≤ t := ha.trans ht.1
    exact ⟨by linarith, hθ⟩
  have hK : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_univ
  have hlongcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    change ContinuousOn (Function.uncurry (positiveTailDampedFourierDerivPointwise f) ∘ shift)
      (Set.Icc a b ×ˢ Set.univ)
    exact (continuousOn_uncurry_positiveTailDampedFourierDerivPointwise f hs).comp
      hshift.continuousOn hmaps
  have hlong : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) := hlongcont.integrableOn_compact hK
  have hprod : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2 * dphi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hdphicont hlong hK
  have hint : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2 * dphi p)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hprod.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ))
  calc
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierMixedDerivPointwise f (p.1 + s) p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) =
      ∫ t : ℝ, -(∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f (t + s) θ * dphi (t, θ) ∂μ) ∂
          (volume.restrict (Set.Ioc a b)) :=
      integral_prod_haar_positiveTailDampedFourierMixedDerivPointwise_shift_mul
        f hs ha hab hphi hdphi hphicont
    _ = -∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) := by
      rw [integral_neg, integral_prod _ hint]

/-- On a compact nonnegative flat cylinder after a strictly positive longitudinal shift, the
explicit angular-second Fourier representative is the weak angular derivative of the shifted
angular-first representative against the displayed coordinate-lift tests. This is the shifted
flat angular component only: it does not construct an intrinsic circle test space, a two-variable
`W^(2,2)` carrier, or a geometric regular-end transfer. -/
theorem integral_prod_haar_positiveTailDampedFourierAngularSecondPointwise_shift_mul_eq_neg_integral_prod
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (_hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ t x : ℝ, HasDerivAt (fun y : ℝ ↦ phi (t, (y : AddCircle (2 * Real.pi))))
      (dphi (t, (x : AddCircle (2 * Real.pi)))) x)
    (hdphi : ∀ t, Continuous fun θ ↦ dphi (t, θ))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ))
    (hdphicont : ContinuousOn dphi (Set.Icc a b ×ˢ Set.univ)) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) =
      -∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) := by
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let shift : ℝ × AddCircle (2 * Real.pi) → ℝ × AddCircle (2 * Real.pi) :=
    fun p ↦ (p.1 + s, p.2)
  have hshift : Continuous shift := by
    dsimp [shift]
    fun_prop
  have hmaps : Set.MapsTo shift (Set.Icc a b ×ˢ Set.univ) (Set.Ici s ×ˢ Set.univ) := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    change a ≤ t ∧ t ≤ b at ht
    change s ≤ t + s ∧ θ ∈ Set.univ
    have ht0 : 0 ≤ t := ha.trans ht.1
    exact ⟨by linarith, hθ⟩
  have hK : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_univ
  have hleftcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    change ContinuousOn (-(Function.uncurry (positiveTailDampedFourierSecondDerivPointwise f)) ∘ shift)
      (Set.Icc a b ×ˢ Set.univ)
    have hcont := (continuousOn_uncurry_positiveTailDampedFourierSecondDerivPointwise f hs).comp
      hshift.continuousOn hmaps
    exact hcont.neg
  have hleftrep : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) := hleftcont.integrableOn_compact hK
  have hleftOn : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2 * phi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hphicont hleftrep hK
  have hleft : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2 * phi p)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hleftOn.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ))
  have hrightcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    change ContinuousOn (Function.uncurry (positiveTailDampedFourierAngularDerivPointwise f) ∘ shift)
      (Set.Icc a b ×ˢ Set.univ)
    exact (continuousOn_uncurry_positiveTailDampedFourierAngularDerivPointwise f hs).comp
      hshift.continuousOn hmaps
  have hrightrep : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) := hrightcont.integrableOn_compact hK
  have hrightOn : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2 * dphi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hdphicont hrightrep hK
  have hright : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2 * dphi p)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hrightOn.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ))
  calc
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) =
      ∫ t : ℝ, -(∫ θ : AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularDerivPointwise f (t + s) θ * dphi (t, θ) ∂μ) ∂
          (volume.restrict (Set.Ioc a b)) := by
      rw [integral_prod _ hleft]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact integral_haar_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral
        f (phi := fun θ ↦ phi (t, θ)) (dphi := fun θ ↦ dphi (t, θ))
          (by linarith [ht.1]) (hphi t) (hdphi t)
    _ = -∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) := by
      rw [integral_neg, integral_prod _ hright]

/-- The longitudinal derivative of the explicit pointwise positive Fourier tail is the termwise
derivative of the paired real full-circle modes. This is an exact identity inside the flat model;
it still does not identify either side with a derivative on a geometric regular end. -/
theorem positiveTailDampedFourierDerivPointwise_eq_tsum_deriv_fullCircleTailMode
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    positiveTailDampedFourierDerivPointwise f t θ =
      ∑' k : ℕ,
        (((deriv (EndDecay.fullCircleTailMode f (2 * k)) t : ℝ) : ℂ) +
          ((deriv (EndDecay.fullCircleTailMode f (2 * k + 1)) t : ℝ) : ℂ) * Complex.I) *
          fourier (↑(k + 2) : ℤ) θ := by
  rw [positiveTailDampedFourierDerivPointwise]
  apply tsum_congr
  intro k
  have hrootEven : EndDecay.fullCircleTailCS.root (2 * k) = (k + 2 : ℝ) := by
    rw [EndDecay.fullCircleTailCS_root, EndDecay.fullCircleCS_root]
    norm_cast
    omega
  have hrootOdd : EndDecay.fullCircleTailCS.root (2 * k + 1) = (k + 2 : ℝ) := by
    rw [EndDecay.fullCircleTailCS_root, EndDecay.fullCircleCS_root]
    norm_cast
    omega
  have heven : (2 * k) / 2 + 2 = k + 2 := by omega
  have hodd : (2 * k + 1) / 2 + 2 = k + 2 := by omega
  rw [EndDecay.deriv_eq_decay_of_dataZero
      (EndDecay.fullCircleTailCS_root_pos (2 * k))
      (EndDecay.solves_fullCircleTailMode f (2 * k))
      (EndDecay.dataZero_fullCircleTailMode f (2 * k)) t,
    EndDecay.deriv_eq_decay_of_dataZero
      (EndDecay.fullCircleTailCS_root_pos (2 * k + 1))
      (EndDecay.solves_fullCircleTailMode f (2 * k + 1))
      (EndDecay.dataZero_fullCircleTailMode f (2 * k + 1)) t,
    EndDecay.fullCircleTailMode, EndDecay.fullCircleTailMode, hrootEven, hrootOdd]
  rw [EndDecay.fullCircleTailCoeff, ite_eq_left (even_two_mul k), heven]
  rw [EndDecay.fullCircleTailCoeff, ite_eq_right (Nat.not_even_two_mul_add_one k), hodd]
  conv_lhs => rw [← Complex.re_add_im (fourierCoeff f (↑(k + 2) : ℤ))]
  push_cast
  simp only [mul_zero, Complex.exp_zero, mul_one]
  ring

/-- On every compact positive cylinder interval, the explicit value and longitudinal Fourier
representatives satisfy the classical integration-by-parts identity against a differentiable
scalar test function. This is the one-dimensional longitudinal ingredient of a future weak
cylinder statement; it does not integrate over the circle, identify a product Sobolev space, or
transfer to a geometric end. -/
theorem intervalIntegral_positiveTailDampedFourierDerivPointwise_mul
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (θ : AddCircle (2 * Real.pi)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {phi dphi : ℝ → ℂ} (hphi : ∀ t, HasDerivAt (𝕜 := ℝ) phi (dphi t) t)
    (hdphi : Continuous dphi) :
    ∫ t in a..b, positiveTailDampedFourierDerivPointwise f t θ * phi t =
      positiveTailDampedFourierPointwise f b θ * phi b -
        positiveTailDampedFourierPointwise f a θ * phi a -
          ∫ t in a..b, positiveTailDampedFourierPointwise f t θ * dphi t := by
  let u : ℝ → ℂ := fun t ↦ positiveTailDampedFourierPointwise f t θ
  let du : ℝ → ℂ := fun t ↦ positiveTailDampedFourierDerivPointwise f t θ
  have hucont : ContinuousOn u (Set.uIcc a b) := by
    intro t ht
    have htIcc : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
    apply ContinuousAt.continuousWithinAt
    exact (hasDerivAt_positiveTailDampedFourierPointwise f (lt_of_lt_of_le ha htIcc.1) θ).continuousAt
  have hducont : ContinuousOn du (Set.uIcc a b) := by
    intro t ht
    have htIcc : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
    apply ContinuousAt.continuousWithinAt
    exact (hasDerivAt_positiveTailDampedFourierDerivPointwise f (lt_of_lt_of_le ha htIcc.1) θ).continuousAt
  have hphicont : ContinuousOn phi (Set.uIcc a b) :=
    fun t _ ↦ (hphi t).continuousAt.continuousWithinAt
  have hduint : IntervalIntegrable du volume a b := hducont.intervalIntegrable
  have hdphiint : IntervalIntegrable dphi volume a b := hdphi.intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hucont hphicont
    (fun t ht ↦ by
      have hta : a < t := by
        rw [min_eq_left hab] at ht
        exact ht.1
      exact hasDerivAt_positiveTailDampedFourierPointwise f (lt_trans ha hta) θ)
    (fun t _ ↦ hphi t) hduint hdphiint
  apply (eq_sub_iff_add_eq).2
  change (∫ t in a..b, du t * phi t) + ∫ t in a..b, u t * dphi t = _
  rw [add_comm]
  exact (eq_sub_iff_add_eq.mp hibp)

/-- The corresponding compact positive-interval integration-by-parts identity for the first
longitudinal representative and its second representative. Together with the first-order
identity this supplies only the longitudinal part of a flat weak-second-derivative calculation;
there is still no circle integration, product weak identity, or geometric-end assertion. -/
theorem intervalIntegral_positiveTailDampedFourierSecondDerivPointwise_mul
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (θ : AddCircle (2 * Real.pi)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {phi dphi : ℝ → ℂ} (hphi : ∀ t, HasDerivAt (𝕜 := ℝ) phi (dphi t) t)
    (hdphi : Continuous dphi) :
    ∫ t in a..b, positiveTailDampedFourierSecondDerivPointwise f t θ * phi t =
      positiveTailDampedFourierDerivPointwise f b θ * phi b -
        positiveTailDampedFourierDerivPointwise f a θ * phi a -
          ∫ t in a..b, positiveTailDampedFourierDerivPointwise f t θ * dphi t := by
  let u : ℝ → ℂ := fun t ↦ positiveTailDampedFourierDerivPointwise f t θ
  let du : ℝ → ℂ := fun t ↦ positiveTailDampedFourierSecondDerivPointwise f t θ
  have hucont : ContinuousOn u (Set.uIcc a b) := by
    intro t ht
    have htIcc : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
    apply ContinuousAt.continuousWithinAt
    exact (hasDerivAt_positiveTailDampedFourierDerivPointwise f (lt_of_lt_of_le ha htIcc.1) θ).continuousAt
  have hducont : ContinuousOn du (Set.uIcc a b) := by
    let embed : ℝ → ℝ × AddCircle (2 * Real.pi) := fun t ↦ (t, θ)
    have hembed : Continuous embed := by
      dsimp only [embed]
      fun_prop
    have hmaps : Set.MapsTo embed (Set.uIcc a b) (Set.Ici a ×ˢ Set.univ) := by
      rintro t ht
      change t ∈ Set.Ici a ∧ θ ∈ Set.univ
      have htIcc : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
      exact ⟨htIcc.1, Set.mem_univ _⟩
    have hcont := (continuousOn_uncurry_positiveTailDampedFourierSecondDerivPointwise f ha).comp
      hembed.continuousOn hmaps
    change ContinuousOn (Function.uncurry (positiveTailDampedFourierSecondDerivPointwise f) ∘ embed)
      (Set.uIcc a b)
    exact hcont
  have hphicont : ContinuousOn phi (Set.uIcc a b) :=
    fun t _ ↦ (hphi t).continuousAt.continuousWithinAt
  have hduint : IntervalIntegrable du volume a b := hducont.intervalIntegrable
  have hdphiint : IntervalIntegrable dphi volume a b := hdphi.intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hucont hphicont
    (fun t ht ↦ by
      have hta : a < t := by
        rw [min_eq_left hab] at ht
        exact ht.1
      exact hasDerivAt_positiveTailDampedFourierDerivPointwise f (lt_trans ha hta) θ)
    (fun t _ ↦ hphi t) hduint hdphiint
  apply (eq_sub_iff_add_eq).2
  change (∫ t in a..b, du t * phi t) + ∫ t in a..b, u t * dphi t = _
  rw [add_comm]
  exact (eq_sub_iff_add_eq.mp hibp)

/-- After a positive longitudinal shift, the first and second longitudinal Fourier
representatives satisfy the same classical integration-by-parts identity on every compact
nonnegative interval.  This is a one-dimensional shifted weak-second ingredient only; it does
not yet lift to a product weak identity, an intrinsic Sobolev space, or a geometric end. -/
theorem intervalIntegral_positiveTailDampedFourierSecondDerivPointwise_shift_mul
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (θ : AddCircle (2 * Real.pi)) {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b)
    {phi dphi : ℝ → ℂ} (hphi : ∀ t, HasDerivAt (𝕜 := ℝ) phi (dphi t) t)
    (hdphi : Continuous dphi) :
    ∫ t in a..b, positiveTailDampedFourierSecondDerivPointwise f (t + s) θ * phi t =
      positiveTailDampedFourierDerivPointwise f (b + s) θ * phi b -
        positiveTailDampedFourierDerivPointwise f (a + s) θ * phi a -
          ∫ t in a..b, positiveTailDampedFourierDerivPointwise f (t + s) θ * dphi t := by
  let u : ℝ → ℂ := fun t ↦ positiveTailDampedFourierDerivPointwise f (t + s) θ
  let du : ℝ → ℂ := fun t ↦ positiveTailDampedFourierSecondDerivPointwise f (t + s) θ
  have hucont : ContinuousOn u (Set.uIcc a b) := by
    intro t ht
    have htIcc : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos (ha.trans htIcc.1) hs
    exact (HasDerivAt.scomp (𝕜 := ℝ) t
      (hasDerivAt_positiveTailDampedFourierDerivPointwise f hpos θ)
      ((hasDerivAt_id' t).add_const s)).continuousAt.continuousWithinAt
  have hducont : ContinuousOn du (Set.uIcc a b) := by
    let embed : ℝ → ℝ × AddCircle (2 * Real.pi) := fun t ↦ (t + s, θ)
    have hembed : Continuous embed := by
      dsimp only [embed]
      fun_prop
    have hmaps : Set.MapsTo embed (Set.uIcc a b) (Set.Ici s ×ˢ Set.univ) := by
      rintro t ht
      change s ≤ t + s ∧ θ ∈ Set.univ
      have htIcc : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
      exact ⟨by linarith [ha.trans htIcc.1], Set.mem_univ _⟩
    have hcont := (continuousOn_uncurry_positiveTailDampedFourierSecondDerivPointwise f hs).comp
      hembed.continuousOn hmaps
    change ContinuousOn (Function.uncurry (positiveTailDampedFourierSecondDerivPointwise f) ∘ embed)
      (Set.uIcc a b)
    exact hcont
  have hphicont : ContinuousOn phi (Set.uIcc a b) :=
    fun t _ ↦ (hphi t).continuousAt.continuousWithinAt
  have hduint : IntervalIntegrable du volume a b := hducont.intervalIntegrable
  have hdphiint : IntervalIntegrable dphi volume a b := hdphi.intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hucont hphicont
    (fun t ht ↦ by
      have hta : a < t := by
        rw [min_eq_left hab] at ht
        exact ht.1
      have hpos : 0 < t + s := add_pos_of_nonneg_of_pos (ha.trans hta.le) hs
      change HasDerivAt ((fun q ↦ positiveTailDampedFourierDerivPointwise f q θ) ∘
        fun q ↦ q + s) (positiveTailDampedFourierSecondDerivPointwise f (t + s) θ) t
      simpa using HasDerivAt.scomp (𝕜 := ℝ) t
        (hasDerivAt_positiveTailDampedFourierDerivPointwise f hpos θ)
        ((hasDerivAt_id' t).add_const s)
      )
    (fun t _ ↦ hphi t) hduint hdphiint
  apply (eq_sub_iff_add_eq).2
  change (∫ t in a..b, du t * phi t) + ∫ t in a..b, u t * dphi t = _
  rw [add_comm]
  exact (eq_sub_iff_add_eq.mp hibp)

/-- Fubini lifts the finite positive-interval second longitudinal integration-by-parts identity
to tests depending on the circle variable. The stated product integrability is retained explicitly:
this is a flat product-measure bridge, not yet a theorem that arbitrary weak tests satisfy it, and
it makes no geometric-end assertion. -/
theorem integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ θ t, HasDerivAt (𝕜 := ℝ) (fun s ↦ phi (s, θ)) (dphi (t, θ)) t)
    (hdphi : ∀ θ, Continuous (fun t ↦ dphi (t, θ)))
    (hint : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierSecondDerivPointwise f p.1 p.2 * phi p)
      ((volume.restrict (Set.Ioc a b)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierSecondDerivPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod
            (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) =
      ∫ θ : AddCircle (2 * Real.pi),
        (positiveTailDampedFourierDerivPointwise f b θ * phi (b, θ) -
          positiveTailDampedFourierDerivPointwise f a θ * phi (a, θ) -
            ∫ t in a..b, positiveTailDampedFourierDerivPointwise f t θ * dphi (t, θ)) ∂
          @AddCircle.haarAddCircle (2 * Real.pi) inferInstance := by
  rw [integral_prod_symm (μ := volume.restrict (Set.Ioc a b))
    (ν := @AddCircle.haarAddCircle (2 * Real.pi) inferInstance) _ hint]
  change (∫ θ : AddCircle (2 * Real.pi),
      (∫ t : ℝ, positiveTailDampedFourierSecondDerivPointwise f t θ * phi (t, θ) ∂
        (volume.restrict (Set.Ioc a b))) ∂@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) = _
  apply integral_congr_ae
  filter_upwards with θ
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_positiveTailDampedFourierSecondDerivPointwise_mul f θ ha hab
    (hphi θ) (hdphi θ)

/-- Fubini lifts the shifted one-dimensional second-longitudinal identity to a compact
nonnegative flat cylinder when the displayed left product integrand is integrable.  This is a
product-measure bridge with an explicit premise, not a general weak-test or Sobolev theorem. -/
theorem integral_prod_positiveTailDampedFourierSecondDerivPointwise_shift_mul
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ θ t, HasDerivAt (𝕜 := ℝ) (fun r ↦ phi (r, θ)) (dphi (t, θ)) t)
    (hdphi : ∀ θ, Continuous (fun t ↦ dphi (t, θ)))
    (hint : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2 * phi p)
      ((volume.restrict (Set.Ioc a b)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod
            (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) =
      ∫ θ : AddCircle (2 * Real.pi),
        (positiveTailDampedFourierDerivPointwise f (b + s) θ * phi (b, θ) -
          positiveTailDampedFourierDerivPointwise f (a + s) θ * phi (a, θ) -
            ∫ t in a..b, positiveTailDampedFourierDerivPointwise f (t + s) θ * dphi (t, θ)) ∂
          @AddCircle.haarAddCircle (2 * Real.pi) inferInstance := by
  rw [integral_prod_symm (μ := volume.restrict (Set.Ioc a b))
    (ν := @AddCircle.haarAddCircle (2 * Real.pi) inferInstance) _ hint]
  change (∫ θ : AddCircle (2 * Real.pi),
      (∫ t : ℝ, positiveTailDampedFourierSecondDerivPointwise f (t + s) θ * phi (t, θ) ∂
        (volume.restrict (Set.Ioc a b))) ∂@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) = _
  apply integral_congr_ae
  filter_upwards with θ
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_positiveTailDampedFourierSecondDerivPointwise_shift_mul f θ hs ha hab
    (hphi θ) (hdphi θ)

/-- Joint continuity of a compact nonnegative-cylinder test discharges the product-integrability
premise in the shifted second-longitudinal Fubini formula.  This establishes only the displayed
shifted coordinate identity; it does not create an intrinsic weak-test space, W^(2,2), or a
geometric-end transfer. -/
theorem integral_prod_positiveTailDampedFourierSecondDerivPointwise_shift_mul_of_continuousOn
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ θ t, HasDerivAt (𝕜 := ℝ) (fun r ↦ phi (r, θ)) (dphi (t, θ)) t)
    (hdphi : ∀ θ, Continuous (fun t ↦ dphi (t, θ)))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ)) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod
            (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) =
      ∫ θ : AddCircle (2 * Real.pi),
        (positiveTailDampedFourierDerivPointwise f (b + s) θ * phi (b, θ) -
          positiveTailDampedFourierDerivPointwise f (a + s) θ * phi (a, θ) -
            ∫ t in a..b, positiveTailDampedFourierDerivPointwise f (t + s) θ * dphi (t, θ)) ∂
          @AddCircle.haarAddCircle (2 * Real.pi) inferInstance := by
  apply integral_prod_positiveTailDampedFourierSecondDerivPointwise_shift_mul
    f hs ha hab hphi hdphi
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hK : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_univ
  let shift : ℝ × AddCircle (2 * Real.pi) → ℝ × AddCircle (2 * Real.pi) :=
    fun p ↦ (p.1 + s, p.2)
  have hshift : Continuous shift := by
    dsimp [shift]
    fun_prop
  have hmaps : Set.MapsTo shift (Set.Icc a b ×ˢ Set.univ) (Set.Ici s ×ˢ Set.univ) := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    change s ≤ t + s ∧ θ ∈ Set.univ
    exact ⟨by linarith [ha.trans ht.1], hθ⟩
  have hrepcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    change ContinuousOn (Function.uncurry (positiveTailDampedFourierSecondDerivPointwise f) ∘ shift)
      (Set.Icc a b ×ˢ Set.univ)
    exact (continuousOn_uncurry_positiveTailDampedFourierSecondDerivPointwise f hs).comp
      hshift.continuousOn hmaps
  have hrep : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) := hrepcont.integrableOn_compact hK
  have hprod : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2 * phi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hphicont hrep hK
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hprod.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ))

/-- On a compact nonnegative flat cylinder after a strictly positive longitudinal shift, the
explicit second longitudinal Fourier representative is a weak derivative of the shifted first
representative against jointly continuous tests with jointly continuous longitudinal derivative
and vanishing endpoint traces.  This is only the shifted flat longitudinal component: it does not
provide an angular weak derivative, a two-variable `W^(2,2)` carrier, or a geometric-end
transfer. -/
theorem integral_prod_positiveTailDampedFourierSecondDerivPointwise_shift_mul_eq_neg_integral_prod
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ θ t, HasDerivAt (𝕜 := ℝ) (fun r ↦ phi (r, θ)) (dphi (t, θ)) t)
    (hdphi : ∀ θ, Continuous (fun t ↦ dphi (t, θ)))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ))
    (hdphicont : ContinuousOn dphi (Set.Icc a b ×ˢ Set.univ))
    (hleft : ∀ θ, phi (a, θ) = 0) (hright : ∀ θ, phi (b, θ) = 0) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod
            (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) =
      - ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod
            (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hK : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_univ
  let shift : ℝ × AddCircle (2 * Real.pi) → ℝ × AddCircle (2 * Real.pi) :=
    fun p ↦ (p.1 + s, p.2)
  have hshift : Continuous shift := by
    dsimp [shift]
    fun_prop
  have hmaps : Set.MapsTo shift (Set.Icc a b ×ˢ Set.univ) (Set.Ici s ×ˢ Set.univ) := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    change s ≤ t + s ∧ θ ∈ Set.univ
    exact ⟨by linarith [ha.trans ht.1], hθ⟩
  have hrepcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    change ContinuousOn (Function.uncurry (positiveTailDampedFourierDerivPointwise f) ∘ shift)
      (Set.Icc a b ×ˢ Set.univ)
    exact (continuousOn_uncurry_positiveTailDampedFourierDerivPointwise f hs).comp
      hshift.continuousOn hmaps
  have hrep : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) := hrepcont.integrableOn_compact hK
  have hprod : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2 * dphi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hdphicont hrep hK
  have hsubset : Set.Ioc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi))) ⊆
      Set.Icc a b ×ˢ Set.univ :=
    Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ)
  have hint : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2 * dphi p)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    change IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2 * dphi p)
      (Set.Ioc a b ×ˢ Set.univ) (volume.prod μ)
    exact hprod.mono_set hsubset
  calc
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) =
      ∫ θ : AddCircle (2 * Real.pi),
        (positiveTailDampedFourierDerivPointwise f (b + s) θ * phi (b, θ) -
          positiveTailDampedFourierDerivPointwise f (a + s) θ * phi (a, θ) -
            ∫ t in a..b, positiveTailDampedFourierDerivPointwise f (t + s) θ * dphi (t, θ)) ∂μ :=
      integral_prod_positiveTailDampedFourierSecondDerivPointwise_shift_mul_of_continuousOn
        f hs ha hab hphi hdphi hphicont
    _ = -(∫ θ : AddCircle (2 * Real.pi),
        (∫ t in a..b, positiveTailDampedFourierDerivPointwise f (t + s) θ * dphi (t, θ)) ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with θ
      simp [hleft θ, hright θ]
    _ = - ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) := by
      congr 1
      rw [integral_prod_symm (μ := volume.restrict (Set.Ioc a b)) (ν := μ) _ hint]
      apply integral_congr_ae
      filter_upwards with θ
      rw [← intervalIntegral.integral_of_le hab]

/-- A jointly continuous finite-cylinder test automatically satisfies the product-integrability
side condition in `integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul`. This is still
only a flat compact-cylinder statement: it does not construct a weak-test space, prove angular
regularity, or identify a geometric regular end. -/
theorem integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul_of_continuousOn
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ θ t, HasDerivAt (𝕜 := ℝ) (fun s ↦ phi (s, θ)) (dphi (t, θ)) t)
    (hdphi : ∀ θ, Continuous (fun t ↦ dphi (t, θ)))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ)) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierSecondDerivPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod
            (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) =
      ∫ θ : AddCircle (2 * Real.pi),
        (positiveTailDampedFourierDerivPointwise f b θ * phi (b, θ) -
          positiveTailDampedFourierDerivPointwise f a θ * phi (a, θ) -
            ∫ t in a..b, positiveTailDampedFourierDerivPointwise f t θ * dphi (t, θ)) ∂
          @AddCircle.haarAddCircle (2 * Real.pi) inferInstance := by
  apply integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul f ha hab hphi hdphi
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hK : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_univ
  have hrepcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierSecondDerivPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    exact (continuousOn_uncurry_positiveTailDampedFourierSecondDerivPointwise f ha).mono
      (Set.prod_mono Set.Icc_subset_Ici_self (fun _ hθ ↦ hθ))
  have hrep : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierSecondDerivPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    hrepcont.integrableOn_compact hK
  have hprod : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierSecondDerivPointwise f p.1 p.2 * phi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hphicont hrep hK
  have hsubset : Set.Ioc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi))) ⊆
      Set.Icc a b ×ˢ Set.univ :=
    Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ)
  rw [Measure.restrict_prod_eq_prod_univ]
  change IntegrableOn
    (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      positiveTailDampedFourierSecondDerivPointwise f p.1 p.2 * phi p)
    (Set.Ioc a b ×ˢ Set.univ) (volume.prod μ)
  exact hprod.mono_set hsubset

/-- The value-to-first longitudinal integration-by-parts formula on a finite flat cylinder.
Joint continuity of the test supplies the required product integrability on that compact set.
This remains a longitudinal flat-model identity, with no angular weak derivative or geometric-end
interpretation. -/
theorem integral_prod_positiveTailDampedFourierDerivPointwise_mul_of_continuousOn
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ θ t, HasDerivAt (𝕜 := ℝ) (fun s ↦ phi (s, θ)) (dphi (t, θ)) t)
    (hdphi : ∀ θ, Continuous (fun t ↦ dphi (t, θ)))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ)) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod
            (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) =
      ∫ θ : AddCircle (2 * Real.pi),
        (positiveTailDampedFourierPointwise f b θ * phi (b, θ) -
          positiveTailDampedFourierPointwise f a θ * phi (a, θ) -
            ∫ t in a..b, positiveTailDampedFourierPointwise f t θ * dphi (t, θ)) ∂
          @AddCircle.haarAddCircle (2 * Real.pi) inferInstance := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hK : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_univ
  have hrepcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    exact (continuousOn_uncurry_positiveTailDampedFourierDerivPointwise f ha).mono
      (Set.prod_mono Set.Icc_subset_Ici_self (fun _ hθ ↦ hθ))
  have hrep : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    hrepcont.integrableOn_compact hK
  have hprod : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * phi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hphicont hrep hK
  have hsubset : Set.Ioc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi))) ⊆
      Set.Icc a b ×ˢ Set.univ :=
    Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ)
  have hint : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * phi p)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    change IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * phi p)
      (Set.Ioc a b ×ˢ Set.univ) (volume.prod μ)
    exact hprod.mono_set hsubset
  rw [integral_prod_symm (μ := volume.restrict (Set.Ioc a b)) (ν := μ) _ hint]
  change (∫ θ : AddCircle (2 * Real.pi),
      (∫ t : ℝ, positiveTailDampedFourierDerivPointwise f t θ * phi (t, θ) ∂
        (volume.restrict (Set.Ioc a b))) ∂μ) = _
  apply integral_congr_ae
  filter_upwards with θ
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_positiveTailDampedFourierDerivPointwise_mul f θ ha hab
    (hphi θ) (hdphi θ)

/-- On a compact positive flat cylinder, the explicit first longitudinal Fourier representative
is a genuine weak derivative of the value representative against a jointly continuous test whose
longitudinal derivative is jointly continuous and whose endpoint traces vanish. This is a
product-measure identity, not an angular weak derivative, a two-variable `W^(2,2)` theorem, or a
transfer to a geometric regular end. -/
theorem integral_prod_positiveTailDampedFourierDerivPointwise_mul_eq_neg_integral_prod
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ θ t, HasDerivAt (𝕜 := ℝ) (fun s ↦ phi (s, θ)) (dphi (t, θ)) t)
    (hdphi : ∀ θ, Continuous (fun t ↦ dphi (t, θ)))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ))
    (hdphicont : ContinuousOn dphi (Set.Icc a b ×ˢ Set.univ))
    (hleft : ∀ θ, phi (a, θ) = 0) (hright : ∀ θ, phi (b, θ) = 0) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod
            (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) =
      - ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierPointwise f p.1 p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod
            (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hK : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_univ
  have hrepcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    exact (continuousOn_uncurry_positiveTailDampedFourierPointwise f ha).mono
      (Set.prod_mono Set.Icc_subset_Ici_self (fun _ hθ ↦ hθ))
  have hrep : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    hrepcont.integrableOn_compact hK
  have hprod : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierPointwise f p.1 p.2 * dphi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hdphicont hrep hK
  have hsubset : Set.Ioc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi))) ⊆
      Set.Icc a b ×ˢ Set.univ :=
    Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ)
  have hint : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierPointwise f p.1 p.2 * dphi p)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    change IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierPointwise f p.1 p.2 * dphi p)
      (Set.Ioc a b ×ˢ Set.univ) (volume.prod μ)
    exact hprod.mono_set hsubset
  calc
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) =
      ∫ θ : AddCircle (2 * Real.pi),
        (positiveTailDampedFourierPointwise f b θ * phi (b, θ) -
          positiveTailDampedFourierPointwise f a θ * phi (a, θ) -
            ∫ t in a..b, positiveTailDampedFourierPointwise f t θ * dphi (t, θ)) ∂μ :=
      integral_prod_positiveTailDampedFourierDerivPointwise_mul_of_continuousOn
        f ha hab hphi hdphi hphicont
    _ = -(∫ θ : AddCircle (2 * Real.pi),
        (∫ t in a..b, positiveTailDampedFourierPointwise f t θ * dphi (t, θ)) ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with θ
      simp [hleft θ, hright θ]
    _ = - ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierPointwise f p.1 p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod
            (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
      congr 1
      rw [integral_prod_symm (μ := volume.restrict (Set.Ioc a b)) (ν := μ) _ hint]
      apply integral_congr_ae
      filter_upwards with θ
      rw [← intervalIntegral.integral_of_le hab]

/-- On a compact positive flat cylinder, the explicit second longitudinal Fourier representative
is a genuine weak derivative of the first one against a jointly continuous test whose longitudinal
derivative is jointly continuous and whose endpoint traces vanish. This is a product-measure
identity, not an angular weak derivative, a two-variable `W^(2,2)` theorem, or a transfer to a
geometric regular end. -/
theorem integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul_eq_neg_integral_prod
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {phi dphi : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi : ∀ θ t, HasDerivAt (𝕜 := ℝ) (fun s ↦ phi (s, θ)) (dphi (t, θ)) t)
    (hdphi : ∀ θ, Continuous (fun t ↦ dphi (t, θ)))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ))
    (hdphicont : ContinuousOn dphi (Set.Icc a b ×ˢ Set.univ))
    (hleft : ∀ θ, phi (a, θ) = 0) (hright : ∀ θ, phi (b, θ) = 0) :
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierSecondDerivPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod
            (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) =
      - ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod
            (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hK : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_univ
  have hrepcont : ContinuousOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    exact (continuousOn_uncurry_positiveTailDampedFourierDerivPointwise f ha).mono
      (Set.prod_mono Set.Icc_subset_Ici_self (fun _ hθ ↦ hθ))
  have hrep : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    hrepcont.integrableOn_compact hK
  have hprod : IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * dphi p)
      (Set.Icc a b ×ˢ Set.univ) (volume.prod μ) :=
    by simpa only [mul_comm] using IntegrableOn.continuousOn_mul hdphicont hrep hK
  have hsubset : Set.Ioc a b ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi))) ⊆
      Set.Icc a b ×ˢ Set.univ :=
    Set.prod_mono Set.Ioc_subset_Icc_self (fun _ hθ ↦ hθ)
  have hint : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * dphi p)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    change IntegrableOn
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * dphi p)
      (Set.Ioc a b ×ˢ Set.univ) (volume.prod μ)
    exact hprod.mono_set hsubset
  calc
    ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierSecondDerivPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) =
      ∫ θ : AddCircle (2 * Real.pi),
        (positiveTailDampedFourierDerivPointwise f b θ * phi (b, θ) -
          positiveTailDampedFourierDerivPointwise f a θ * phi (a, θ) -
            ∫ t in a..b, positiveTailDampedFourierDerivPointwise f t θ * dphi (t, θ)) ∂μ :=
      integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul_of_continuousOn
        f ha hab hphi hdphi hphicont
    _ = -(∫ θ : AddCircle (2 * Real.pi),
        (∫ t in a..b, positiveTailDampedFourierDerivPointwise f t θ * dphi (t, θ)) ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with θ
      simp [hleft θ, hright θ]
    _ = - ∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * dphi p ∂
          ((volume.restrict (Set.Ioc a b)).prod μ) := by
      congr 1
      rw [integral_prod_symm (μ := volume.restrict (Set.Ioc a b)) (ν := μ) _ hint]
      apply integral_congr_ae
      filter_upwards with θ
      rw [← intervalIntegral.integral_of_le hab]

/-- The two already-proved directional integration-by-parts formulae combine into the flat
coordinate-Laplace pairing on a compact positive cylinder. Every directional test hypothesis is
kept explicit: this is neither an intrinsic two-variable weak-test space nor a `W^(2,2)` or
geometric regular-end statement. -/
theorem integral_prod_positiveTailDampedFourier_coordinateLaplacian_pairing
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {phi dlong dangular : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi_long : ∀ θ t, HasDerivAt (𝕜 := ℝ) (fun s ↦ phi (s, θ)) (dlong (t, θ)) t)
    (hdlong : ∀ θ, Continuous (fun t ↦ dlong (t, θ)))
    (hphi_angular : ∀ t x : ℝ,
      HasDerivAt (fun y : ℝ ↦ phi (t, (y : AddCircle (2 * Real.pi))))
        (dangular (t, (x : AddCircle (2 * Real.pi)))) x)
    (hdangular : ∀ t, Continuous fun θ ↦ dangular (t, θ))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ))
    (hdlongcont : ContinuousOn dlong (Set.Icc a b ×ˢ Set.univ))
    (hdangularcont : ContinuousOn dangular (Set.Icc a b ×ˢ Set.univ))
    (hleft : ∀ θ, phi (a, θ) = 0) (hright : ∀ θ, phi (b, θ) = 0) :
    (∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierSecondDerivPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle)) +
      (∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularSecondPointwise f p.1 p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle)) =
      -(∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f p.1 p.2 * dlong p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle)) -
        ∫ p : ℝ × AddCircle (2 * Real.pi),
          positiveTailDampedFourierAngularDerivPointwise f p.1 p.2 * dangular p ∂
            ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) := by
  rw [integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul_eq_neg_integral_prod
      f ha hab hphi_long hdlong hphicont hdlongcont hleft hright,
    integral_prod_haar_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral_prod
      f ha hab hphi_angular hdangular hphicont hdangularcont]
  ring

/-- The shifted longitudinal and angular product identities combine into the flat
coordinate-Laplace pairing on a compact nonnegative cylinder. Every test requirement remains
explicit. This is a pairing formula for the shifted flat representative, not an intrinsic
two-variable weak-test space, a `W^(2,2)` result, or a geometric regular-end transfer. -/
theorem integral_prod_positiveTailDampedFourier_coordinateLaplacian_shift_pairing
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b)
    {phi dlong dangular : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi_long : ∀ θ t, HasDerivAt (𝕜 := ℝ) (fun r ↦ phi (r, θ)) (dlong (t, θ)) t)
    (hdlong : ∀ θ, Continuous (fun t ↦ dlong (t, θ)))
    (hphi_angular : ∀ t x : ℝ,
      HasDerivAt (fun y : ℝ ↦ phi (t, (y : AddCircle (2 * Real.pi))))
        (dangular (t, (x : AddCircle (2 * Real.pi)))) x)
    (hdangular : ∀ t, Continuous fun θ ↦ dangular (t, θ))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ))
    (hdlongcont : ContinuousOn dlong (Set.Icc a b ×ˢ Set.univ))
    (hdangularcont : ContinuousOn dangular (Set.Icc a b ×ˢ Set.univ))
    (hleft : ∀ θ, phi (a, θ) = 0) (hright : ∀ θ, phi (b, θ) = 0) :
    (∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle)) +
      (∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2 * phi p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle)) =
      -(∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2 * dlong p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle)) -
        ∫ p : ℝ × AddCircle (2 * Real.pi),
          positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2 * dangular p ∂
            ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) := by
  rw [integral_prod_positiveTailDampedFourierSecondDerivPointwise_shift_mul_eq_neg_integral_prod
      f hs ha hab hphi_long hdlong hphicont hdlongcont hleft hright,
    integral_prod_haar_positiveTailDampedFourierAngularSecondPointwise_shift_mul_eq_neg_integral_prod
      f hs ha hab hphi_angular hdangular hphicont hdangularcont]
  ring

/-- The shifted positive Fourier tail is weakly flat-coordinate harmonic on every compact
nonnegative cylinder against tests carrying the displayed longitudinal and lifted-angular
derivatives, with vanishing longitudinal endpoint traces. This is a genuine product-measure
cancellation for that explicit class, not a density result for an intrinsic test space, a
`W^(2,2)` theorem, or a harmonicity statement on a geometric regular end. -/
theorem positiveTailDampedFourier_weak_flatCoordinateHarmonic_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b)
    {phi dlong dangular : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hphi_long : ∀ θ t, HasDerivAt (𝕜 := ℝ) (fun r ↦ phi (r, θ)) (dlong (t, θ)) t)
    (hdlong : ∀ θ, Continuous (fun t ↦ dlong (t, θ)))
    (hphi_angular : ∀ t x : ℝ,
      HasDerivAt (fun y : ℝ ↦ phi (t, (y : AddCircle (2 * Real.pi))))
        (dangular (t, (x : AddCircle (2 * Real.pi)))) x)
    (hdangular : ∀ t, Continuous fun θ ↦ dangular (t, θ))
    (hphicont : ContinuousOn phi (Set.Icc a b ×ˢ Set.univ))
    (hdlongcont : ContinuousOn dlong (Set.Icc a b ×ˢ Set.univ))
    (hdangularcont : ContinuousOn dangular (Set.Icc a b ×ˢ Set.univ))
    (hleft : ∀ θ, phi (a, θ) = 0) (hright : ∀ θ, phi (b, θ) = 0) :
    (∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2 * dlong p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle)) +
      (∫ p : ℝ × AddCircle (2 * Real.pi),
        positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2 * dangular p ∂
          ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle)) = 0 := by
  have hpair := integral_prod_positiveTailDampedFourier_coordinateLaplacian_shift_pairing
    f hs ha hab hphi_long hdlong hphi_angular hdangular hphicont hdlongcont hdangularcont
      hleft hright
  have hleftzero :
      (∫ p : ℝ × AddCircle (2 * Real.pi),
          positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2 * phi p ∂
            ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle)) +
        (∫ p : ℝ × AddCircle (2 * Real.pi),
          positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2 * phi p ∂
            ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle)) = 0 := by
    have hangular :
        ∫ p : ℝ × AddCircle (2 * Real.pi),
          positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2 * phi p ∂
            ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle) =
          -(∫ p : ℝ × AddCircle (2 * Real.pi),
            positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2 * phi p ∂
              ((volume.restrict (Set.Ioc a b)).prod AddCircle.haarAddCircle)) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with p
      simp [positiveTailDampedFourierAngularSecondPointwise]
    rw [hangular]
    ring
  linear_combination hpair - hleftzero

/-- After every positive longitudinal shift, the explicit second-longitudinal derivative Fourier
representative is jointly almost-everywhere strongly measurable on the actual product measure. -/
theorem aestronglyMeasurable_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2)
      ((volume.prod (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)).restrict
        (Set.Ioi 0 ×ˢ Set.univ)) := by
  let shift : ℝ × AddCircle (2 * Real.pi) → ℝ × AddCircle (2 * Real.pi) :=
    fun p ↦ (p.1 + s, p.2)
  have hshift : Continuous shift := by
    dsimp [shift]
    fun_prop
  have hmaps : Set.MapsTo shift (Set.Ioi 0 ×ˢ Set.univ) (Set.Ici s ×ˢ Set.univ) := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    change 0 < t at ht
    exact ⟨by change s ≤ t + s; linarith, hθ⟩
  have hcont : ContinuousOn
      (Function.uncurry (positiveTailDampedFourierSecondDerivPointwise f) ∘ shift)
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuousOn_uncurry_positiveTailDampedFourierSecondDerivPointwise f hs).comp
      hshift.continuousOn hmaps
  convert hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ) using 1
  ext p
  rfl

/-- The circle integral of the squared norm of the explicit second-longitudinal derivative
Fourier representative is exactly the squared norm of its canonical `L²` slice. -/
theorem integral_norm_sq_positiveTailDampedFourierSecondDerivPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    (∫ θ : AddCircle (2 * Real.pi), ‖positiveTailDampedFourierSecondDerivPointwise f t θ‖ ^ 2
      ∂@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) =
      ‖positiveTailDampedSecondDerivSynthesize f t‖ ^ 2 := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  let g : C(AddCircle (2 * Real.pi), ℂ) := positiveTailDampedFourierSecondDerivContinuous f t
  have hmem : MemLp (g : AddCircle (2 * Real.pi) → ℂ) 2 μ := ContinuousMap.memLp μ ℂ g
  have hnorm : ‖ContinuousMap.toLp 2 μ ℂ g‖ =
      Real.sqrt (∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ) := by
    calc
      ‖ContinuousMap.toLp 2 μ ℂ g‖ = ‖hmem.toLp g‖ := rfl
      _ = (eLpNorm (g : AddCircle (2 * Real.pi) → ℂ) 2 μ).toReal := Lp.norm_toLp g hmem
      _ = Real.sqrt (∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ) := by
        have hnonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ :=
          integral_nonneg fun _ ↦ sq_nonneg _
        rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
        norm_num
        rw [ENNReal.toReal_ofReal]
        · rw [Real.sqrt_eq_rpow]
        · exact Real.rpow_nonneg hnonneg _
  have hslice : ContinuousMap.toLp 2 μ ℂ g = positiveTailDampedSecondDerivSynthesize f t := by
    simpa only [μ, g] using toLp_positiveTailDampedFourierSecondDerivContinuous_eq f ht
  rw [hslice] at hnorm
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hnorm
  have hint_nonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hpoint : ∀ θ : AddCircle (2 * Real.pi),
      g θ = positiveTailDampedFourierSecondDerivPointwise f t θ := by
    intro θ
    simpa only [g] using positiveTailDampedFourierSecondDerivContinuous_apply f ht θ
  calc
    (∫ θ : AddCircle (2 * Real.pi), ‖positiveTailDampedFourierSecondDerivPointwise f t θ‖ ^ 2
        ∂μ) = ∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards with θ
          rw [hpoint θ]
    _ = ‖positiveTailDampedSecondDerivSynthesize f t‖ ^ 2 := by
      nlinarith [Real.sq_sqrt hint_nonneg]

/-- A summable uniform majorant for the second longitudinal Fourier derivative after a positive
cylinder shift.  It is an L2-series constant, not a geometric Hessian norm. -/
noncomputable def positiveTailDampedSecondDerivMajorant
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (s : ℝ) : ℝ :=
  ∑' k : ℕ, ‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
    Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)))

/-- The second-derivative shift majorant is summable for every positive shift. -/
theorem summable_positiveTailDampedSecondDerivMajorant
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ ↦ ‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
      Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)))) := by
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-(s / 2) * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 (by linarith)
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)) := by
    simpa using (summable_nat_add_iff 2).mpr hbase
  exact htail.mul_left ‖f‖

/-- The actual L2 second-derivative synthesis is continuous on every positively shifted open
half-cylinder.  The proof is uniform summation of the explicit Fourier modes. -/
theorem continuousOn_positiveTailDampedSecondDerivSynthesize_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun t ↦ positiveTailDampedSecondDerivSynthesize f (t + s)) (Set.Ioi 0) := by
  change ContinuousOn (fun t ↦ ∑' k : ℕ,
    positiveTailDampedFourierSecondDerivTerm f k (t + s)) (Set.Ioi 0)
  apply continuousOn_tsum
  · intro k
    unfold positiveTailDampedFourierSecondDerivTerm
    fun_prop
  · exact summable_positiveTailDampedSecondDerivMajorant f hs
  · intro k t ht
    change 0 < t at ht
    have hs_half : s / 2 < s := by linarith
    have hs_le : s ≤ t + s := by linarith
    exact norm_positiveTailDampedFourierSecondDerivTerm_le (t := s) (s := t + s) f
      (hs_half.trans_le hs_le) k

/-- The shifted actual L2 second derivative is bounded by its explicit summable Fourier
majorant.  This is a flat model estimate and deliberately does not name a W22 slot. -/
theorem norm_positiveTailDampedSecondDerivSynthesize_shift_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    ‖positiveTailDampedSecondDerivSynthesize f (t + s)‖ ≤
      positiveTailDampedSecondDerivMajorant f s := by
  rw [positiveTailDampedSecondDerivSynthesize, positiveTailDampedSecondDerivMajorant]
  apply tsum_of_norm_bounded (summable_positiveTailDampedSecondDerivMajorant f hs).hasSum
  intro k
  have hs_half : s / 2 < s := by linarith
  have hs_le : s ≤ t + s := by linarith
  exact norm_positiveTailDampedFourierSecondDerivTerm_le (t := s) (s := t + s) f
    (hs_half.trans_le hs_le) k

/-- The second derivative synthesis has the Fourier coordinates obtained by summing the
single-mode coordinates.  This is a genuine L2/Fourier identity, still on the flat circle. -/
theorem circleFourierEquiv_positiveTailDampedSecondDerivSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (n : ℤ) :
    circleFourierEquiv (positiveTailDampedSecondDerivSynthesize f t) n =
      ∑' k : ℕ, (((k + 2 : ℕ) : ℂ) ^ 2 *
        ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
          fourierCoeff f (↑(k + 2) : ℤ)) *
        ((Pi.single (↑(k + 2) : ℤ) (1 : ℂ) : ℤ → ℂ) n)) := by
  rw [positiveTailDampedSecondDerivSynthesize]
  have hmap : circleFourierEquiv (∑' k : ℕ,
      positiveTailDampedFourierSecondDerivTerm f k t) =
      ∑' k : ℕ, circleFourierEquiv (positiveTailDampedFourierSecondDerivTerm f k t) :=
    circleFourierEquiv.toContinuousLinearEquiv.map_tsum
  have hmapn := congrArg (fun a : lp (fun _ : ℤ ↦ ℂ) 2 ↦ a n) hmap
  rw [hmapn]
  have hsum := (summable_positiveTailDampedFourierSecondDerivTerms f ht).map
    circleFourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap
    circleFourierEquiv.toContinuousLinearEquiv.continuous
  have heval := (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n).map_tsum hsum
  change (∑' k : ℕ, circleFourierEquiv
    (positiveTailDampedFourierSecondDerivTerm f k t)) n = _
  change (∑' k : ℕ, circleFourierEquiv
    (positiveTailDampedFourierSecondDerivTerm f k t)) n =
      ∑' k : ℕ, circleFourierEquiv
        (positiveTailDampedFourierSecondDerivTerm f k t) n at heval
  rw [heval]
  simp_rw [circleFourierEquiv_positiveTailDampedFourierSecondDerivTerm]

/-- The first-derivative synthesis made total by zero extension away from positive times. -/
noncomputable def positiveTailDampedDerivSynthesizePos
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  if ht : 0 < t then positiveTailDampedDerivSynthesize f t ht else 0

/-- Away from the cylinder origin, the totalized first derivative has a uniform actual-L2 bound.
The positive offset `s` is essential: this does not claim a derivative bound at `t = 0`. -/
theorem norm_positiveTailDampedDerivSynthesizePos_shift_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    ‖positiveTailDampedDerivSynthesizePos f (t + s)‖ ≤ s⁻¹ * ‖f‖ := by
  rw [positiveTailDampedDerivSynthesizePos, dite_eq_left (by linarith)]
  calc
    ‖positiveTailDampedDerivSynthesize f (t + s) (by linarith)‖ ≤
        (t + s)⁻¹ * ‖f‖ :=
      norm_positiveTailDampedDerivSynthesize_le f (by linarith)
    _ ≤ s⁻¹ * ‖f‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [one_div] using one_div_le_one_div_of_le hs (by linarith)

/-- On every positively shifted half-cylinder, the explicit first-derivative Fourier
representative has finite product square norm with the cylindrical factor `exp (2 δ t)` when
`δ < 0`. This uses only the positive-offset smoothing bound, and is not a weak-Sobolev or
geometric-end assertion. -/
theorem integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierDerivPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2)
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    simpa only [Measure.restrict_prod_eq_prod_univ] using
      aestronglyMeasurable_uncurry_positiveTailDampedFourierDerivPointwise_shift f hs
  have hweight : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦ Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    have hcont : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        Real.exp (2 * δ * p.1)) := by fun_prop
    exact hcont.aestronglyMeasurable
  have hweighted : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod μ) :=
    ((hmeas.norm).pow 2).mul hweight
  rw [integrable_prod_iff hweighted]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let g : C(AddCircle (2 * Real.pi), ℂ) :=
      positiveTailDampedFourierDerivContinuous f (t + s)
    have hmem : MemLp (g : AddCircle (2 * Real.pi) → ℂ) 2 μ := ContinuousMap.memLp μ ℂ g
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    have heq : (fun θ : AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierDerivPointwise f (t + s) θ‖ ^ 2) =
        fun θ ↦ ‖g θ‖ ^ 2 := by
      funext θ
      rw [← positiveTailDampedFourierDerivContinuous_apply f hpos θ]
    convert (hmem.integrable_norm_pow (by norm_num)).const_mul
      (Real.exp (2 * δ * t)) using 1
    ext θ
    rw [← positiveTailDampedFourierDerivContinuous_apply f hpos θ]
    ring
  · have hmajor : Integrable
        (fun t : ℝ ↦ (s⁻¹ * ‖f‖) ^ 2 * Real.exp (2 * δ * t))
        (volume.restrict (Set.Ioi 0)) := by
      simpa only [smul_eq_mul, ← mul_assoc] using
        (integrableOn_exp_mul_Ioi (a := 2 * δ) (by linarith) 0).const_mul
          ((s⁻¹ * ‖f‖) ^ 2)
    refine Integrable.mono' hmajor hweighted.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    have hinner_nonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi),
        ‖positiveTailDampedFourierDerivPointwise f (t + s) θ‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    simp only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    rw [integral_mul_const, integral_norm_sq_positiveTailDampedFourierDerivPointwise f hpos]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have hbound := norm_positiveTailDampedDerivSynthesizePos_shift_le f hs ht.le
    have hpos_eq : positiveTailDampedDerivSynthesizePos f (t + s) =
        positiveTailDampedDerivSynthesize f (t + s) hpos := by
      rw [positiveTailDampedDerivSynthesizePos, dite_eq_left hpos]
    rw [hpos_eq] at hbound
    have hsq : ‖positiveTailDampedDerivSynthesize f (t + s) hpos‖ ^ 2 ≤
        (s⁻¹ * ‖f‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hs.le) (norm_nonneg _))).2 hbound
    exact mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)

/-- Fubini identifies the flat weighted product square norm of the explicit derivative Fourier
representative with the weighted norm of its totalized canonical derivative `L²` slices. This
does not establish a weak derivative or transfer to the paper's geometric end. -/
theorem integral_weighted_norm_sq_uncurry_positiveTailDampedFourierDerivPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    (∫ p : ℝ × AddCircle (2 * Real.pi),
      ‖positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
        Real.exp (2 * δ * p.1)
      ∂((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))) =
      ∫ t : ℝ, ‖positiveTailDampedDerivSynthesizePos f (t + s)‖ ^ 2 *
        Real.exp (2 * δ * t) ∂(volume.restrict (Set.Ioi 0)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hint : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    simpa only [μ] using
      integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierDerivPointwise_shift f hs hδ
  calc
    (∫ p : ℝ × AddCircle (2 * Real.pi),
      ‖positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
        Real.exp (2 * δ * p.1) ∂((volume.restrict (Set.Ioi 0)).prod μ)) =
        ∫ t : ℝ, ∫ θ : AddCircle (2 * Real.pi),
          ‖positiveTailDampedFourierDerivPointwise f (t + s) θ‖ ^ 2 *
            Real.exp (2 * δ * t) ∂μ ∂(volume.restrict (Set.Ioi 0)) :=
      integral_prod _ hint
    _ = ∫ t : ℝ, ‖positiveTailDampedDerivSynthesizePos f (t + s)‖ ^ 2 *
          Real.exp (2 * δ * t) ∂(volume.restrict (Set.Ioi 0)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
      rw [integral_mul_const, integral_norm_sq_positiveTailDampedFourierDerivPointwise f hpos]
      rw [positiveTailDampedDerivSynthesizePos, dite_eq_left hpos]

/-- The explicit first angular Fourier representative has the same flat weighted product square
norm as the longitudinal representative after every positive shift.  This is one coordinate slot
of the flat model only; it does not make a two-variable weak Sobolev carrier or a geometric end. -/
theorem integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularDerivPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  apply (integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierDerivPointwise_shift
    f hs hδ).congr
  exact Filter.Eventually.of_forall fun p ↦ by
    change ‖positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
        Real.exp (2 * δ * p.1) =
      ‖positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
        Real.exp (2 * δ * p.1)
    rw [norm_positiveTailDampedFourierAngularDerivPointwise]

/-- The explicit second-longitudinal derivative Fourier representative has finite flat weighted
product square norm after every positive shift when `δ < 0`. This is not a weak-Sobolev or
geometric-end assertion. -/
theorem integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2)
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    simpa only [Measure.restrict_prod_eq_prod_univ] using
      aestronglyMeasurable_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift f hs
  have hweight : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦ Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    have hcont : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        Real.exp (2 * δ * p.1)) := by fun_prop
    exact hcont.aestronglyMeasurable
  have hweighted : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod μ) :=
    ((hmeas.norm).pow 2).mul hweight
  rw [integrable_prod_iff hweighted]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let g : C(AddCircle (2 * Real.pi), ℂ) :=
      positiveTailDampedFourierSecondDerivContinuous f (t + s)
    have hmem : MemLp (g : AddCircle (2 * Real.pi) → ℂ) 2 μ := ContinuousMap.memLp μ ℂ g
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    convert (hmem.integrable_norm_pow (by norm_num)).const_mul
      (Real.exp (2 * δ * t)) using 1
    ext θ
    rw [← positiveTailDampedFourierSecondDerivContinuous_apply f hpos θ]
    ring
  · have hmajor_nonneg : 0 ≤ positiveTailDampedSecondDerivMajorant f s := by
      rw [positiveTailDampedSecondDerivMajorant]
      apply tsum_nonneg
      intro k
      positivity
    have hmajor : Integrable
        (fun t : ℝ ↦ (positiveTailDampedSecondDerivMajorant f s) ^ 2 *
          Real.exp (2 * δ * t))
        (volume.restrict (Set.Ioi 0)) := by
      simpa only [smul_eq_mul, ← mul_assoc] using
        (integrableOn_exp_mul_Ioi (a := 2 * δ) (by linarith) 0).const_mul
          ((positiveTailDampedSecondDerivMajorant f s) ^ 2)
    refine Integrable.mono' hmajor hweighted.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    have hinner_nonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi),
        ‖positiveTailDampedFourierSecondDerivPointwise f (t + s) θ‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    simp only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    rw [integral_mul_const,
      integral_norm_sq_positiveTailDampedFourierSecondDerivPointwise f hpos]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have hbound := norm_positiveTailDampedSecondDerivSynthesize_shift_le f hs ht.le
    have hsq : ‖positiveTailDampedSecondDerivSynthesize f (t + s)‖ ^ 2 ≤
        (positiveTailDampedSecondDerivMajorant f s) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hmajor_nonneg).2 hbound
    exact mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)

/-- Fubini identifies the flat weighted product square norm of the explicit second-longitudinal
derivative Fourier representative with the weighted norm of its canonical `L²` slices. This
does not establish a weak derivative or transfer to the paper's geometric end. -/
theorem integral_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    (∫ p : ℝ × AddCircle (2 * Real.pi),
      ‖positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
        Real.exp (2 * δ * p.1)
      ∂((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))) =
      ∫ t : ℝ, ‖positiveTailDampedSecondDerivSynthesize f (t + s)‖ ^ 2 *
        Real.exp (2 * δ * t) ∂(volume.restrict (Set.Ioi 0)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hint : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    simpa only [μ] using
      integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift f hs hδ
  calc
    (∫ p : ℝ × AddCircle (2 * Real.pi),
      ‖positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
        Real.exp (2 * δ * p.1) ∂((volume.restrict (Set.Ioi 0)).prod μ)) =
        ∫ t : ℝ, ∫ θ : AddCircle (2 * Real.pi),
          ‖positiveTailDampedFourierSecondDerivPointwise f (t + s) θ‖ ^ 2 *
            Real.exp (2 * δ * t) ∂μ ∂(volume.restrict (Set.Ioi 0)) :=
      integral_prod _ hint
    _ = ∫ t : ℝ, ‖positiveTailDampedSecondDerivSynthesize f (t + s)‖ ^ 2 *
          Real.exp (2 * δ * t) ∂(volume.restrict (Set.Ioi 0)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
      rw [integral_mul_const,
        integral_norm_sq_positiveTailDampedFourierSecondDerivPointwise f hpos]

/-- The pointwise angular multiplier has the same flat weighted product-square slot as the
second-longitudinal representative after every positive shift. This follows from its exact
pointwise negation; it is not a claim of angular weak differentiability. -/
theorem integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularSecondPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  simpa only [positiveTailDampedFourierAngularSecondPointwise, norm_neg] using
    integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift
      f hs hδ

/-- The explicit mixed-coordinate representative has finite flat weighted product square norm
after every positive shift for `δ < 0`.  It is transferred by the exact `-I` isometry from the
second longitudinal representative, not inferred from a Sobolev completion or a geometric end. -/
theorem integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierMixedDerivPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierMixedDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  apply (integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift
    f hs hδ).congr
  exact Filter.Eventually.of_forall fun p ↦ by
    change ‖positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
        Real.exp (2 * δ * p.1) =
      ‖positiveTailDampedFourierMixedDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
        Real.exp (2 * δ * p.1)
    rw [norm_positiveTailDampedFourierMixedDerivPointwise]

/-- All six displayed flat coordinate square terms of the explicit positive Fourier tail are
integrable after every positive shift in every weight `δ < 0`.  The finite sum includes the
ordered mixed representative, but is only a concrete product-measure energy statement: it is
not a completed `W^(2,2)` norm, an intrinsic weak-derivative theorem, or a geometric-end result. -/
theorem integrable_weighted_coordinateSquareSum_positiveTailDampedFourier_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2 * Real.exp (2 * δ * p.1) +
        ‖positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1) +
        ‖positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1) +
        ‖positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1) +
        ‖positiveTailDampedFourierMixedDerivPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1) +
        ‖positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  have hvalue := integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift
    f hs (by linarith : δ < 2)
  have hlong := integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierDerivPointwise_shift
    f hs hδ
  have hang := integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularDerivPointwise_shift
    f hs hδ
  have hsecond := integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift
    f hs hδ
  have hmixed := integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierMixedDerivPointwise_shift
    f hs hδ
  have hangSecond :=
    integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularSecondPointwise_shift f hs hδ
  exact ((((hvalue.add hlong).add hang).add hsecond).add hmixed).add hangSecond

/-- Fubini identifies the angular multiplier's flat weighted product square norm with its
canonical `L²` multiplier slices. This remains a representative identity, not angular weak
regularity or a geometric-end statement. -/
theorem integral_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularSecondPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    (∫ p : ℝ × AddCircle (2 * Real.pi),
      ‖positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2‖ ^ 2 *
        Real.exp (2 * δ * p.1)
      ∂((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))) =
      ∫ t : ℝ, ‖positiveTailDampedAngularSecondSynthesize f (t + s)‖ ^ 2 *
        Real.exp (2 * δ * t) ∂(volume.restrict (Set.Ioi 0)) := by
  simpa only [positiveTailDampedFourierAngularSecondPointwise,
    positiveTailDampedAngularSecondSynthesize, norm_neg] using
    integral_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift
      f hs hδ

/-- Restating the first synthesis derivative with the totalized derivative function makes the
two successive `HasDerivAt` results composable on the positive cylinder half-line. -/
theorem hasDerivAt_positiveTailDampedSynthesizePos_toDerivPos
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (𝕜 := ℝ) (positiveTailDampedSynthesizePos f)
      (positiveTailDampedDerivSynthesizePos f t) t := by
  simpa only [positiveTailDampedDerivSynthesizePos, dite_eq_left ht] using
    hasDerivAt_positiveTailDampedSynthesizePos f ht

/-- The canonical derivative synthesis is differentiable at every positive cylinder time, with
second derivative the actual `L²` Fourier sum.  This is flat-model regularity only. -/
theorem hasDerivAt_positiveTailDampedDerivSynthesizePos
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (𝕜 := ℝ) (positiveTailDampedDerivSynthesizePos f)
      (positiveTailDampedSecondDerivSynthesize f t) t := by
  have hseries := hasDerivAt_tsum_positiveTailDampedFourierDerivTerm f ht
  change HasDerivAt (𝕜 := ℝ) (fun s ↦ ∑' k : ℕ,
    positiveTailDampedFourierDerivTerm f k s)
    (positiveTailDampedSecondDerivSynthesize f t) t at hseries
  refine hseries.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [positiveTailDampedDerivSynthesizePos, dite_eq_left hs]
  exact (hasSum_positiveTailDampedFourierDerivTerms f s hs).tsum_eq.symm

/-- The actual L2 derivative candidate has exactly the intended Fourier coefficients. -/
@[simp] theorem fourierCoeff_positiveTailDampedDerivSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 < t) (n : ℤ) :
    fourierCoeff (positiveTailDampedDerivSynthesize f t ht) n =
      positiveTailDampedDerivCoeff f t n := by
  simp [positiveTailDampedDerivSynthesize, positiveTailDampedDerivLp]

/-- The actual L2 second derivative has the flat-cylinder Fourier multiplier `n²` on every
coefficient.  This uses the proved positive-time L2 derivatives and Fourier-coordinate map; it
is still a flat unweighted model statement, not harmonicity of a geometric end. -/
theorem fourierCoeff_positiveTailDampedSecondDerivSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (n : ℤ) :
    fourierCoeff (positiveTailDampedSecondDerivSynthesize f t) n =
      (n : ℂ) ^ 2 * positiveTailDampedCoeff f t n := by
  let L : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) →L[ℝ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n).restrictScalars ℝ |>.comp
      (circleFourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
  have hderiv := hasDerivAt_positiveTailDampedDerivSynthesizePos f ht
  have hL (x : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) :
      L x = fourierCoeff x n := by
    change (circleFourierEquiv x) n = fourierCoeff x n
    exact circleFourierEquiv_apply x n
  have hmap := (L.hasFDerivAt (x := positiveTailDampedDerivSynthesizePos f t)).comp t
    hderiv.hasFDerivAt
  have hmap' : HasDerivAt (fun s ↦ L (positiveTailDampedDerivSynthesizePos f s))
      (L (positiveTailDampedSecondDerivSynthesize f t)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hmap.hasDerivAt
  have hcoeff : HasDerivAt
      (fun s ↦ fourierCoeff (positiveTailDampedDerivSynthesizePos f s) n)
      (fourierCoeff (positiveTailDampedSecondDerivSynthesize f t) n) t := by
    simpa only [hL] using hmap'
  have hlocal : (fun s ↦ fourierCoeff (positiveTailDampedDerivSynthesizePos f s) n)
      =ᶠ[nhds t] (fun s ↦ -(n : ℂ) * positiveTailDampedCoeff f s n) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    rw [positiveTailDampedDerivSynthesizePos, dite_eq_left hs,
      fourierCoeff_positiveTailDampedDerivSynthesize]
    rfl
  have hknown : HasDerivAt (fun s ↦ -(n : ℂ) * positiveTailDampedCoeff f s n)
      ((n : ℂ) ^ 2 * positiveTailDampedCoeff f t n) t :=
    hasDerivAt_positiveTailDampedCoeff_deriv f n t
  exact (hcoeff.congr_of_eventuallyEq hlocal.symm).unique hknown

/-- The twice differentiable positive-time L2 tail satisfies the flat mode equation in every
Fourier coordinate.  This is a coefficient-level statement about the constructed circle L2
curve, not a pointwise cylinder PDE or a harmonic geometric end. -/
theorem positiveTailDampedSynthesizePos_fourier_modeEquation
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (n : ℤ) :
    fourierCoeff (positiveTailDampedSecondDerivSynthesize f t) n =
      (n : ℂ) ^ 2 * fourierCoeff (positiveTailDampedSynthesizePos f t) n := by
  rw [fourierCoeff_positiveTailDampedSecondDerivSynthesize f ht n,
    positiveTailDampedSynthesizePos, dite_eq_left ht.le,
    fourierCoeff_positiveTailDampedSynthesize]

/-- The continuous scalar angular-multiplier representative has exactly the already constructed
angular `L²` multiplier as its `toLp` image at positive time. This identifies a representative
for that multiplier; it does not turn it into an angular weak derivative. -/
theorem toLp_positiveTailDampedFourierAngularSecondContinuous_eq
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ
      (positiveTailDampedFourierAngularSecondContinuous f t) =
      positiveTailDampedAngularSecondSynthesize f t := by
  rw [positiveTailDampedFourierAngularSecondContinuous,
    positiveTailDampedAngularSecondSynthesize, map_neg]
  exact congrArg Neg.neg (toLp_positiveTailDampedFourierSecondDerivContinuous_eq f ht)

/-- At positive time the angular multiplier has the expected `-n²` symbol on the actual circle
`L²` synthesis.  Together with the longitudinal multiplier this is precisely the flat-cylinder
Laplace sign convention in Fourier coordinates; it does not provide an intrinsic Sobolev or
geometric angular derivative. -/
theorem fourierCoeff_positiveTailDampedAngularSecondSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (n : ℤ) :
    fourierCoeff (positiveTailDampedAngularSecondSynthesize f t) n =
      -((n : ℂ) ^ 2) * positiveTailDampedCoeff f t n := by
  rw [positiveTailDampedAngularSecondSynthesize, ← circleFourierEquiv_apply]
  have hmap : circleFourierEquiv (-positiveTailDampedSecondDerivSynthesize f t) =
      -circleFourierEquiv (positiveTailDampedSecondDerivSynthesize f t) :=
    map_neg circleFourierEquiv (positiveTailDampedSecondDerivSynthesize f t)
  rw [hmap]
  change -(circleFourierEquiv (positiveTailDampedSecondDerivSynthesize f t) n) = _
  rw [circleFourierEquiv_apply,
    fourierCoeff_positiveTailDampedSecondDerivSynthesize f ht n]
  ring

/-- The constructed positive-time `L²` tail solves the flat cylindrical Laplace equation in
the Fourier-multiplier sense.  Both summands are actual circle `L²` objects, but this equality
neither supplies weak two-variable derivatives nor identifies the construction with a harmonic
function on the paper's regular end. -/
theorem positiveTailDamped_flatCylinderLaplace_eq_zero
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (_ht : 0 < t) :
    positiveTailDampedSecondDerivSynthesize f t +
      positiveTailDampedAngularSecondSynthesize f t = 0 := by
  simp [positiveTailDampedAngularSecondSynthesize]

/-- The selected pointwise longitudinal-second representative and pointwise angular multiplier
cancel exactly. This is scalar Fourier-multiplier bookkeeping, not a pointwise assertion that an
angular derivative exists or that a geometric cylinder function is harmonic. -/
theorem positiveTailDamped_secondLongitudinal_add_angularMultiplier_pointwise_eq_zero
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    positiveTailDampedFourierSecondDerivPointwise f t θ +
      positiveTailDampedFourierAngularSecondPointwise f t θ = 0 := by
  simp [positiveTailDampedFourierAngularSecondPointwise]

/-- The real part of every explicit damped Fourier coefficient is a genuine real separated-mode
solution.  This concerns the constructed flat coefficient curve, not a coefficient extracted
from an arbitrary harmonic end. -/
theorem solves_re_positiveTailDampedCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (n : ℤ) :
    CylindricalEnd.CrossSection.Solves (n : ℝ)
      (fun t ↦ (positiveTailDampedCoeff f t n).re) := by
  apply ComplexModeODE.solves_re_of_complex_mode
  · intro t
    exact hasDerivAt_positiveTailDampedCoeff f n t
  · intro t
    have hcast : (((n : ℝ) : ℂ) ^ 2) = (n : ℂ) ^ 2 := by norm_num
    rw [hcast]
    exact hasDerivAt_positiveTailDampedCoeff_deriv f n t

/-- The imaginary part of every explicit damped Fourier coefficient is a genuine real
separated-mode solution, with the same scope limitation as the real-part statement. -/
theorem solves_im_positiveTailDampedCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (n : ℤ) :
    CylindricalEnd.CrossSection.Solves (n : ℝ)
      (fun t ↦ (positiveTailDampedCoeff f t n).im) := by
  apply ComplexModeODE.solves_im_of_complex_mode
  · intro t
    exact hasDerivAt_positiveTailDampedCoeff f n t
  · intro t
    have hcast : (((n : ℝ) : ℂ) ^ 2) = (n : ℂ) ^ 2 := by norm_num
    rw [hcast]
    exact hasDerivAt_positiveTailDampedCoeff_deriv f n t

end SteklovLean.CircleFourierL2

section AxiomCheck

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierMixedDerivPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierMixedDerivPointwise

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierMixedDerivPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierMixedDerivPointwise

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierAngularDerivPointwise_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierAngularDerivPointwise_longitudinal

/-- info: 'SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierMixedDerivPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierMixedDerivPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.integrable_weighted_coordinateSquareSum_positiveTailDampedFourier_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integrable_weighted_coordinateSquareSum_positiveTailDampedFourier_shift

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierDerivPointwise_eq_I_mul_angularDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierDerivPointwise_eq_I_mul_angularDeriv

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierDerivPointwise_angularCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierDerivPointwise_angularCoordinate

/-- info: 'SteklovLean.CircleFourierL2.integral_haar_positiveTailDampedFourierMixedDerivPointwise_mul_eq_neg_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_haar_positiveTailDampedFourierMixedDerivPointwise_mul_eq_neg_integral

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_haar_positiveTailDampedFourierMixedDerivPointwise_mul_eq_neg_integral_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_haar_positiveTailDampedFourierMixedDerivPointwise_mul_eq_neg_integral_prod

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_haar_positiveTailDampedFourierMixedDerivPointwise_shift_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_haar_positiveTailDampedFourierMixedDerivPointwise_shift_mul

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_haar_positiveTailDampedFourierMixedDerivPointwise_shift_mul_eq_neg_integral_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_haar_positiveTailDampedFourierMixedDerivPointwise_shift_mul_eq_neg_integral_prod

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_haar_positiveTailDampedFourierAngularSecondPointwise_shift_mul_eq_neg_integral_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_haar_positiveTailDampedFourierAngularSecondPointwise_shift_mul_eq_neg_integral_prod

/-- info: 'SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularDerivPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularDerivPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.intCast_mul_exp_neg_mul_le_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.intCast_mul_exp_neg_mul_le_inv

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedDerivLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedDerivLp

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedDerivSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedDerivSynthesize

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedDerivSynthesize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedDerivSynthesize_le

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedIntFourierDerivTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedIntFourierDerivTerm

/-- info: 'SteklovLean.CircleFourierL2.hasSum_positiveTailDampedIntFourierDerivSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasSum_positiveTailDampedIntFourierDerivSeries

/-- info: 'SteklovLean.CircleFourierL2.hasSum_positiveTailDampedFourierDerivTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasSum_positiveTailDampedFourierDerivTerms

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierDerivContinuousTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierDerivContinuousTerm

/-- info: 'SteklovLean.CircleFourierL2.summable_positiveTailDampedFourierDerivContinuousTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_positiveTailDampedFourierDerivContinuousTerms

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierDerivContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierDerivContinuous

/-- info: 'SteklovLean.CircleFourierL2.toLp_positiveTailDampedFourierDerivContinuous_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.toLp_positiveTailDampedFourierDerivContinuous_eq

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierDerivPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierDerivPointwise

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierDerivPointwise_le_tsum_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierDerivPointwise_le_tsum_norm

/-- info: 'SteklovLean.CircleFourierL2.continuousOn_uncurry_positiveTailDampedFourierDerivPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.continuousOn_uncurry_positiveTailDampedFourierDerivPointwise

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierDerivContinuous_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierDerivContinuous_apply

/-- info: 'SteklovLean.CircleFourierL2.aestronglyMeasurable_uncurry_positiveTailDampedFourierDerivPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.aestronglyMeasurable_uncurry_positiveTailDampedFourierDerivPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.integral_norm_sq_positiveTailDampedFourierDerivPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_norm_sq_positiveTailDampedFourierDerivPointwise

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedSynthesizePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedSynthesizePos

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedSynthesizePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedSynthesizePos

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedSecondDerivSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedSecondDerivSynthesize

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierSecondDerivContinuousTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierSecondDerivContinuousTerm

/-- info: 'SteklovLean.CircleFourierL2.summable_positiveTailDampedFourierSecondDerivContinuousTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_positiveTailDampedFourierSecondDerivContinuousTerms

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierSecondDerivContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierSecondDerivContinuous

/-- info: 'SteklovLean.CircleFourierL2.toLp_positiveTailDampedFourierSecondDerivContinuous_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.toLp_positiveTailDampedFourierSecondDerivContinuous_eq

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierSecondDerivPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierSecondDerivPointwise

/-- info: 'SteklovLean.CircleFourierL2.continuousOn_uncurry_positiveTailDampedFourierSecondDerivPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.continuousOn_uncurry_positiveTailDampedFourierSecondDerivPointwise

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierSecondDerivContinuous_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierSecondDerivContinuous_apply

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierDerivPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierDerivPointwise

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierPointwise

/-- info: 'SteklovLean.CircleFourierL2.intervalIntegral_positiveTailDampedFourierDerivPointwise_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.intervalIntegral_positiveTailDampedFourierDerivPointwise_mul

/-- info: 'SteklovLean.CircleFourierL2.intervalIntegral_positiveTailDampedFourierSecondDerivPointwise_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.intervalIntegral_positiveTailDampedFourierSecondDerivPointwise_mul

/-- info: 'SteklovLean.CircleFourierL2.intervalIntegral_positiveTailDampedFourierSecondDerivPointwise_shift_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.intervalIntegral_positiveTailDampedFourierSecondDerivPointwise_shift_mul

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierSecondDerivPointwise_shift_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierSecondDerivPointwise_shift_mul

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierSecondDerivPointwise_shift_mul_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierSecondDerivPointwise_shift_mul_of_continuousOn

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierSecondDerivPointwise_shift_mul_eq_neg_integral_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierSecondDerivPointwise_shift_mul_eq_neg_integral_prod

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul_of_continuousOn

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierDerivPointwise_mul_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierDerivPointwise_mul_of_continuousOn

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierDerivPointwise_mul_eq_neg_integral_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierDerivPointwise_mul_eq_neg_integral_prod

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul_eq_neg_integral_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourierSecondDerivPointwise_mul_eq_neg_integral_prod

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourier_coordinateLaplacian_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourier_coordinateLaplacian_pairing

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourier_coordinateLaplacian_shift_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_positiveTailDampedFourier_coordinateLaplacian_shift_pairing

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourier_weak_flatCoordinateHarmonic_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourier_weak_flatCoordinateHarmonic_shift

/-- info: 'SteklovLean.CircleFourierL2.aestronglyMeasurable_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.aestronglyMeasurable_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.integral_norm_sq_positiveTailDampedFourierSecondDerivPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_norm_sq_positiveTailDampedFourierSecondDerivPointwise

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedSecondDerivMajorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedSecondDerivMajorant

/-- info: 'SteklovLean.CircleFourierL2.summable_positiveTailDampedSecondDerivMajorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_positiveTailDampedSecondDerivMajorant

/-- info: 'SteklovLean.CircleFourierL2.continuousOn_positiveTailDampedSecondDerivSynthesize_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.continuousOn_positiveTailDampedSecondDerivSynthesize_shift

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedSecondDerivSynthesize_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedSecondDerivSynthesize_shift_le

/-- info: 'SteklovLean.CircleFourierL2.circleFourierEquiv_positiveTailDampedSecondDerivSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.circleFourierEquiv_positiveTailDampedSecondDerivSynthesize

/-- info: 'SteklovLean.CircleFourierL2.fourierCoeff_positiveTailDampedSecondDerivSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.fourierCoeff_positiveTailDampedSecondDerivSynthesize

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedSynthesizePos_fourier_modeEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedSynthesizePos_fourier_modeEquation

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedAngularSecondSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedAngularSecondSynthesize

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierAngularSecondPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierAngularSecondPointwise

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierAngularSecondContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierAngularSecondContinuous

/-- info: 'SteklovLean.CircleFourierL2.continuousOn_uncurry_positiveTailDampedFourierAngularSecondPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.continuousOn_uncurry_positiveTailDampedFourierAngularSecondPointwise

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierAngularSecondContinuous_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierAngularSecondContinuous_apply

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierAngularDerivPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierAngularDerivPointwise

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierAngularDerivPointwise_eq_neg_I_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierAngularDerivPointwise_eq_neg_I_mul

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierAngularDerivPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierAngularDerivPointwise

/-- info: 'SteklovLean.CircleFourierL2.continuousOn_uncurry_positiveTailDampedFourierAngularDerivPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.continuousOn_uncurry_positiveTailDampedFourierAngularDerivPointwise

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierPointwise_angularCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierPointwise_angularCoordinate

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierAngularDerivPointwise_angularCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierAngularDerivPointwise_angularCoordinate

/-- info: 'SteklovLean.CircleFourierL2.integral_positiveTailDampedFourierAngularDerivPointwise_mul_eq_neg_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_positiveTailDampedFourierAngularDerivPointwise_mul_eq_neg_integral

/-- info: 'SteklovLean.CircleFourierL2.integral_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral

/-- info: 'SteklovLean.CircleFourierL2.integral_haar_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_haar_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_haar_positiveTailDampedFourierAngularSecondPointwise_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_haar_positiveTailDampedFourierAngularSecondPointwise_mul

/-- info: 'SteklovLean.CircleFourierL2.integral_prod_haar_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_prod_haar_positiveTailDampedFourierAngularSecondPointwise_mul_eq_neg_integral_prod

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierPointwise_flatCoordinateHarmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierPointwise_flatCoordinateHarmonic

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierDerivPointwise_eq_tsum_deriv_fullCircleTailMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierDerivPointwise_eq_tsum_deriv_fullCircleTailMode

/-- info: 'SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularSecondPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularSecondPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.integral_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularSecondPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularSecondPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.toLp_positiveTailDampedFourierAngularSecondContinuous_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.toLp_positiveTailDampedFourierAngularSecondContinuous_eq

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDamped_secondLongitudinal_add_angularMultiplier_pointwise_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDamped_secondLongitudinal_add_angularMultiplier_pointwise_eq_zero

/-- info: 'SteklovLean.CircleFourierL2.fourierCoeff_positiveTailDampedAngularSecondSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.fourierCoeff_positiveTailDampedAngularSecondSynthesize

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDamped_flatCylinderLaplace_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDamped_flatCylinderLaplace_eq_zero

/-- info: 'SteklovLean.CircleFourierL2.solves_re_positiveTailDampedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.solves_re_positiveTailDampedCoeff

/-- info: 'SteklovLean.CircleFourierL2.solves_im_positiveTailDampedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.solves_im_positiveTailDampedCoeff

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedDerivSynthesizePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedDerivSynthesizePos

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedDerivSynthesizePos_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedDerivSynthesizePos_shift_le

/-- info: 'SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierDerivPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierDerivPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.integral_weighted_norm_sq_uncurry_positiveTailDampedFourierDerivPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_weighted_norm_sq_uncurry_positiveTailDampedFourierDerivPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.integral_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedSynthesizePos_toDerivPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedSynthesizePos_toDerivPos

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedDerivSynthesizePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedDerivSynthesizePos

/-- info: 'SteklovLean.CircleFourierL2.fourierCoeff_positiveTailDampedDerivSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.fourierCoeff_positiveTailDampedDerivSynthesize

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierDerivPointwise_le_six_mul_norm_mul_exp_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierDerivPointwise_le_six_mul_norm_mul_exp_neg_two

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierAngularDerivPointwise_le_six_mul_norm_mul_exp_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierAngularDerivPointwise_le_six_mul_norm_mul_exp_neg_two

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierDerivPointwise_add_norm_angularDeriv_le_twelve_mul_norm_mul_exp_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierDerivPointwise_add_norm_angularDeriv_le_twelve_mul_norm_mul_exp_neg_two

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourier_coordinateSum_div_sqrt_conformal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourier_coordinateSum_div_sqrt_conformal_le

end AxiomCheck
