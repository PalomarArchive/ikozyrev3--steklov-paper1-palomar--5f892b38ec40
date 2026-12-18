module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SteklovLean.BoundaryIntervalPoincare

/-- A zero boundary value controls the interval L2 mass by normal energy.
The constant depends only on the interval length, not on support beyond it. -/
theorem integral_sq_le (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hzero : f 0 = 0) :
    (∫ x in 0..R, (f x)^2) ≤ 4 * R^2 * ∫ x in 0..R, (deriv f x)^2 := by
  have hd := hf.continuous_deriv_one
  have hc : Continuous (fun x ↦ -(f x)^2 + 2 * (R-x) * f x * deriv f x) := by fun_prop
  have hder (x : ℝ) : HasDerivAt (fun x ↦ (R-x) * (f x)^2)
      (-(f x)^2 + 2 * (R-x) * f x * deriv f x) x := by
    convert ((hasDerivAt_const x R).sub (hasDerivAt_id x)).mul
      (((hf.differentiable one_ne_zero) x).hasDerivAt.pow 2) using 1 <;> (first | rfl | (simp only [Pi.sub_apply, Pi.pow_apply, id_eq]; ring))
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hder x) (hc.intervalIntegrable 0 R)
  have hn : IntervalIntegrable (fun x ↦ -(f x)^2) volume 0 R :=
    (show Continuous (fun x ↦ -(f x)^2) by fun_prop).intervalIntegrable 0 R
  have hm : IntervalIntegrable (fun x ↦ 2 * (R-x) * f x * deriv f x) volume 0 R :=
    (show Continuous (fun x ↦ 2 * (R-x) * f x * deriv f x) by fun_prop).intervalIntegrable 0 R
  have hi : (∫ x in 0..R, (f x)^2) =
      ∫ x in 0..R, 2 * (R-x) * f x * deriv f x := by
    rw [intervalIntegral.integral_add hn hm, intervalIntegral.integral_neg] at hft
    simp only [sub_self, zero_mul, hzero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hft
    linarith
  have hb := intervalIntegral.integral_mono_on hR
    (show IntervalIntegrable (fun x ↦ 2 * (R-x) * f x * deriv f x) volume 0 R from
      (show Continuous (fun x ↦ 2 * (R-x) * f x * deriv f x) by fun_prop).intervalIntegrable 0 R)
    (show IntervalIntegrable (fun x ↦ (f x)^2 / 2 + 2 * R^2 * (deriv f x)^2) volume 0 R from
      (show Continuous (fun x ↦ (f x)^2 / 2 + 2 * R^2 * (deriv f x)^2) by fun_prop).intervalIntegrable 0 R)
    (fun x hx ↦ by
      have hs : (R-x)^2 ≤ R^2 := sq_le_sq₀ (sub_nonneg.mpr hx.2) hR |>.mpr (by linarith [hx.1])
      have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg (deriv f x))
      nlinarith [sq_nonneg (f x - 2 * (R-x) * deriv f x)])
  have hl : IntervalIntegrable (fun x ↦ (f x)^2 / 2) volume 0 R :=
    (show Continuous (fun x ↦ (f x)^2 / 2) by fun_prop).intervalIntegrable 0 R
  have hr : IntervalIntegrable (fun x ↦ 2 * R^2 * (deriv f x)^2) volume 0 R :=
    (show Continuous (fun x ↦ 2 * R^2 * (deriv f x)^2) by fun_prop).intervalIntegrable 0 R
  rw [← hi, intervalIntegral.integral_add hl hr,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at hb
  linarith
end SteklovLean.BoundaryIntervalPoincare

/-- info: 'SteklovLean.BoundaryIntervalPoincare.integral_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryIntervalPoincare.integral_sq_le
