module

public import SteklovLean.IntervalOscillation

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SteklovLean.IntervalOverlapPoincare

/-- A positive-length subinterval controls the constant part; the actual
integrated derivative energy controls oscillation on the whole interval. -/
theorem mass_le (R a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ R)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ x in 0..R, (f x)^2) ≤
      8 * R^2 * (∫ x in 0..R, (deriv f x)^2) +
        (2 * R / (b-a)) * ∫ x in a..b, (f x)^2 := by
  have hR : 0 ≤ R := le_trans ha (le_trans hab.le hb)
  let E := ∫ x in 0..R, (deriv f x)^2
  let J := ∫ x in a..b, (f x)^2
  have hy (x : ℝ) (hx : x ∈ Icc 0 R) :
      (b-a) * (f x)^2 ≤ (b-a) * (8 * R * E) + 2 * J := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab.le
      (show IntervalIntegrable (fun _ : ℝ ↦ (f x)^2) volume a b from intervalIntegrable_const)
      (show IntervalIntegrable (fun y ↦ 8*R*E + 2*(f y)^2) volume a b from
        (show Continuous (fun y ↦ 8*R*E + 2*(f y)^2) by fun_prop).intervalIntegrable a b)
      (fun y hy ↦ by
        have ho := IntervalOscillation.sub_sq_le R hR f hf hx
          (show y ∈ Icc 0 R from ⟨le_trans ha hy.1, le_trans hy.2 hb⟩)
        change (f x - f y)^2 ≤ 4*R*E at ho
        nlinarith [sq_nonneg (f x - 2*f y)])
    have hi : IntervalIntegrable (fun y ↦ 2*(f y)^2) volume a b :=
      (show Continuous (fun y ↦ 2*(f y)^2) by fun_prop).intervalIntegrable a b
    simp only [intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hm
    simpa only [J, mul_assoc, mul_left_comm, mul_comm] using hm
  have hm := intervalIntegral.integral_mono_on (μ := volume) hR
    (((hf.continuous.pow 2).const_mul (b-a)).intervalIntegrable 0 R)
    (show IntervalIntegrable (fun _ : ℝ ↦ (b-a)*(8*R*E)+2*J) volume 0 R from intervalIntegrable_const) hy
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hm
  have hfinal : (b-a) * (∫ x in 0..R, (f x)^2) ≤
      (b-a) * (8*R^2*E + (2*R/(b-a))*J) := by
    calc
      _ ≤ (R-0) * ((b-a)*(8*R*E)+2*J) := hm
      _ = (b-a) * (8*R^2*E + (2*R/(b-a))*J) := by
        field_simp [ne_of_gt (sub_pos.mpr hab)]
        <;> ring
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp hfinal

end SteklovLean.IntervalOverlapPoincare

/-- info: 'SteklovLean.IntervalOverlapPoincare.mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntervalOverlapPoincare.mass_le
