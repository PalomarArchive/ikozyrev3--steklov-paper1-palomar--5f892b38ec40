module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Radius estimates for a normalized exterior coordinate change

The actual O(1/r) coordinate error implies a quadratic relative-radius and
logarithmic error and a cubic reciprocal-coordinate error. No asymptotic
expansion or pole normal form is assumed.
-/
noncomputable section
namespace SteklovLean.NearIdentityRadius

variable {E : Type*} [SeminormedAddCommGroup E]

/-- An absolute coordinate error gives an exact relative-radius bound. -/
theorem relative_radius_error {x y : E} {K : ℝ} (hx : 0 < ‖x‖)
    (h : ‖y - x‖ ≤ K / ‖x‖) : |‖y‖ / ‖x‖ - 1| ≤ K / ‖x‖ ^ 2 := by
  have hn : |‖y‖ - ‖x‖| ≤ K / ‖x‖ := (abs_norm_sub_norm_le y x).trans h
  have he : ‖y‖ / ‖x‖ - 1 = (‖y‖ - ‖x‖) / ‖x‖ := by field_simp
  rw [he, abs_div, abs_of_pos hx]
  calc
    _ ≤ (K / ‖x‖) / ‖x‖ := div_le_div_of_nonneg_right hn hx.le
    _ = _ := by ring

/-- Far enough out, both radii are comparable by explicit fixed factors. -/
theorem radius_comparison {x y : E} {K : ℝ} (hx : 0 < ‖x‖)
    (hfar : 2 * K ≤ ‖x‖ ^ 2) (h : ‖y - x‖ ≤ K / ‖x‖) :
    ‖x‖ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 * ‖x‖ / 2 := by
  have hK : K / ‖x‖ ≤ ‖x‖ / 2 := by
    apply (div_le_iff₀ hx).mpr
    nlinarith
  have hn := (abs_le.mp ((abs_norm_sub_norm_le y x).trans h))
  constructor <;> linarith

/-- The logarithmic radius error is quadratic in the original radius. -/
theorem log_radius_error {x y : E} {K : ℝ} (hx : 0 < ‖x‖)
    (hfar : 2 * K ≤ ‖x‖ ^ 2) (h : ‖y - x‖ ≤ K / ‖x‖) :
    |Real.log ‖y‖ - Real.log ‖x‖| ≤ 2 * K / ‖x‖ ^ 2 := by
  have hcomp := radius_comparison hx hfar h
  have hder (t : ℝ) (ht : t ∈ Set.Ici (‖x‖ / 2)) : DifferentiableAt ℝ Real.log t :=
    (Real.hasDerivAt_log (ne_of_gt ((half_pos hx).trans_le ht))).differentiableAt
  have hbound (t : ℝ) (ht : t ∈ Set.Ici (‖x‖ / 2)) : ‖deriv Real.log t‖ ≤ 2 / ‖x‖ := by
    rw [(Real.hasDerivAt_log (ne_of_gt ((half_pos hx).trans_le ht))).deriv,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ((half_pos hx).trans_le ht))]
    calc
      _ ≤ (‖x‖ / 2)⁻¹ := inv_anti₀ (half_pos hx) ht
      _ = _ := by ring
  have hm := (convex_Ici (‖x‖ / 2)).norm_image_sub_le_of_norm_deriv_le hder hbound
    (show ‖x‖ ∈ Set.Ici (‖x‖ / 2) by change ‖x‖ / 2 ≤ ‖x‖; linarith) hcomp.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
  calc
    _ ≤ 2 / ‖x‖ * |‖y‖ - ‖x‖| := hm
    _ ≤ 2 / ‖x‖ * (K / ‖x‖) :=
      mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le y x).trans h) (by positivity)
    _ = _ := by ring

/-- Complex reciprocal coordinates have a cubic error after normalization. -/
theorem reciprocal_error {x y : ℂ} {K : ℝ} (hK : 0 ≤ K) (hx : 0 < ‖x‖)
    (hfar : 2 * K ≤ ‖x‖ ^ 2) (h : ‖y - x‖ ≤ K / ‖x‖) :
    ‖y⁻¹ - x⁻¹‖ ≤ 2 * K / ‖x‖ ^ 3 := by
  have hcomp := radius_comparison hx hfar h
  have hy : 0 < ‖y‖ := (half_pos hx).trans_le hcomp.1
  rw [← dist_eq_norm, dist_inv_inv₀ (norm_pos_iff.mp hy) (norm_pos_iff.mp hx), dist_eq_norm]
  calc
    _ ≤ (K / ‖x‖) / (‖y‖ * ‖x‖) := div_le_div_of_nonneg_right h (by positivity)
    _ ≤ (K / ‖x‖) / ((‖x‖ / 2) * ‖x‖) := by gcongr; exact hcomp.1
    _ = _ := by field_simp

end SteklovLean.NearIdentityRadius

/-- info: 'SteklovLean.NearIdentityRadius.relative_radius_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NearIdentityRadius.relative_radius_error

/-- info: 'SteklovLean.NearIdentityRadius.radius_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NearIdentityRadius.radius_comparison

/-- info: 'SteklovLean.NearIdentityRadius.log_radius_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NearIdentityRadius.log_radius_error

/-- info: 'SteklovLean.NearIdentityRadius.reciprocal_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NearIdentityRadius.reciprocal_error
