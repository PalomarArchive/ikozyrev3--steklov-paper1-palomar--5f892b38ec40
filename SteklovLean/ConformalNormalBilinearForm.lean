module

public import SteklovLean.ConformalAngularMetric

@[expose] public section

/-! Full bilinear normal form from the derived Gauss coefficients. -/
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace SteklovLean.ConformalNormalBilinearForm
open ProductHalfPlaneC1Splice

theorem bilinear_normal_form (G : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (D : Plane →L[ℝ] Plane) (hsym : ∀ v w, G v w = G w v)
    (hrr : G (D (1, 0)) (D (1, 0)) = 1)
    (hrt : G (D (1, 0)) (D (0, 1)) = 0) (v w : Plane) :
    G (D v) (D w) = v.1 * w.1 + G (D (0, 1)) (D (0, 1)) * v.2 * w.2 := by
  have htr : G (D (0, 1)) (D (1, 0)) = 0 := (hsym _ _).trans hrt
  have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
    ext <;> simp
  have hw : w = w.1 • ((1, 0) : Plane) + w.2 • ((0, 1) : Plane) := by
    ext <;> simp
  conv_lhs => rw [hv, hw]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hrr, hrt, htr]
  ring

end SteklovLean.ConformalNormalBilinearForm

/-- info: 'SteklovLean.ConformalNormalBilinearForm.bilinear_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalBilinearForm.bilinear_normal_form
