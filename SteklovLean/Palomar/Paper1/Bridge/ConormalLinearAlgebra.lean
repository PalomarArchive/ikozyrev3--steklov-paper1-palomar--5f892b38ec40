module
public import SteklovLean.Palomar.Paper1.Bridge.GeometricInput

/-! Two-dimensional metric orthogonality forces a radial tangent lift to be conormal. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace Palomar.Paper1.Bridge

theorem orthogonal_tangent_eq_smul (D : Plane →L[ℝ] Ambient)
    (hD : Function.Injective D) (ν v : Plane) (hν : ν 0 ≠ 0)
    (hνt : inner ℝ (D ν) (D (planeBasis 1)) = 0)
    (hvt : inner ℝ (D v) (D (planeBasis 1)) = 0) :
    v = (v 0 / ν 0) • ν := by
  let a := v 0 / ν 0
  let w := v - a • ν
  have hw0 : w 0 = 0 := by
    change v 0 - a * ν 0 = 0
    simp [a, hν]
  have hwe : w = w 1 • planeBasis 1 := by
    ext i
    fin_cases i
    · simpa [planeBasis] using hw0
    · simp [planeBasis]
  have hwt : inner ℝ (D w) (D (planeBasis 1)) = 0 := by
    simp only [w, map_sub, map_smul, inner_sub_left, real_inner_smul_left, hvt, hνt,
      mul_zero, sub_self]
  have ht : 0 < inner ℝ (D (planeBasis 1)) (D (planeBasis 1)) := by
    apply real_inner_self_pos.mpr
    intro hz
    have hh : planeBasis 1 = 0 := hD (by simpa using hz)
    have hh1 := congrArg (fun x : Plane ↦ x 1) hh
    simpa [planeBasis] using hh1
  rw [hwe, map_smul, real_inner_smul_left] at hwt
  have hw1 : w 1 = 0 := (mul_eq_zero.mp hwt).resolve_right (ne_of_gt ht)
  have hw : w = 0 := by rw [hwe, hw1, zero_smul]
  exact sub_eq_zero.mp hw

end Palomar.Paper1.Bridge
