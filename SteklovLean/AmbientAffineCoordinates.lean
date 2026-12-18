module

public import SteklovLean.ImmersionCoordinates
public import Mathlib.Analysis.Normed.Affine.Isometry

@[expose] public section

noncomputable section
namespace SteklovLean.AmbientAffineCoordinates
open ImmersionCoordinates

/-- A real linear form in the original three Euclidean coordinates. -/
theorem linear_coordinates (L : Ambient3 →L[ℝ] ℝ) (x : Ambient3) :
    L x = L (EuclideanSpace.single 0 1) * x 0 +
      L (EuclideanSpace.single 1 1) * x 1 + L (EuclideanSpace.single 2 1) * x 2 := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr x)
  simpa [map_sum, EuclideanSpace.basisFun_apply, Fin.sum_univ_three,
    smul_eq_mul, mul_comm] using h.symm

/-- An arbitrary affine isometric frame supplies all three coefficients and its translation. -/
theorem exists_frame_coordinates (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (L : Ambient3 →L[ℝ] ℝ) :
    ∃ p q z w : ℝ, ∀ x : Ambient3,
      L x = p * (e x) 0 + q * (e x) 1 + z * (e x) 2 + w := by
  let A : Ambient3 →L[ℝ] ℝ := L.comp e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨A (EuclideanSpace.single 0 1), A (EuclideanSpace.single 1 1),
    A (EuclideanSpace.single 2 1), L (e.symm 0), ?_⟩
  intro x
  have he := e.symm.map_vadd (0 : Ambient3) (e x)
  simp only [vadd_eq_add, add_zero, e.symm_apply_apply] at he
  have hL := congrArg L he
  rw [map_add] at hL
  change L x = A (e x) + L (e.symm 0) at hL
  rw [hL, linear_coordinates]
end SteklovLean.AmbientAffineCoordinates

/-- info: 'SteklovLean.AmbientAffineCoordinates.linear_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AmbientAffineCoordinates.linear_coordinates

/-- info: 'SteklovLean.AmbientAffineCoordinates.exists_frame_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AmbientAffineCoordinates.exists_frame_coordinates
