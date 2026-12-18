module

public import SteklovLean.PlanarLocalInverse
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-! # The original two-dimensional basis fixes the Jacobian normalization
The linear comparison with the standard real coordinate pair is constructed
from the original basis. Conjugating a derivative by its inverse gives exactly
the signed two-by-two determinant of that derivative in the original basis.
-/

noncomputable section
open Module
namespace SteklovLean.BasisPairJacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (b : Basis (Fin 2) ℝ E)

/-- The comparison map uses the coordinates of the actual given basis. -/
def toPair : E ≃L[ℝ] ℝ × ℝ :=
  PlanarLocalInverse.pairEquiv b (b.coord 0).toContinuousLinearMap (b.coord 1).toContinuousLinearMap
    (by simp)

/-- Both comparison coordinates are the original basis coordinates. -/
theorem toPair_apply (x : E) : toPair b x = (b.repr x 0, b.repr x 1) := rfl

/-- The two vectors of the chosen basis become the literal standard axes of
the coordinate pair. -/
theorem toPair_basis (i : Fin 2) : toPair b (b i) = Basis.finTwoProd ℝ i := by
  fin_cases i <;> simp [toPair_apply, Basis.finTwoProd_zero, Basis.finTwoProd_one]

/-- The inverse comparison is the literal original-basis expansion. -/
theorem toPair_symm_apply (y : ℝ × ℝ) : (toPair b).symm y = y.1 • b 0 + y.2 • b 1 := by
  apply (toPair b).injective
  simp [toPair_apply]

/-- The determinant used by the same-space change-of-variables theorem is
exactly the true derivative matrix in the original basis and coordinate pair. -/
theorem det_comp_symm (D : E →L[ℝ] ℝ × ℝ) :
    (((toPair b).symm : (ℝ × ℝ) →L[ℝ] E).comp D).toLinearMap.det =
      (D (b 0)).1 * (D (b 1)).2 - (D (b 1)).1 * (D (b 0)).2 := by
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, toPair_symm_apply]

end SteklovLean.BasisPairJacobian

/-- info: 'SteklovLean.BasisPairJacobian.toPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BasisPairJacobian.toPair

/-- info: 'SteklovLean.BasisPairJacobian.toPair_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BasisPairJacobian.toPair_apply

/-- info: 'SteklovLean.BasisPairJacobian.toPair_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BasisPairJacobian.toPair_basis

/-- info: 'SteklovLean.BasisPairJacobian.toPair_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BasisPairJacobian.toPair_symm_apply

/-- info: 'SteklovLean.BasisPairJacobian.det_comp_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BasisPairJacobian.det_comp_symm
