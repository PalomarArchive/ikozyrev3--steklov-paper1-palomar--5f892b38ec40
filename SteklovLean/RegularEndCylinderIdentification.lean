module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.RegularEndPhysicalChart
public import SteklovLean.ExteriorCylinderCover

@[expose] public section

/-! # Identifying the two literal cylinder readings for the same charts

The complex puncture cylinder used by the scalar PDE is exactly the original physical
parametrization used by the growing metric, through the fixed Euclidean complex isometry.
-/
noncomputable section
open Set
open scoped ContDiff Manifold
namespace SteklovLean.RegularEndCylinderIdentification
open ExteriorCylinderCover ExteriorPunctureChart HuberOssermanBridge RegularEndGraph
open ImmersionCoordinates RegularEndCompactCore RegularEndPhysicalChart
open RegularEndCartesianParametrization

private theorem baseComplex_symm_eq (z : ℂ) :
    baseComplex.symm z = WithLp.toLp 2 (z.re, z.im) := by
  change Complex.isometryOfOrthonormal polarCoordinateOrthonormalBasis z = _
  rw [Complex.isometryOfOrthonormal_apply, polarCoordinateOrthonormalBasis_zero,
    polarCoordinateOrthonormalBasis_one]
  apply (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).injective
  simp

theorem poleBase_complex (z : ℂ) :
    poleBase (baseComplex.symm z) = baseComplex.symm (Complex.exp z) := by
  rw [baseComplex_symm_eq]
  dsimp only [poleBase, WithLp.ofLp_toLp, cylinderPoleCoordUncurried, cylinderPoleCoord]
  rw [mul_comm Complex.I, Complex.re_add_im]

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- Exact equality of the literal physical parametrizations, for all complex parameters.
This uses the same p, c and e, not an identification of independently chosen charts. -/
theorem puncture_cylinder_eq (D : ExteriorRegularGraphEnd F)
    (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (c : OpenPartialHomeomorph M (WithLp 2 (ℝ × ℝ))) (p : OpenPartialHomeomorph M ℂ)
    (hc : c = (physicalChart D).trans e)
    (hp : ∀ z, p.symm z = c.symm (baseComplex.symm z⁻¹)) (z : ℂ) :
    p.symm (Complex.exp (-z)) =
      (cartesianParam D ∘ coverMap e) (baseComplex.symm z) := by
  rw [hp, Complex.exp_neg, inv_inv, hc]
  change cartesianParam D (e.symm (baseComplex.symm (Complex.exp z))) =
    cartesianParam D (e.symm (poleBase (baseComplex.symm z)))
  rw [poleBase_complex]

end SteklovLean.RegularEndCylinderIdentification

/-- info: 'SteklovLean.RegularEndCylinderIdentification.poleBase_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCylinderIdentification.poleBase_complex

/-- info: 'SteklovLean.RegularEndCylinderIdentification.puncture_cylinder_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCylinderIdentification.puncture_cylinder_eq
