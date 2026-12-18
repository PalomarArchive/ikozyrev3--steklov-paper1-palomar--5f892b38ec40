module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-!
# Finite-dimensional contorsion algebra

For an antisymmetric continuous bilinear map `T` on a finite-dimensional real inner-product
space, the Riesz map turns the standard contorsion trilinear form into an endomorphism-valued
one-form.  The resulting correction is skew-adjoint in its value argument and its antisymmetric
part is `-T`.

## Limitations

This file proves only finite-dimensional fiberwise linear algebra.  It does not specialize the
construction to a tangent bundle, add the correction to any local or global covariant derivative,
construct a metric-compatible torsion-free connection, prove regularity, construct a
Levi--Civita connection or Hessian, or change the status of any `Paper1AnalyticInput` field.
-/

noncomputable section

namespace SteklovLean.Contorsion

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The Riesz representative of the standard contorsion trilinear form. -/
def contorsionVec (T : W →L[ℝ] W →L[ℝ] W) (X Y : W) : W := by
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  let covector : W →ₗ[ℝ] ℝ :=
    { toFun := fun Z => (2 : ℝ)⁻¹ *
        (- inner ℝ (T X Y) Z + inner ℝ (T Y Z) X - inner ℝ (T Z X) Y)
      map_add' := by
        intro Z Z'
        simp [map_add, inner_add_left, inner_add_right]
        ring
      map_smul' := by
        intro c Z
        simp [map_smul, inner_smul_left, inner_smul_right]
        ring }
  exact (InnerProductSpace.toDual ℝ W).symm
    (LinearMap.toContinuousLinearMap covector)

set_option linter.style.haveILetI false in
/-- The defining Riesz identity for `contorsionVec`. -/
theorem inner_contorsionVec (T : W →L[ℝ] W →L[ℝ] W) (X Y Z : W) :
    inner ℝ (contorsionVec T X Y) Z = (2 : ℝ)⁻¹ *
      (- inner ℝ (T X Y) Z + inner ℝ (T Y Z) X - inner ℝ (T Z X) Y) := by
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  rw [contorsionVec, InnerProductSpace.toDual_symm_apply]
  rfl

/-- The algebraic contorsion one-form, ordered as `correction value direction`.

Thus `contorsionOf T Y X` represents the conventional `K_X Y`. -/
def contorsionOf (T : W →L[ℝ] W →L[ℝ] W) : W →L[ℝ] W →L[ℝ] W := by
  let innerMap : W →ₗ[ℝ] (W →L[ℝ] W) :=
    { toFun := fun Y => LinearMap.toContinuousLinearMap
        { toFun := fun X => contorsionVec T X Y
          map_add' := by
            intro X X'
            apply ext_inner_right ℝ
            intro Z
            rw [inner_contorsionVec, inner_add_left, inner_contorsionVec,
              inner_contorsionVec]
            simp [map_add, inner_add_left, inner_add_right]
            ring
          map_smul' := by
            intro c X
            apply ext_inner_right ℝ
            intro Z
            rw [inner_contorsionVec, inner_smul_left, inner_contorsionVec]
            simp [map_smul, inner_smul_left, inner_smul_right]
            ring }
      map_add' := by
        intro Y Y'
        ext X
        apply ext_inner_right ℝ
        intro Z
        change inner ℝ (contorsionVec T X (Y + Y')) Z =
          inner ℝ (contorsionVec T X Y + contorsionVec T X Y') Z
        rw [inner_contorsionVec, inner_add_left, inner_contorsionVec,
          inner_contorsionVec]
        simp [map_add, inner_add_left, inner_add_right]
        ring
      map_smul' := by
        intro c Y
        ext X
        apply ext_inner_right ℝ
        intro Z
        change inner ℝ (contorsionVec T X (c • Y)) Z =
          inner ℝ (c • contorsionVec T X Y) Z
        rw [inner_contorsionVec, inner_smul_left, inner_contorsionVec]
        simp [map_smul, inner_smul_left, inner_smul_right]
        ring }
  exact LinearMap.toContinuousLinearMap innerMap

/-- The conventional contorsion formula, with `contorsionOf T Y X = K_X Y`. -/
theorem inner_contorsionOf (T : W →L[ℝ] W →L[ℝ] W) (X Y Z : W) :
    inner ℝ (contorsionOf T Y X) Z = (2 : ℝ)⁻¹ *
      (- inner ℝ (T X Y) Z + inner ℝ (T Y Z) X - inner ℝ (T Z X) Y) := by
  change inner ℝ (contorsionVec T X Y) Z = _
  exact inner_contorsionVec T X Y Z

/-- The contorsion correction of the zero torsion tensor is zero. -/
theorem contorsionOf_zero :
    contorsionOf (0 : W →L[ℝ] W →L[ℝ] W) = 0 := by
  ext X Y
  apply ext_inner_right ℝ
  intro Z
  rw [inner_contorsionOf]
  simp

/-- For antisymmetric `T`, contorsion is skew-adjoint in its value argument.

This is the fiberwise identity that would preserve metric compatibility after a future, separate
connection-level specialization. -/
theorem inner_contorsionOf_skew (T : W →L[ℝ] W →L[ℝ] W)
    (hT : ∀ X Y, T X Y = -T Y X) (X Y Z : W) :
    inner ℝ (contorsionOf T Y X) Z + inner ℝ Y (contorsionOf T Z X) = 0 := by
  rw [show inner ℝ Y (contorsionOf T Z X) =
    inner ℝ (contorsionOf T Z X) Y from real_inner_comm _ _]
  rw [inner_contorsionOf, inner_contorsionOf,
    hT X Z, hT Z Y, hT Y X]
  simp only [inner_neg_left, neg_neg]
  ring

/-- For antisymmetric `T`, the antisymmetric part of contorsion is exactly `-T`.

This is only the fiberwise torsion-correction identity; no connection is constructed here. -/
theorem contorsionOf_sub_swap (T : W →L[ℝ] W →L[ℝ] W)
    (hT : ∀ X Y, T X Y = -T Y X) (X Y : W) :
    contorsionOf T Y X - contorsionOf T X Y = -T X Y := by
  apply ext_inner_right ℝ
  intro Z
  rw [inner_sub_left, inner_contorsionOf, inner_contorsionOf, inner_neg_left,
    hT Y X, hT X Z, hT Z Y]
  simp only [inner_neg_left, neg_neg]
  ring

end SteklovLean.Contorsion

section AxiomCheck

/-- info: 'SteklovLean.Contorsion.contorsionVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Contorsion.contorsionVec

/-- info: 'SteklovLean.Contorsion.inner_contorsionVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Contorsion.inner_contorsionVec

/-- info: 'SteklovLean.Contorsion.contorsionOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Contorsion.contorsionOf

/-- info: 'SteklovLean.Contorsion.inner_contorsionOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Contorsion.inner_contorsionOf

/-- info: 'SteklovLean.Contorsion.contorsionOf_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Contorsion.contorsionOf_zero

/-- info: 'SteklovLean.Contorsion.inner_contorsionOf_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Contorsion.inner_contorsionOf_skew

/-- info: 'SteklovLean.Contorsion.contorsionOf_sub_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Contorsion.contorsionOf_sub_swap

end AxiomCheck
