module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# The Gram determinant transforms by the square of the change of basis

A Riemannian density is the expression `√det g` read in a chart.  It is a density
— rather than merely a function — precisely because the Gram determinant of the
metric transforms by the *square* of the Jacobian of the change of coordinates,
so that `√det g` transforms by its absolute value and cancels the Jacobian
appearing in the change-of-variables formula.

This file proves that transformation law at the level of linear algebra, where it
belongs, together with the two consequences that make a density well defined: the
determinant is unchanged under a change of basis of determinant `±1`, and its
vanishing is basis-independent.

Mathlib has the congruence law `BilinForm.toMatrix_mul_basis_toMatrix` for the
matrix itself, but not its determinant form.

## Main results

* `LinearMap.BilinForm.det_toMatrix_basis_change`: the Gram determinant picks up
  the square of the determinant of the change of basis.
* `LinearMap.BilinForm.det_toMatrix_eq_of_det_eq_one`: hence it is invariant
  under unimodular changes of basis — for a metric read in two orthonormal
  frames, the two Gram determinants agree.
* `LinearMap.BilinForm.det_toMatrix_ne_zero_congr`: non-degeneracy of the Gram
  determinant does not depend on the basis.
-/

open Matrix Module

namespace LinearMap.BilinForm

variable {R M n : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
  [Fintype n] [DecidableEq n]

/-- **The transformation law of the Gram determinant.**  Changing basis multiplies
it by the square of the determinant of the transition matrix.

This squaring is the whole reason `√det g` is a density: it transforms by
`|det J|`, which is exactly what the change-of-variables formula produces. -/
theorem det_toMatrix_basis_change (b c : Module.Basis n R M) (B : _root_.LinearMap.BilinForm R M) :
    (_root_.LinearMap.BilinForm.toMatrix c B).det
      = (b.toMatrix c).det ^ 2 * (_root_.LinearMap.BilinForm.toMatrix b B).det := by
  rw [← _root_.LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c B, det_mul, det_mul,
    det_transpose]
  ring

/-- A change of basis of determinant `1` leaves the Gram determinant unchanged. -/
theorem det_toMatrix_eq_of_det_eq_one {b c : Module.Basis n R M}
    (B : _root_.LinearMap.BilinForm R M) (h : (b.toMatrix c).det = 1) :
    (_root_.LinearMap.BilinForm.toMatrix c B).det
      = (_root_.LinearMap.BilinForm.toMatrix b B).det := by
  rw [det_toMatrix_basis_change b c B, h, one_pow, one_mul]

/-- A change of basis of determinant `-1` also leaves it unchanged: only the square
of the transition determinant enters.  Together with the previous lemma this says
that the Gram determinant of a metric is the same in every orthonormal frame,
which is what lets `√det g` be defined pointwise. -/
theorem det_toMatrix_eq_of_det_eq_neg_one {b c : Module.Basis n R M}
    (B : _root_.LinearMap.BilinForm R M) (h : (b.toMatrix c).det = -1) :
    (_root_.LinearMap.BilinForm.toMatrix c B).det
      = (_root_.LinearMap.BilinForm.toMatrix b B).det := by
  rw [det_toMatrix_basis_change b c B, h, neg_one_sq, one_mul]

/-- Whether the Gram determinant vanishes does not depend on the basis. -/
theorem det_toMatrix_ne_zero_congr [IsDomain R] (b c : Module.Basis n R M)
    (B : _root_.LinearMap.BilinForm R M) :
    (_root_.LinearMap.BilinForm.toMatrix c B).det ≠ 0
      ↔ (_root_.LinearMap.BilinForm.toMatrix b B).det ≠ 0 := by
  have h1 : (b.toMatrix c).det * (c.toMatrix b).det = 1 := by
    rw [← det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, det_one]
  have hbc : (b.toMatrix c).det ≠ 0 := left_ne_zero_of_mul_eq_one h1
  rw [det_toMatrix_basis_change b c B]
  simp [hbc]

end LinearMap.BilinForm

section AxiomCheck
/-- info: 'LinearMap.BilinForm.det_toMatrix_basis_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearMap.BilinForm.det_toMatrix_basis_change
/-- info: 'LinearMap.BilinForm.det_toMatrix_eq_of_det_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearMap.BilinForm.det_toMatrix_eq_of_det_eq_one
/-- info: 'LinearMap.BilinForm.det_toMatrix_eq_of_det_eq_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearMap.BilinForm.det_toMatrix_eq_of_det_eq_neg_one
/-- info: 'LinearMap.BilinForm.det_toMatrix_ne_zero_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearMap.BilinForm.det_toMatrix_ne_zero_congr
end AxiomCheck
