module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.EndDecay
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

/-!
# The one-end six-dimensional asymptotic-data model

**Scope, before any declaration.**  This file formalizes the finite-dimensional algebra in the
paper's displayed formula at `paper:380-420`: the one-end coefficient space, the exact sign and
coefficient order of `omega`, its symplecticity, and its dimension.  It is a MODEL result.  It does
not prove that a harmonic function on the paper's surface has the expansion in `paper:341-350`,
does not construct `Paper1AnalyticInput.q`, and does not prove that the cut-flux limit defining
`omega` equals this formula.  Those are the geometric/Fourier and exhaustion bridges still owed by
Gate B.

The representation is deliberately not the paper's printed six-tuple order.  Its first triple is
the growing/extraction data `(b0, a1, at1)` and its second is the conjugate data `(a0, c1, ct1)`.
This makes

`omega(u,v) = 2*pi*(g_u dot d_v - d_u dot g_v)`.

Expanding it gives exactly

`2*pi*((A0*b0-a0*B0) + (C1*a1-c1*A1) + (Ct1*at1-ct1*At1))`.

Putting all three literal printed pairs in one uniform order would give the zero-mode term the
wrong sign.  Reversing the two dot products would negate the whole form and break the paper's
normalization identity `L_V(u)_i = omega(u,x_i)`.
-/

open LinearMap (BilinForm)
open Matrix
open Module (finrank)

noncomputable section

namespace SteklovLean.EndAsymptoticData

/-- The paper's six coefficients on one end, grouped as growing and conjugate triples.

LIMITATION: this is the concrete coefficient model `R^3 x R^3`, not a quotient of harmonic
function spaces and not the image of a constructed asymptotic-data map. -/
abbrev OneEndData := (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- Insert coefficients in the paper's printed order
`(a0,b0,a1,c1,at1,ct1)` into the sign-safe grouped representation.

LIMITATION: this constructor records six supplied numbers; it does not extract them from a
function. -/
def ofPaperCoeffs (a₀ b₀ a₁ c₁ at₁ ct₁ : ℝ) : OneEndData :=
  (![b₀, a₁, at₁], ![a₀, c₁, ct₁])

/-- The exact algebraic form displayed in `paper:390-393`.

LIMITATION: the paper additionally proves that this formula is the limit of geometric cut fluxes.
That analytic limit statement is not asserted here. -/
def omega : BilinForm ℝ OneEndData :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ 2 * Real.pi * (dotProduct u.1 v.2 - dotProduct u.2 v.1))
    (by intros; simp [add_dotProduct]; ring)
    (by intros; simp [smul_dotProduct]; ring)
    (by intros; simp [dotProduct_add]; ring)
    (by intros; simp [dotProduct_smul]; ring)

/-- Evaluation of the model form in grouped coordinates.

LIMITATION: this is an algebraic evaluation, not the geometric cut-flux limit. -/
@[simp] theorem omega_apply (u v : OneEndData) :
    omega u v = 2 * Real.pi * (dotProduct u.1 v.2 - dotProduct u.2 v.1) := rfl

/-- **Exact paper-order sign check.**  Lowercase coefficients belong to `u`, uppercase
coefficients to `v`; the right side is `paper:390-393` term for term.

LIMITATION: the coefficients are inputs to `ofPaperCoeffs`; their harmonic extraction and the
flux-error estimate are not consequences of this theorem. -/
theorem omega_ofPaperCoeffs
    (a₀ b₀ a₁ c₁ at₁ ct₁ A₀ B₀ A₁ C₁ At₁ Ct₁ : ℝ) :
    omega (ofPaperCoeffs a₀ b₀ a₁ c₁ at₁ ct₁)
        (ofPaperCoeffs A₀ B₀ A₁ C₁ At₁ Ct₁) =
      2 * Real.pi *
        ((A₀ * b₀ - a₀ * B₀) + (C₁ * a₁ - c₁ * A₁) +
          (Ct₁ * at₁ - ct₁ * At₁)) := by
  simp [omega_apply, ofPaperCoeffs, dotProduct, Fin.sum_univ_succ]
  ring

/-- The exact model form is alternating.

LIMITATION: this proves a property of the displayed coefficient form, not existence of asymptotic
data for geometric harmonic functions. -/
theorem omega_isAlt : omega.IsAlt := by
  intro u
  rw [omega_apply, dotProduct_comm u.1 u.2]
  ring

/-- The exact model form separates its left argument.

LIMITATION: the test vectors are concrete coefficient vectors, not harmonic functions realizing
those data on the paper's surface. -/
theorem omega_separatingLeft : omega.SeparatingLeft := by
  intro u hu
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hg0 : dotProduct u.1 u.1 = 0 := by
    have h := hu (0, u.1)
    rw [omega_apply] at h
    simp only [dotProduct_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hpi
  have hd0 : dotProduct u.2 u.2 = 0 := by
    have h := hu (u.2, 0)
    rw [omega_apply] at h
    simp only [dotProduct_zero, zero_sub] at h
    have : -(2 * Real.pi) * dotProduct u.2 u.2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hpi)
  exact Prod.ext (dotProduct_self_eq_zero.mp hg0) (dotProduct_self_eq_zero.mp hd0)

/-- The exact model form is nondegenerate.

LIMITATION: this is finite-dimensional coefficient algebra; it does not show that the geometric
data map has a nondegenerate flux pairing. -/
theorem omega_nondegenerate : omega.Nondegenerate :=
  omega_isAlt.isRefl.nondegenerate_iff_separatingLeft.mpr omega_separatingLeft

/-- The one-end coefficient model with the paper's exact form is symplectic.

LIMITATION: this supplies a concrete MODEL candidate for interface field 7 only after choosing
`OneEndData`; it does not construct interface field 5, `q`. -/
theorem omega_isSymplectic : IsSymplectic omega := ⟨omega_isAlt, omega_nondegenerate⟩

/-- The concrete one-end coefficient model has real dimension six.

LIMITATION: this is the one-end algebraic count.  It does not prove that the quotient of harmonic
spaces in the paper is isomorphic to this model. -/
theorem finrank_oneEndData : finrank ℝ OneEndData = 6 := by
  rw [Module.finrank_prod, Module.finrank_pi]
  norm_num

/-- A compiled nonzero pairing of the zero-mode growing and conjugate basis data.

LIMITATION: these are coefficient vectors, not claimed realizations by harmonic functions. -/
theorem omega_zero_mode_pair :
    omega (ofPaperCoeffs 0 1 0 0 0 0) (ofPaperCoeffs 1 0 0 0 0 0) = 2 * Real.pi := by
  rw [omega_ofPaperCoeffs]
  ring

/-- The preceding model pairing is genuinely nonzero.

LIMITATION: non-vacuity of the coefficient model is not non-vacuity of the geometric hypothesis
package. -/
theorem omega_zero_mode_pair_ne_zero :
    omega (ofPaperCoeffs 0 1 0 0 0 0) (ofPaperCoeffs 1 0 0 0 0 0) ≠ 0 := by
  rw [omega_zero_mode_pair]
  exact mul_ne_zero two_ne_zero Real.pi_ne_zero

end SteklovLean.EndAsymptoticData

section AxiomCheck
/-- info: 'SteklovLean.EndAsymptoticData.OneEndData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndAsymptoticData.OneEndData
/-- info: 'SteklovLean.EndAsymptoticData.ofPaperCoeffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndAsymptoticData.ofPaperCoeffs
/-- info: 'SteklovLean.EndAsymptoticData.omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndAsymptoticData.omega
/-- info: 'SteklovLean.EndAsymptoticData.omega_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndAsymptoticData.omega_apply
/-- info: 'SteklovLean.EndAsymptoticData.omega_ofPaperCoeffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndAsymptoticData.omega_ofPaperCoeffs
/-- info: 'SteklovLean.EndAsymptoticData.omega_isAlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndAsymptoticData.omega_isAlt
/-- info: 'SteklovLean.EndAsymptoticData.omega_separatingLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndAsymptoticData.omega_separatingLeft
/-- info: 'SteklovLean.EndAsymptoticData.omega_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndAsymptoticData.omega_nondegenerate
/-- info: 'SteklovLean.EndAsymptoticData.omega_isSymplectic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndAsymptoticData.omega_isSymplectic
/-- info: 'SteklovLean.EndAsymptoticData.finrank_oneEndData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndAsymptoticData.finrank_oneEndData
/-- info: 'SteklovLean.EndAsymptoticData.omega_zero_mode_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndAsymptoticData.omega_zero_mode_pair
/-- info: 'SteklovLean.EndAsymptoticData.omega_zero_mode_pair_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndAsymptoticData.omega_zero_mode_pair_ne_zero
end AxiomCheck
