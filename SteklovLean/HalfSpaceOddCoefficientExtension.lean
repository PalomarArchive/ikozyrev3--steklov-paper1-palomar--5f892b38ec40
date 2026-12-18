module

public import SteklovLean.HalfSpaceDirichletOddExtension

@[expose] public section

/-!
# Coefficient parity for an odd Dirichlet extension

Diagonal second derivatives of an odd scalar are odd across the flat
boundary, while mixed second derivatives are even.  The coefficient matrix
must therefore be reflected with the complementary parity: diagonal entries
even and mixed entries odd.  The resulting principal contraction is exactly
the odd extension of the upper-half-plane contraction.
-/

noncomputable section

open Set
open scoped BigOperators Matrix

namespace SteklovLean.HalfSpaceOddCoefficientExtension

open HalfSpaceW22Extension HalfSpaceDirichletOddExtension

/-- Complementary parity for a coefficient multiplying an ordered second
derivative of an odd scalar. -/
def coefficientParity (i j : Fin 2) : ℝ :=
  (-1 : ℝ) ^ normalMultiplicity₂ i j

/-- Reflect a matrix coefficient from the closed upper half-plane to the
whole coordinate plane with diagonal-even and mixed-odd parity. -/
def reflectedCoefficient
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (i j : Fin 2)
    (x : CoordinatePlane) : ℝ :=
  if 0 ≤ x 0 then a i j x
  else coefficientParity i j * a i j (normalRescale 1 x)

@[simp] theorem reflectedCoefficient_of_mem_upper
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (i j : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    reflectedCoefficient a i j x = a i j x := by
  have hx0 : 0 ≤ x 0 := hx
  simp [reflectedCoefficient, hx0]

@[simp] theorem reflectedCoefficient_of_mem_lower
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (i j : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ openLowerHalfPlane) :
    reflectedCoefficient a i j x =
      coefficientParity i j * a i j (normalRescale 1 x) := by
  have hxlt : x 0 < 0 := hx
  have hx0 : ¬ 0 ≤ x 0 := not_le.mpr hxlt
  simp [reflectedCoefficient, hx0]

/-- The reflected variable principal contraction is exactly the odd
extension of its upper-half-plane value. -/
theorem sum_reflectedCoefficient_mul_oddExtendSecond
    (a h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (x : CoordinatePlane) :
    (∑ ij : Fin 2 × Fin 2,
      reflectedCoefficient a ij.1 ij.2 x *
        oddExtendSecond h ij.1 ij.2 x) =
      oddExtendValue
        (fun y ↦ ∑ ij : Fin 2 × Fin 2, a ij.1 ij.2 y * h ij.1 ij.2 y) x := by
  by_cases hx : 0 ≤ x 0
  · have hxU : x ∈ upperHalfPlane := hx
    simp only [reflectedCoefficient_of_mem_upper a _ _ hxU,
      oddExtendSecond, oddExtendValue, oddJetExtension_of_mem_upper _ _ hxU]
  · have hxL : x ∈ openLowerHalfPlane := lt_of_not_ge hx
    simp only [reflectedCoefficient_of_mem_lower a _ _ hxL,
      oddExtendSecond, oddExtendValue, oddJetExtension_of_mem_lower _ _ hxL,
      oddLowerJet]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [coefficientParity, oddCoefficient, normalMultiplicity₂,
      normalMultiplicity₁]
    ring

/-- Reflection with the correct coefficient parity preserves an entrywise
distance bound from the identity matrix. -/
theorem norm_reflectedCoefficient_sub_one_apply_le
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (x : CoordinatePlane)
    (ε : ℝ)
    (hclose : ∀ i j : Fin 2,
      ‖a i j (if 0 ≤ x 0 then x else normalRescale 1 x) -
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j‖ ≤ ε)
    (i j : Fin 2) :
    ‖reflectedCoefficient a i j x -
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j‖ ≤ ε := by
  by_cases hx : 0 ≤ x 0
  · simpa [reflectedCoefficient, hx] using hclose i j
  · have H := hclose i j
    simp only [hx, ↓reduceIte] at H
    fin_cases i <;> fin_cases j <;>
      simpa [reflectedCoefficient, coefficientParity, normalMultiplicity₂,
        normalMultiplicity₁, hx, Matrix.one_apply, Real.norm_eq_abs,
        abs_neg] using H

/-- Measurable upper coefficients retain measurability under the
diagonal-even/mixed-odd reflection. -/
theorem measurable_reflectedCoefficient
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (i j : Fin 2) :
    Measurable (reflectedCoefficient a i j) := by
  have hr : Measurable (normalRescale 1 : CoordinatePlane → CoordinatePlane) := by
    exact (HalfSpaceW22SeamClosure.normalRescaleCLM 1).continuous.measurable
  exact Measurable.piecewise measurableSet_upperHalfPlane (ha i j)
    (measurable_const.mul ((ha i j).comp hr))

end SteklovLean.HalfSpaceOddCoefficientExtension

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceOddCoefficientExtension.sum_reflectedCoefficient_mul_oddExtendSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOddCoefficientExtension.sum_reflectedCoefficient_mul_oddExtendSecond

/-- info: 'SteklovLean.HalfSpaceOddCoefficientExtension.norm_reflectedCoefficient_sub_one_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOddCoefficientExtension.norm_reflectedCoefficient_sub_one_apply_le

/-- info: 'SteklovLean.HalfSpaceOddCoefficientExtension.measurable_reflectedCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOddCoefficientExtension.measurable_reflectedCoefficient

end AxiomCheck
