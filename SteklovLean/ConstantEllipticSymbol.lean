module

public import SteklovLean.DetOneQuadratic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Comparison of frozen elliptic symbols with the Bessel H2 weight -/

noncomputable section

open scoped BigOperators

namespace SteklovLean.ConstantEllipticSymbol

/-- A positive quadratic symbol with ellipticity constant `C` controls the Bessel weight. -/
theorem bessel_weight_le {r q C : ℝ} (hC : 1 ≤ C) (hq : r ≤ C * q) :
    1 + r ≤ C * (1 + q) := by
  nlinarith

/-- Squared form used by the weighted-measure realization of Fourier H2. -/
theorem bessel_weight_sq_le {r q C : ℝ} (hr : 0 ≤ r) (hq0 : 0 ≤ q)
    (hC : 1 ≤ C) (hq : r ≤ C * q) :
    (1 + r) ^ 2 ≤ C ^ 2 * (1 + q) ^ 2 := by
  have h := bessel_weight_le hC hq
  have hleft : 0 ≤ 1 + r := by positivity
  have hright : 0 ≤ C * (1 + q) :=
    mul_nonneg (hC.trans' zero_le_one) (by positivity)
  nlinarith [mul_self_le_mul_self hleft h]

/-- The inverse frozen symbol multiplier, after multiplication by the Bessel weight, has
pointwise norm at most the ellipticity constant. -/
theorem bessel_div_frozen_le {r q C : ℝ} (hr : 0 ≤ r) (hq0 : 0 ≤ q)
    (hC : 1 ≤ C) (hq : r ≤ C * q) :
    |(1 + r) / (1 + q)| ≤ C := by
  have hd : 0 < 1 + q := by positivity
  rw [abs_of_nonneg (div_nonneg (by positivity) hd.le), div_le_iff₀ hd]
  exact bessel_weight_le hC hq

/-- For a symmetric determinant-one two-dimensional matrix, its trace is an explicit frozen
ellipticity constant. -/
theorem det_one_bessel_weight_le (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hs : A 1 0 = A 0 1) (hd : A.det = 1)
    (htrace : 1 ≤ A 0 0 + A 1 1) (ξ : Fin 2 → ℝ) :
    1 + (ξ 0 ^ 2 + ξ 1 ^ 2) ≤
      (A 0 0 + A 1 1) * (1 + ∑ i, ∑ j, ξ i * A i j * ξ j) := by
  exact bessel_weight_le htrace
    (DetOneQuadratic.lower A hs hd ξ)

end SteklovLean.ConstantEllipticSymbol

section AxiomCheck

/-- info: 'SteklovLean.ConstantEllipticSymbol.bessel_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConstantEllipticSymbol.bessel_weight_le

/-- info: 'SteklovLean.ConstantEllipticSymbol.bessel_weight_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConstantEllipticSymbol.bessel_weight_sq_le

/-- info: 'SteklovLean.ConstantEllipticSymbol.bessel_div_frozen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConstantEllipticSymbol.bessel_div_frozen_le

/-- info: 'SteklovLean.ConstantEllipticSymbol.det_one_bessel_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConstantEllipticSymbol.det_one_bessel_weight_le

end AxiomCheck
