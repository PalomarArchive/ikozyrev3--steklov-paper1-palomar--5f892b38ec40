module

public import SteklovLean.ProductCollarH32PoissonLift
public import SteklovLean.GeometricCompactCollarDecomposition

@[expose] public section

/-!
# Principal symbol of the product-collar Poisson lift

The collar lift uses the decay rate `sqrt (1+n²)`.  This file identifies its
outward boundary derivative with the elliptic symbol `⟨n⟩` used by the
compact-collar decomposition, splits it into the leading symbol `|n|` and a
bounded order-zero remainder, and records the exact order-zero interior
residual of the flat Laplacian.
-/

noncomputable section

namespace SteklovLean.ProductCollarPoissonPrincipalSymbol

open BoundaryCircle GeometricCompactCollarDecomposition

/-- The decay rate of the constructed Poisson lift is literally the elliptic
boundary symbol used in the principal/remainder decomposition. -/
theorem poissonRate_eq_jbrk (n : ℤ) : poissonRate n = jbrk n := rfl

/-- The outward derivative at the boundary has multiplier `⟨n⟩`.  The
collar coordinate points inward, hence the minus sign. -/
theorem neg_deriv_poissonMode_zero (n : ℤ) (b : ℂ) :
    -deriv (poissonMode n b) 0 = (jbrk n : ℂ) * b := by
  rw [poissonMode_deriv]
  change -((-poissonRate n : ℝ) • poissonMode n b 0) = _
  rw [poissonMode_zero, poissonRate_eq_jbrk]
  simp only [Complex.real_smul, Complex.ofReal_neg, neg_mul, neg_neg]

/-- The boundary conormal of the lift is the leading `|n|` symbol minus the
bounded remainder `|n|-⟨n⟩`. -/
theorem neg_deriv_poissonMode_zero_principal_remainder (n : ℤ) (b : ℂ) :
    -deriv (poissonMode n b) 0 =
      (absN n : ℂ) * b - (remSym n : ℂ) * b := by
  rw [neg_deriv_poissonMode_zero, remSym]
  push_cast
  ring

/-- The `sqrt (1+n²)` profile solves the flat harmonic mode equation up to
the zeroth-order residual `u` itself.  This is the cancellation that lets the
global correction be estimated from `H¹` boundary data. -/
theorem poissonMode_flatLaplacian_residual (n : ℤ) (b : ℂ) (t : ℝ) :
    deriv (deriv (poissonMode n b)) t -
        ((n : ℝ) ^ 2 : ℝ) • poissonMode n b t =
      poissonMode n b t := by
  rw [poissonMode_second_deriv, poissonRate_sq]
  module

/-- The order-zero remainder symbol in the boundary derivative has absolute
value at most one. -/
theorem abs_poissonRate_sub_absN_le_one (n : ℤ) :
    |poissonRate n - absN n| ≤ 1 := by
  rw [poissonRate_eq_jbrk, abs_of_nonneg (sub_nonneg.mpr (absN_le_jbrk n))]
  have h := remSym_bound n
  rw [one_mul, Real.rpow_zero, remSym] at h
  nlinarith [sq_nonneg (jbrk n - absN n)]

end SteklovLean.ProductCollarPoissonPrincipalSymbol

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarPoissonPrincipalSymbol.neg_deriv_poissonMode_zero_principal_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonPrincipalSymbol.neg_deriv_poissonMode_zero_principal_remainder

/-- info: 'SteklovLean.ProductCollarPoissonPrincipalSymbol.poissonMode_flatLaplacian_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonPrincipalSymbol.poissonMode_flatLaplacian_residual

end AxiomCheck
