module

public import SteklovLean.SmoothHalfLineReflectionMoments
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-!
# Arbitrary finite mixed affine reflection moments

For every finite family of affine functions of the reflection node, their
product has degree no greater than the family size. Lagrange weights therefore
reproduce the product at node one. This packages all normal/tangential mixed
monomial coefficients without writing each order separately.
-/

noncomputable section
set_option autoImplicit false
open Finset Polynomial
open scoped BigOperators

namespace SteklovLean.ConformalFermiPolynomialMoments

open SmoothHalfLineReflectionMoments

theorem affine_product_moment (n k : ℕ) (hk : k ≤ n)
    (a b : Fin k → ℝ) :
    (∑ i : Fin (n + 1), weight n i *
      ∏ j : Fin k, (node n i * a j + b j)) =
      ∏ j : Fin k, (a j + b j) := by
  let p : ℝ[X] := ∏ j : Fin k, (C (a j) * X + C (b j))
  have hfactor (j : Fin k) :
      (C (a j) * X + C (b j) : ℝ[X]).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · simp
  have hpNat : p.natDegree ≤ k := by
    calc
      p.natDegree ≤ ∑ j : Fin k, (C (a j) * X + C (b j) : ℝ[X]).natDegree := by
        simpa only [p] using
          (natDegree_prod_le (s := (Finset.univ : Finset (Fin k)))
            (f := fun j => (C (a j) * X + C (b j) : ℝ[X])))
      _ ≤ ∑ _j : Fin k, (1 : ℕ) :=
        Finset.sum_le_sum (fun j _ => hfactor j)
      _ = k := by simp
  have hpn : (p.natDegree : WithBot ℕ) ≤ (k : WithBot ℕ) := by
    exact_mod_cast hpNat
  have hkn : (k : WithBot ℕ) < (n + 1 : WithBot ℕ) := by
    exact_mod_cast Nat.lt_succ_of_le hk
  have hpDeg : p.degree < (n + 1 : ℕ) :=
    (degree_le_natDegree.trans hpn).trans_lt hkn
  have h := polynomial_moment n p hpDeg
  simpa only [p, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_comm, mul_one] using h

end SteklovLean.ConformalFermiPolynomialMoments

/-- info: 'SteklovLean.ConformalFermiPolynomialMoments.affine_product_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiPolynomialMoments.affine_product_moment
