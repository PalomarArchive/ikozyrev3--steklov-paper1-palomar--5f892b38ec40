module

public import SteklovLean.HalfSpaceW22Extension
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Reflection coefficients of arbitrary finite order

For every `n`, this module constructs `n + 1` positive normal rescalings and
coefficients whose reflected normal jets agree with the upper jet through
order `n`.  This is the algebraic input for a finite-order Sobolev extension
of a half-space weak jet.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace SteklovLean.HalfSpaceFiniteReflectionCoefficients

set_option autoImplicit false

/-- The `l`-th positive rescaling.  Its normal derivative multiplier is the
distinct node `-(l+1)`. -/
def scale (n : ℕ) (l : Fin (n + 1)) : ℝ := ((l : ℝ) + 1)⁻¹

/-- Normal derivative multiplier associated with `scale`. -/
def node (n : ℕ) (l : Fin (n + 1)) : ℝ := -((l : ℝ) + 1)

theorem scale_pos (n : ℕ) (l : Fin (n + 1)) : 0 < scale n l := by
  apply inv_pos.mpr
  positivity

theorem neg_scale_inv (n : ℕ) (l : Fin (n + 1)) :
    -(scale n l)⁻¹ = node n l := by
  simp only [scale, node, inv_inv]

theorem node_injective (n : ℕ) : Function.Injective (node n) := by
  intro i j hij
  apply Fin.ext
  simp only [node, neg_inj] at hij
  have hcast : (i : ℝ) = (j : ℝ) := by linarith
  exact_mod_cast hcast

/-- Transposed Vandermonde matrix: rows are derivative orders and columns are
reflection scales. -/
def momentMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (vandermonde (node n))ᵀ

theorem det_momentMatrix_ne_zero (n : ℕ) : (momentMatrix n).det ≠ 0 := by
  rw [momentMatrix, det_transpose]
  exact det_vandermonde_ne_zero_iff.mpr (node_injective n)

theorem isUnit_det_momentMatrix (n : ℕ) : IsUnit (momentMatrix n).det := by
  exact isUnit_iff_ne_zero.mpr (det_momentMatrix_ne_zero n)

/-- The unique coefficient vector matching all normal jets through order
`n`. -/
def coefficient (n : ℕ) : Fin (n + 1) → ℝ :=
  (momentMatrix n)⁻¹ *ᵥ (fun _ ↦ 1)

/-- Exact moment identity responsible for cancellation of every seam term up
to the requested finite order. -/
theorem coefficient_moment (n : ℕ) (m : Fin (n + 1)) :
    ∑ l : Fin (n + 1), coefficient n l * (node n l) ^ (m : ℕ) = 1 := by
  have hmul : momentMatrix n * (momentMatrix n)⁻¹ = 1 :=
    mul_nonsing_inv _ (isUnit_det_momentMatrix n)
  have hv := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦
    A *ᵥ (fun _ ↦ 1)) hmul
  have hm := congrFun hv m
  rw [← mulVec_mulVec, one_mulVec] at hm
  simpa only [coefficient, momentMatrix, transpose_apply, vandermonde_apply,
    mulVec, dotProduct, mul_comm] using hm

theorem coefficient_moment_of_le (n m : ℕ) (hm : m ≤ n) :
    ∑ l : Fin (n + 1), coefficient n l * (node n l) ^ m = 1 := by
  let k : Fin (n + 1) := ⟨m, by omega⟩
  simpa only [k] using coefficient_moment n k

end SteklovLean.HalfSpaceFiniteReflectionCoefficients

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceFiniteReflectionCoefficients.coefficient_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteReflectionCoefficients.coefficient_moment

end AxiomCheck
