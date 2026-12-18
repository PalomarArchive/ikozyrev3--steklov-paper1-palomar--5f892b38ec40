module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Matrix
open scoped BigOperators
namespace SteklovLean.DetOneQuadratic

/-- A symmetric determinant-one matrix controls the squared coordinate norm
by its trace times its quadratic form. The identity behind this is a sum of squares. -/
theorem lower (A : Matrix (Fin 2) (Fin 2) ℝ) (hs : A 1 0 = A 0 1)
    (hd : A.det = 1) (ξ : Fin 2 → ℝ) :
    ξ 0 ^ 2 + ξ 1 ^ 2 ≤ (A 0 0 + A 1 1) *
      (∑ i, ∑ j, ξ i * A i j * ξ j) := by
  simp only [det_fin_two, hs] at hd
  simp only [Fin.sum_univ_two, hs]
  have hh := congrArg (fun t : ℝ ↦ t * (ξ 0 ^ 2 + ξ 1 ^ 2)) hd
  nlinarith [sq_nonneg (A 0 0 * ξ 0 + A 0 1 * ξ 1),
    sq_nonneg (A 0 1 * ξ 0 + A 1 1 * ξ 1)]

end SteklovLean.DetOneQuadratic

/-- info: 'SteklovLean.DetOneQuadratic.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DetOneQuadratic.lower
