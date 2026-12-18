module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

/-!
# A two-dimensional Hilbert--Schmidt trace bound

The pointwise linear-algebra estimate needed when a two-dimensional Hessian is
contracted to its trace.  This is intentionally independent of manifold or
connection infrastructure.
-/

open scoped BigOperators RealInnerProductSpace

namespace SteklovLean.HessianTrace

/-- On a real two-dimensional inner-product space, the square of the trace is at most twice the
Hilbert--Schmidt sum computed in any orthonormal basis. -/
theorem trace_sq_le_two_hilbertSchmidt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin 2) ℝ E) (A : E →ₗ[ℝ] E) :
    |A.trace ℝ E| ^ 2 ≤ 2 * ∑ i, ‖A (b i)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner A b]
  have hsum : |∑ i, inner ℝ (b i) (A (b i))| ≤ ∑ i, ‖A (b i)‖ := by
    calc
      |∑ i, inner ℝ (b i) (A (b i))| ≤ ∑ i, |inner ℝ (b i) (A (b i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ‖A (b i)‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [b.norm_eq_one] using abs_real_inner_le_norm (b i) (A (b i))
  calc
    |∑ i, inner ℝ (b i) (A (b i))| ^ 2 ≤ (∑ i, ‖A (b i)‖) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hsum
    _ ≤ 2 * ∑ i, ‖A (b i)‖ ^ 2 := by
      simp only [Fin.sum_univ_two]
      nlinarith [sq_nonneg (‖A (b 0)‖ - ‖A (b 1)‖)]

/-- The operator norm is bounded by the Hilbert--Schmidt density read in an orthonormal
two-frame.  This is a pointwise finite-dimensional inequality only; it does not provide any
measurability or Sobolev regularity for a field of operators. -/
theorem opNorm_le_sqrt_sum_norm_sq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (A : E →L[ℝ] F) :
    ‖A‖ ≤ Real.sqrt (∑ i, ‖A (b i)‖ ^ 2) := by
  let C : ℝ := Real.sqrt (∑ i, ‖A (b i)‖ ^ 2)
  refine A.opNorm_le_bound (Real.sqrt_nonneg _) ?_
  intro x
  have hrepr : (∑ i, inner ℝ (b i) x • b i) = x := by
    simpa using b.sum_repr' x
  calc
    ‖A x‖ = ‖A (∑ i, inner ℝ (b i) x • b i)‖ := by rw [hrepr]
    _ = ‖(∑ i, A (inner ℝ (b i) x • b i))‖ := by rw [map_sum]
    _ ≤ ∑ i, ‖A (inner ℝ (b i) x • b i)‖ :=
      norm_sum_le _ _
    _ = ∑ i, |inner ℝ (b i) x| * ‖A (b i)‖ := by
      simp [map_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑ i, (inner ℝ (b i) x) ^ 2) *
        Real.sqrt (∑ i, ‖A (b i)‖ ^ 2) := by
      simpa [abs_sq] using
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i : Fin 2 ↦ |inner ℝ (b i) x|) (fun i ↦ ‖A (b i)‖))
    _ = C * ‖x‖ := by
      dsimp [C]
      rw [b.sum_sq_inner_right]
      rw [Real.sqrt_sq (norm_nonneg x)]
      ring

end SteklovLean.HessianTrace

section AxiomCheck

/-- info: 'SteklovLean.HessianTrace.trace_sq_le_two_hilbertSchmidt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HessianTrace.trace_sq_le_two_hilbertSchmidt

/-- info: 'SteklovLean.HessianTrace.opNorm_le_sqrt_sum_norm_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HessianTrace.opNorm_le_sqrt_sum_norm_sq

end AxiomCheck
