module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

/-! # Trace in an unnormalized conformal frame

The conformal factor is retained explicitly. These are linear algebra identities for an
actual basis and operator, to be applied to the original covariant Hessian.
-/

noncomputable section
open Module
open scoped BigOperators RealInnerProductSpace

namespace SteklovLean.ConformalFrameTrace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem inner_eq_scaled_repr (b : Basis (Fin 2) ℝ V) (a : ℝ)
    (hb : ∀ i j, inner ℝ (b i) (b j) = if i = j then a else 0)
    (v : V) (i : Fin 2) : inner ℝ (b i) v = a * b.repr v i := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [inner_sum, real_inner_smul_right, hb]
  simp [mul_comm]

theorem scaled_trace (b : Basis (Fin 2) ℝ V) (a : ℝ)
    (hb : ∀ i j, inner ℝ (b i) (b j) = if i = j then a else 0)
    (A : V →ₗ[ℝ] V) :
    a * LinearMap.trace ℝ V A =
      inner ℝ (b 0) (A (b 0)) + inner ℝ (b 1) (A (b 1)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fin.sum_univ_two]
  rw [inner_eq_scaled_repr b a hb, inner_eq_scaled_repr b a hb]
  ring

theorem trace_zero_iff (b : Basis (Fin 2) ℝ V) {a : ℝ} (ha : a ≠ 0)
    (hb : ∀ i j, inner ℝ (b i) (b j) = if i = j then a else 0)
    (A : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V A = 0 ↔
      inner ℝ (b 0) (A (b 0)) + inner ℝ (b 1) (A (b 1)) = 0 := by
  rw [← scaled_trace b a hb A, mul_eq_zero]
  simp [ha]

end SteklovLean.ConformalFrameTrace

/-- info: 'SteklovLean.ConformalFrameTrace.inner_eq_scaled_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFrameTrace.inner_eq_scaled_repr

/-- info: 'SteklovLean.ConformalFrameTrace.scaled_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFrameTrace.scaled_trace

/-- info: 'SteklovLean.ConformalFrameTrace.trace_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFrameTrace.trace_zero_iff
