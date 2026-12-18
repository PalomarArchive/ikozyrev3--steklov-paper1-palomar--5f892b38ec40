module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.GenuineWeakW22
public import SteklovLean.HessianTrace

@[expose] public section

/-!
# Pointwise intrinsic trace of a covariant two-tensor

This module is deliberately algebraic.  It turns a continuous bilinear form on a finite
real inner-product space into its intrinsic trace, proves independence of the orthonormal basis,
gives the exact two-dimensional diagonal formula, and proves the sharp `sqrt 2`
Hilbert--Schmidt bound.  It then specializes those statements to the intrinsic Hessian field of
`WeakW22Raw` at a single manifold point.

There are no measurability, `MemLp`, weighted-space, completion, or operator claims here.  In
particular the fibrewise choice basis is used only in a pointwise equality, never as a measurable
frame.
-/

open Bundle Manifold Set
open scoped Manifold Topology RealInnerProductSpace BigOperators

noncomputable section

namespace SteklovLean.IntrinsicHessianTrace

set_option linter.unusedSectionVars false

open SteklovLean.GenuineWeakW22
open SteklovLean.SecondOrderPre

section LinearAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V]

/-- Raise the covector index of a continuous bilinear form using the Riesz isometry. -/
def rieszEndomorphism (A : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp A

/-- The intrinsic contraction of a continuous covariant two-tensor. -/
def intrinsicTrace (A : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  LinearMap.trace ℝ V (rieszEndomorphism A).toLinearMap

/-- Intrinsic contraction is additive in the covariant two-tensor. -/
@[simp] theorem intrinsicTrace_add (A B : V →L[ℝ] V →L[ℝ] ℝ) :
    intrinsicTrace (A + B) = intrinsicTrace A + intrinsicTrace B := by
  simp [intrinsicTrace, rieszEndomorphism]

/-- Every orthonormal basis computes the intrinsic contraction by summing diagonal entries. -/
theorem intrinsicTrace_eq_sum_diagonal (A : V →L[ℝ] V →L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ V) :
    intrinsicTrace A = ∑ i, A (e i) (e i) := by
  rw [intrinsicTrace, LinearMap.trace_eq_sum_inner (rieszEndomorphism A).toLinearMap e]
  apply Finset.sum_congr rfl
  intro i _
  rw [rieszEndomorphism]
  change inner ℝ (e i) ((InnerProductSpace.toDual ℝ V).symm (A (e i))) = _
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- The diagonal contraction is independent of the chosen orthonormal basis. -/
theorem sum_diagonal_eq_sum_diagonal (A : V →L[ℝ] V →L[ℝ] ℝ)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : OrthonormalBasis ι ℝ V) (f : OrthonormalBasis κ ℝ V) :
    (∑ i, A (e i) (e i)) = ∑ j, A (f j) (f j) := by
  rw [← intrinsicTrace_eq_sum_diagonal A e, ← intrinsicTrace_eq_sum_diagonal A f]

/-- Exact dimension-two diagonal formula. -/
theorem intrinsicTrace_eq_diagonal_fin_two (A : V →L[ℝ] V →L[ℝ] ℝ)
    (e : OrthonormalBasis (Fin 2) ℝ V) :
    intrinsicTrace A = A (e 0) (e 0) + A (e 1) (e 1) := by
  rw [intrinsicTrace_eq_sum_diagonal A e, Fin.sum_univ_two]

/-- Riesz index-raising preserves the norm of every covector value. -/
theorem norm_rieszEndomorphism_apply (A : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    ‖rieszEndomorphism A v‖ = ‖A v‖ := by
  change ‖(InnerProductSpace.toDual ℝ V).symm (A v)‖ = ‖A v‖
  exact (InnerProductSpace.toDual ℝ V).symm.norm_map (A v)

/-- Squared trace is at most twice the Hilbert--Schmidt square in every orthonormal two-frame. -/
theorem intrinsicTrace_sq_le_two_mul_sum_norm_sq
    (A : V →L[ℝ] V →L[ℝ] ℝ) (e : OrthonormalBasis (Fin 2) ℝ V) :
    |intrinsicTrace A| ^ 2 ≤ 2 * ∑ i, ‖A (e i)‖ ^ 2 := by
  have h := HessianTrace.trace_sq_le_two_hilbertSchmidt e
    (rieszEndomorphism A).toLinearMap
  rw [← intrinsicTrace] at h
  calc
    |intrinsicTrace A| ^ 2 ≤ 2 * ∑ i, ‖rieszEndomorphism A (e i)‖ ^ 2 := h
    _ = 2 * ∑ i, ‖A (e i)‖ ^ 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_rieszEndomorphism_apply]

/-- Sharp surface-dimensional trace bound by the Hilbert--Schmidt density. -/
theorem abs_intrinsicTrace_le_sqrt_two_mul_sqrt_sum_norm_sq
    (A : V →L[ℝ] V →L[ℝ] ℝ) (e : OrthonormalBasis (Fin 2) ℝ V) :
    |intrinsicTrace A| ≤ Real.sqrt 2 * Real.sqrt (∑ i, ‖A (e i)‖ ^ 2) := by
  have hsq := intrinsicTrace_sq_le_two_mul_sum_norm_sq A e
  have hsum : 0 ≤ ∑ i, ‖A (e i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _))).mp
  calc
    |intrinsicTrace A| ^ 2 ≤ 2 * ∑ i, ‖A (e i)‖ ^ 2 := hsq
    _ = (Real.sqrt 2 * Real.sqrt (∑ i, ‖A (e i)‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hsum]

end LinearAlgebra

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- Pointwise intrinsic contraction of the weak Hessian tensor. -/
def weakIntrinsicHessianTrace (A : WeakW22Atlas (M := M) I)
    (u : WeakW22Raw I A) (p : M) : ℝ :=
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) :=
    FiniteDimensional.complete ℝ (TangentSpace I p)
  intrinsicTrace (u.hessian p)

/-- Any pointwise orthonormal frame reads the same intrinsic weak trace. -/
theorem weakIntrinsicHessianTrace_eq_sum_diagonal
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) (p : M)
    (e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I p)) :
    weakIntrinsicHessianTrace I A u p = ∑ i, u.hessian p (e i) (e i) := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) :=
    FiniteDimensional.complete ℝ (TangentSpace I p)
  exact intrinsicTrace_eq_sum_diagonal (u.hessian p) e

/-- Explicit two-dimensional diagonal reading. -/
theorem weakIntrinsicHessianTrace_eq_diagonal_fin_two
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) (p : M)
    (e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I p)) :
    weakIntrinsicHessianTrace I A u p =
      u.hessian p (e 0) (e 0) + u.hessian p (e 1) (e 1) := by
  rw [weakIntrinsicHessianTrace_eq_sum_diagonal I A u p e, Fin.sum_univ_two]

/-- The diagonal readings agree for any two pointwise orthonormal frames. -/
theorem weakHessian_sum_diagonal_basis_independent
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) (p : M)
    (e f : OrthonormalBasis (Fin 2) ℝ (TangentSpace I p)) :
    (∑ i, u.hessian p (e i) (e i)) = ∑ i, u.hessian p (f i) (f i) := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) :=
    FiniteDimensional.complete ℝ (TangentSpace I p)
  exact sum_diagonal_eq_sum_diagonal (u.hessian p) e f

/-- Pointwise sharp Hilbert--Schmidt estimate in any orthonormal frame. -/
theorem abs_weakIntrinsicHessianTrace_le_sqrt_two
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) (p : M)
    (e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I p)) :
    |weakIntrinsicHessianTrace I A u p| ≤
      Real.sqrt 2 * Real.sqrt (∑ i, ‖u.hessian p (e i)‖ ^ 2) := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) :=
    FiniteDimensional.complete ℝ (TangentSpace I p)
  exact abs_intrinsicTrace_le_sqrt_two_mul_sqrt_sum_norm_sq (u.hessian p) e

/-- Exact diagonal formula in the repository's pointwise choice basis.  This is only a
pointwise identity; no measurability of that basis is asserted. -/
theorem weakIntrinsicHessianTrace_eq_choice_diagonal
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : WeakW22Raw I A) (p : M) :
    weakIntrinsicHessianTrace I A u p =
      u.hessian p (pointwiseOrthonormalBasisFin2 I hE p 0)
          (pointwiseOrthonormalBasisFin2 I hE p 0) +
        u.hessian p (pointwiseOrthonormalBasisFin2 I hE p 1)
          (pointwiseOrthonormalBasisFin2 I hE p 1) :=
  weakIntrinsicHessianTrace_eq_diagonal_fin_two I A u p
    (pointwiseOrthonormalBasisFin2 I hE p)

end Manifold

end SteklovLean.IntrinsicHessianTrace

section AxiomCheck

/-- info: 'SteklovLean.IntrinsicHessianTrace.intrinsicTrace_eq_sum_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicHessianTrace.intrinsicTrace_eq_sum_diagonal

/-- info: 'SteklovLean.IntrinsicHessianTrace.intrinsicTrace_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicHessianTrace.intrinsicTrace_add

/-- info: 'SteklovLean.IntrinsicHessianTrace.sum_diagonal_eq_sum_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicHessianTrace.sum_diagonal_eq_sum_diagonal

/-- info: 'SteklovLean.IntrinsicHessianTrace.abs_intrinsicTrace_le_sqrt_two_mul_sqrt_sum_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicHessianTrace.abs_intrinsicTrace_le_sqrt_two_mul_sqrt_sum_norm_sq

/-- info: 'SteklovLean.IntrinsicHessianTrace.weakHessian_sum_diagonal_basis_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicHessianTrace.weakHessian_sum_diagonal_basis_independent

/-- info: 'SteklovLean.IntrinsicHessianTrace.abs_weakIntrinsicHessianTrace_le_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicHessianTrace.abs_weakIntrinsicHessianTrace_le_sqrt_two

end AxiomCheck
