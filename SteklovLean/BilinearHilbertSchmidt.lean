module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace SteklovLean.BilinearHilbertSchmidt

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]

/-- A real continuous bilinear form represented by its Riesz operator. -/
def rieszOperator (B : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E :=
  InnerProductSpace.continuousLinearMapOfBilin B

@[simp]
theorem inner_rieszOperator (B : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) :
    inner ℝ (rieszOperator B x) y = B x y := by
  exact InnerProductSpace.toDual_symm_apply

/-- The squared Frobenius sum of a real bilinear form is independent of the chosen finite
orthonormal basis. -/
theorem sum_sq_apply_eq_trace (B : E →L[ℝ] E →L[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ E) :
    (∑ i, ∑ j, B (b i) (b j) ^ 2) =
      ((rieszOperator B).adjoint.comp (rieszOperator B)).toLinearMap.trace ℝ E := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    (∑ j, B (b i) (b j) ^ 2) =
        ∑ j, inner ℝ (rieszOperator B (b i)) (b j) ^ 2 := by
      simp_rw [inner_rieszOperator]
    _ = ‖rieszOperator B (b i)‖ ^ 2 := b.sum_sq_inner_left _
    _ = inner ℝ (b i)
        (((rieszOperator B).adjoint.comp (rieszOperator B)) (b i)) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]

/-- Basis-independent form of the preceding identity, allowing different finite index types. -/
theorem sum_sq_apply_eq_sum_sq_apply (B : E →L[ℝ] E →L[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E) :
    (∑ i, ∑ j, B (b i) (b j) ^ 2) = ∑ i, ∑ j, B (c i) (c j) ^ 2 := by
  rw [sum_sq_apply_eq_trace B b, sum_sq_apply_eq_trace B c]

end SteklovLean.BilinearHilbertSchmidt

section AxiomCheck

/-- info: 'SteklovLean.BilinearHilbertSchmidt.sum_sq_apply_eq_sum_sq_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BilinearHilbertSchmidt.sum_sq_apply_eq_sum_sq_apply

end AxiomCheck
