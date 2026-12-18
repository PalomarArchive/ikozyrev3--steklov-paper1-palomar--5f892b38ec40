module

public import SteklovLean.ConjugateMetricMatrix
public import SteklovLean.WholePlaneWeakW22LinearTransport

@[expose] public section

/-!
# Principal contraction under the frozen boundary normalizer

The triangular boundary normalizer acts on the coefficient matrix and on
both Hessian indices in inverse ways.  Their contraction therefore recovers
the original principal expression, up to the positive scalar used to make
the frozen matrix equal to the identity.
-/

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace SteklovLean.BoundaryNormalizedPrincipalTransport

open ConjugateMetricMatrix WholePlaneWeakW22LinearTransport
open HalfSpaceW22Extension

/-- Exact algebraic invariance of the ordered four-slot contraction under
the boundary normalization.  No symmetry of either matrix or Hessian array
is needed. -/
theorem boundaryNormalized_contract_transformed
    (A₀ A : Matrix (Fin 2) (Fin 2) ℝ) (h00 : A₀ 0 0 ≠ 0)
    (h : Fin 2 → Fin 2 → ℝ) :
    let L := (boundaryNormalizerLinearEquiv A₀ h00).toContinuousLinearEquiv
    (∑ ij : Fin 2 × Fin 2,
      boundaryNormalizedMatrix A₀ A ij.1 ij.2 *
        transformedSecondValue L h ij.1 ij.2) =
      (A₀ 0 0)⁻¹ * ∑ kl : Fin 2 × Fin 2, A kl.1 kl.2 * h kl.1 kl.2 := by
  dsimp [transformedSecondValue, inverseCoeff, boundaryNormalizedMatrix]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [boundaryNormalizerLinearEquiv, boundaryNormalizer, conjugateRows,
    Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two]
  field_simp
  ring

end SteklovLean.BoundaryNormalizedPrincipalTransport

/-- info: 'SteklovLean.BoundaryNormalizedPrincipalTransport.boundaryNormalized_contract_transformed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryNormalizedPrincipalTransport.boundaryNormalized_contract_transformed
