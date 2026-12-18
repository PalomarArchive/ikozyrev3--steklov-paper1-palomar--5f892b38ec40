module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section

/-!
# Bounded perturbations of densely defined operators

For real or complex Hilbert spaces, adding a bounded operator preserves the
domain and commutes with taking the unbounded adjoint. Thus a bounded symmetric
perturbation of a self-adjoint operator is self-adjoint on the exact same domain.
No inverse or smallness assumption on the perturbation is used.
-/

noncomputable section

set_option autoImplicit false

open scoped LinearPMap

namespace SteklovLean.BoundedSymmetricPerturbation

variable {𝕜 H : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The domain is unchanged as a submodule, with no closure or enlargement. -/
theorem domain_vadd (S : H →ₗ.[𝕜] H) (B : H →L[𝕜] H) :
    (B.toLinearMap +ᵥ S).domain = S.domain := rfl

/-- The bounded perturbation rule for the unbounded adjoint, with equality of domains. -/
theorem adjoint_vadd (S : H →ₗ.[𝕜] H) (hS : Dense (S.domain : Set H)) (B : H →L[𝕜] H) :
    (B.toLinearMap +ᵥ S).adjoint = B.adjoint.toLinearMap +ᵥ S.adjoint := by
  let T := B.toLinearMap +ᵥ S
  have hT : Dense (T.domain : Set H) := hS
  have hdom : T.adjoint.domain = S.adjoint.domain := by
    ext y
    constructor
    · intro hy
      apply LinearPMap.mem_adjoint_domain_of_exists
      refine ⟨T.adjoint ⟨y, hy⟩ - B.adjoint y, ?_⟩
      intro x
      rw [inner_sub_left, LinearPMap.adjoint_isFormalAdjoint hT,
        ContinuousLinearMap.adjoint_inner_left]
      change inner 𝕜 y (B (x : H) + S x) - inner 𝕜 y (B (x : H)) = inner 𝕜 y (S x)
      rw [inner_add_right, add_sub_cancel_left]
    · intro hy
      apply LinearPMap.mem_adjoint_domain_of_exists
      refine ⟨B.adjoint y + S.adjoint ⟨y, hy⟩, ?_⟩
      intro x
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
        LinearPMap.adjoint_isFormalAdjoint hS]
      change inner 𝕜 y (B (x : H)) + inner 𝕜 y (S x) = inner 𝕜 y (B (x : H) + S x)
      rw [inner_add_right]
  refine LinearPMap.ext hdom ?_
  intro y hy hy'
  change T.adjoint ⟨y, hy⟩ = B.adjoint y + S.adjoint ⟨y, hy'⟩
  apply LinearPMap.adjoint_apply_eq hT
  intro x
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    LinearPMap.adjoint_isFormalAdjoint hS]
  change inner 𝕜 y (B (x : H)) + inner 𝕜 y (S x) = inner 𝕜 y (B (x : H) + S x)
  rw [inner_add_right]

/-- Bounded symmetric perturbations preserve self-adjointness on the original domain. -/
theorem isSelfAdjoint_vadd (S : H →ₗ.[𝕜] H) (hS : IsSelfAdjoint S)
    (B : H →L[𝕜] H) (hB : IsSelfAdjoint B) : IsSelfAdjoint (B.toLinearMap +ᵥ S) := by
  rw [LinearPMap.isSelfAdjoint_def, adjoint_vadd S hS.dense_domain B,
    hB.adjoint_eq, LinearPMap.isSelfAdjoint_def.mp hS]

end SteklovLean.BoundedSymmetricPerturbation

namespace SteklovLean.BoundedSymmetricPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A bounded perturbation changes a real lower form bound by at most its norm. -/
theorem form_bdd_below_vadd (S : H →ₗ.[ℝ] H) (B : H →L[ℝ] H) {C : ℝ}
    (hS : ∀ x : S.domain, -C * ‖(x : H)‖ ^ 2 ≤ inner ℝ (S x) (x : H)) :
    ∀ x : (B.toLinearMap +ᵥ S).domain,
      -(C + ‖B‖) * ‖(x : H)‖ ^ 2 ≤ inner ℝ ((B.toLinearMap +ᵥ S) x) (x : H) := by
  intro x
  have hb : |inner ℝ (B (x : H)) (x : H)| ≤ ‖B‖ * ‖(x : H)‖ ^ 2 := calc
    _ ≤ ‖B (x : H)‖ * ‖(x : H)‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖B‖ * ‖(x : H)‖) * ‖(x : H)‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring
  have hl := (abs_le.mp hb).1
  rw [LinearPMap.vadd_apply, inner_add_left]
  change -(C + ‖B‖) * ‖(x : H)‖ ^ 2 ≤
    inner ℝ (B (x : H)) (x : H) + inner ℝ (S x) (x : H)
  nlinarith [hS x]

end SteklovLean.BoundedSymmetricPerturbation

/-- info: 'SteklovLean.BoundedSymmetricPerturbation.adjoint_vadd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundedSymmetricPerturbation.adjoint_vadd

/-- info: 'SteklovLean.BoundedSymmetricPerturbation.isSelfAdjoint_vadd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundedSymmetricPerturbation.isSelfAdjoint_vadd
