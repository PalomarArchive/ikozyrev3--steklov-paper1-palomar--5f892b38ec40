module

public import SteklovLean.LinearEmbeddedPMap

@[expose] public section

/-! # A classical Robin identity identifies the self-adjoint closure -/
noncomputable section
set_option autoImplicit false
open Function Set
open scoped LinearPMap
namespace SteklovLean.RobinSmoothClosureComparison
variable {B H : Type*} [AddCommGroup B] [Module ℝ B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι A : B →ₗ[ℝ] H) (hi : Injective ι) (K : H →L[ℝ] H) (hinj : Injective K)
  (hresp : ∀ b, K (A b + ι b) = ι b)

include hresp

theorem mem_domain (b : B) : ι b ∈ (CompactResolverOperator.shiftedInverse K).domain := by
  rw [← hresp b]
  exact CompactResolverOperator.mem_shiftedInverse_domain K _

include hinj

theorem action (b : B) :
    CompactResolverOperator.shiftedInverse K ⟨ι b, mem_domain ι A K hresp b⟩ = A b := by
  have heq : (⟨ι b, mem_domain ι A K hresp b⟩ : (CompactResolverOperator.shiftedInverse K).domain) =
      CompactResolverOperator.resolverValue K (A b + ι b) := Subtype.ext (hresp b).symm
  rw [heq, CompactResolverOperator.shiftedInverse_apply_resolver K hinj, hresp b]
  abel

/-- No unbounded action or domain inclusion is assumed: both follow from
injectivity and the classical Robin identity. -/
theorem extends_smooth : LinearEmbeddedPMap.operator ι A hi ≤ CompactResolverOperator.shiftedInverse K := by
  rw [LinearEmbeddedPMap.eq_domRestrict ι A hi _ (mem_domain ι A K hresp)
    (action ι A K hinj hresp)]
  exact LinearPMap.domRestrict_le

/-- The response agrees with any already proved self-adjoint smooth closure. -/
theorem eq_closure (hc : IsCompactOperator K) (hs : IsSelfAdjoint K) (hd : DenseRange K)
    (S : H →ₗ.[ℝ] H) (hS : IsSelfAdjoint S)
    (hclose : (LinearEmbeddedPMap.operator ι A hi).IsClosable ∧
      (LinearEmbeddedPMap.operator ι A hi).closure = S) :
    CompactResolverOperator.shiftedInverse K = S :=
  LinearEmbeddedPMap.unique_selfAdjoint_extension _ S _ hclose.1 hclose.2 hS
    (CompactResolverOperator.shiftedInverse_isSelfAdjoint K hc hs hinj hd)
    (extends_smooth ι A hi K hinj hresp)

end SteklovLean.RobinSmoothClosureComparison

/-- info: 'SteklovLean.RobinSmoothClosureComparison.eq_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinSmoothClosureComparison.eq_closure
