module

public import SteklovLean.CompactResolverOperator

@[expose] public section

/-! # Closing a linearly embedded smooth operator

No topology or boundedness of the smooth data carrier is required.
-/
noncomputable section
set_option autoImplicit false
open Function Set
open scoped LinearPMap
namespace SteklovLean.LinearEmbeddedPMap
variable {B H : Type*} [AddCommGroup B] [Module ℝ B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The operator specified independently by its data embedding and action. -/
def operator (ι A : B →ₗ[ℝ] H) (hi : Injective ι) : H →ₗ.[ℝ] H where
  domain := LinearMap.range ι
  toFun := A.comp (LinearEquiv.ofInjective ι hi).symm.toLinearMap

theorem apply_emb (ι A : B →ₗ[ℝ] H) (hi : Injective ι) (b : B)
    (hb : ι b ∈ (operator ι A hi).domain) :
    operator ι A hi ⟨ι b, hb⟩ = A b := by
  have h : (LinearEquiv.ofInjective ι hi).symm ⟨ι b, hb⟩ = b :=
    hi (LinearEquiv.ofInjective_symm_apply ι ⟨ι b, hb⟩)
  exact congrArg A h

/-- Equality on actual embedded inputs identifies the restriction exactly. -/
theorem eq_domRestrict (ι A : B →ₗ[ℝ] H) (hi : Injective ι)
    (S : H →ₗ.[ℝ] H) (hm : ∀ b, ι b ∈ S.domain)
    (ha : ∀ b, S ⟨ι b, hm b⟩ = A b) :
    operator ι A hi = S.domRestrict (LinearMap.range ι) := by
  apply LinearPMap.ext
  · apply le_antisymm
    · rintro x ⟨b, rfl⟩
      exact ⟨⟨b, rfl⟩, hm b⟩
    · exact inf_le_left
  · intro x hx hs
    obtain ⟨b, rfl⟩ := hx
    exact (apply_emb ι A hi b _).trans (ha b).symm

/-- The independently specified smooth operator closes to the supplied
closed realization whenever its embedded data are a core. -/
theorem closure_eq (ι A : B →ₗ[ℝ] H) (hi : Injective ι)
    (S : H →ₗ.[ℝ] H) (hc : S.IsClosed)
    (hm : ∀ b, ι b ∈ S.domain) (ha : ∀ b, S ⟨ι b, hm b⟩ = A b)
    (hcore : S.HasCore (LinearMap.range ι)) :
    (operator ι A hi).IsClosable ∧ (operator ι A hi).closure = S := by
  rw [eq_domRestrict ι A hi S hm ha]
  exact ⟨hc.isClosable.leIsClosable LinearPMap.domRestrict_le, hcore.closure_eq⟩

/-- A self-adjoint closure is the unique self-adjoint extension. -/
theorem unique_selfAdjoint_extension (A S T : H →ₗ.[ℝ] H)
    (hA : A.IsClosable) (hclosure : A.closure = S)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (hAT : A ≤ T) : T = S := by
  have hSleT : S ≤ T := by
    have h := hT.isClosed.isClosable.closure_mono hAT
    have hTc : T.closure = T := LinearPMap.eq_of_eq_graph
      (hT.isClosed.isClosable.graph_closure_eq_closure_graph.symm.trans
        hT.isClosed.submodule_topologicalClosure_eq)
    rwa [hclosure, hTc] at h
  have hTf : T.IsFormalAdjoint T := by
    have h := T.adjoint_isFormalAdjoint hT.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hT] at h
  have hST : S.IsFormalAdjoint T := by
    intro x y
    have hx : S x = T ⟨(x : H), hSleT.1 x.property⟩ := hSleT.2 rfl
    rw [hx]
    exact hTf _ y
  have hrev := hST.le_adjoint hS.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hS] at hrev
  exact le_antisymm hrev hSleT

end SteklovLean.LinearEmbeddedPMap

/-- info: 'SteklovLean.LinearEmbeddedPMap.closure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LinearEmbeddedPMap.closure_eq

/-- info: 'SteklovLean.LinearEmbeddedPMap.unique_selfAdjoint_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LinearEmbeddedPMap.unique_selfAdjoint_extension
