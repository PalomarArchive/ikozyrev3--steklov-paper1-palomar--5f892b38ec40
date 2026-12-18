module

public import SteklovLean.LinearEmbeddedPMap

@[expose] public section

/-! # Physical graph closures under a genuine surjective isometry

Intertwining independently specified smooth data embeddings and actions gives
exact graph transport, and hence transport of closures and full domains.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Function Set
open scoped LinearPMap
namespace SteklovLean.IsometricOperatorGraphTransport
variable {B C H G : Type*}
  [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The independently defined smooth partial operator has exactly its
parametrized graph, without a topology on its smooth-data carrier. -/
theorem embedded_graph (ι A : B →ₗ[ℝ] H) (hi : Injective ι) :
    ((LinearEmbeddedPMap.operator ι A hi).graph : Set (H × H)) =
      Set.range (fun b => (ι b, A b)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,hAx⟩ := (LinearPMap.mem_graph_iff _).mp hz
    obtain ⟨b,hb⟩ := x.property
    refine ⟨b,Prod.ext (hb.trans hx) ?_⟩
    have he : (⟨ι b, by exact ⟨b,rfl⟩⟩ : (LinearEmbeddedPMap.operator ι A hi).domain) = x :=
      Subtype.ext hb
    exact (LinearEmbeddedPMap.apply_emb ι A hi b (show ι b ∈ LinearMap.range ι from ⟨b,rfl⟩)).symm.trans
      ((congrArg (LinearEmbeddedPMap.operator ι A hi) he).trans hAx)
  · rintro ⟨b,rfl⟩
    exact (LinearPMap.mem_graph_iff _).mpr
      ⟨⟨ι b,⟨b,rfl⟩⟩,rfl,LinearEmbeddedPMap.apply_emb ι A hi b _⟩

/-- Exact intertwining of all smooth data identifies the whole smooth graph. -/
theorem embedded_graph_transport (U : H ≃ₗᵢ[ℝ] G) (V : B ≃ₗ[ℝ] C)
    (ι A : B →ₗ[ℝ] H) (j D : C →ₗ[ℝ] G) (hi : Injective ι) (hj : Injective j)
    (hι : ∀ b, U (ι b) = j (V b)) (hA : ∀ b, U (A b) = D (V b)) :
    ((LinearEmbeddedPMap.operator j D hj).graph : Set (G × G)) =
      (U.toContinuousLinearEquiv.prodCongr U.toContinuousLinearEquiv) ''
        ((LinearEmbeddedPMap.operator ι A hi).graph : Set (H × H)) := by
  rw [embedded_graph, embedded_graph]
  ext z
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨(ι (V.symm c), A (V.symm c)),⟨V.symm c,rfl⟩,?_⟩
    exact Prod.ext ((hι _).trans (congrArg j (V.apply_symm_apply c)))
      ((hA _).trans (congrArg D (V.apply_symm_apply c)))
  · rintro ⟨x,⟨b,rfl⟩,rfl⟩
    exact ⟨V b,(Prod.ext (hι b) (hA b)).symm⟩

/-- Closure commutes with the genuine graph homeomorphism. -/
theorem closure_graph_transport (U : H ≃ₗᵢ[ℝ] G) (S : H →ₗ.[ℝ] H) (T : G →ₗ.[ℝ] G)
    (hS : S.IsClosable) (hT : T.IsClosable)
    (hg : (T.graph : Set (G × G)) =
      (U.toContinuousLinearEquiv.prodCongr U.toContinuousLinearEquiv) '' (S.graph : Set (H × H))) :
    (T.closure.graph : Set (G × G)) =
      (U.toContinuousLinearEquiv.prodCongr U.toContinuousLinearEquiv) ''
        (S.closure.graph : Set (H × H)) := by
  have hs := congrArg (fun P : Submodule ℝ (H × H) => (P : Set (H × H)))
    hS.graph_closure_eq_closure_graph
  have ht := congrArg (fun P : Submodule ℝ (G × G) => (P : Set (G × G)))
    hT.graph_closure_eq_closure_graph
  change closure (S.graph : Set (H × H)) = (S.closure.graph : Set (H × H)) at hs
  change closure (T.graph : Set (G × G)) = (T.closure.graph : Set (G × G)) at ht
  rw [← ht,hg,← hs]
  exact (U.toContinuousLinearEquiv.prodCongr U.toContinuousLinearEquiv).toHomeomorph.image_closure _ |>.symm

/-- Exact graph transport gives equality of the full unbounded domains. -/
theorem domain_iff (U : H ≃ₗᵢ[ℝ] G) (S : H →ₗ.[ℝ] H) (T : G →ₗ.[ℝ] G)
    (hg : (T.graph : Set (G × G)) =
      (U.toContinuousLinearEquiv.prodCongr U.toContinuousLinearEquiv) '' (S.graph : Set (H × H)))
    (x : H) : U x ∈ T.domain ↔ x ∈ S.domain := by
  constructor
  · intro hx
    have hh : (U x,T ⟨U x,hx⟩) ∈ T.graph := T.mem_graph ⟨U x,hx⟩
    change _ ∈ (T.graph : Set (G × G)) at hh
    rw [hg] at hh
    obtain ⟨z,hz,he⟩ := hh
    have he1 : z.1 = x := U.injective (congrArg Prod.fst he)
    obtain ⟨a,ha,_⟩ := (LinearPMap.mem_graph_iff _).mp hz
    exact ha.trans he1 ▸ a.property
  · intro hx
    have hh : (U x,U (S ⟨x,hx⟩)) ∈ T.graph := by
      change _ ∈ (T.graph : Set (G × G))
      rw [hg]
      exact ⟨(x,S ⟨x,hx⟩), S.mem_graph ⟨x,hx⟩,rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph hh

/-- Exact action on every vector of the unbounded domain follows from graphs. -/
theorem action (U : H ≃ₗᵢ[ℝ] G) (S : H →ₗ.[ℝ] H) (T : G →ₗ.[ℝ] G)
    (hg : (T.graph : Set (G × G)) =
      (U.toContinuousLinearEquiv.prodCongr U.toContinuousLinearEquiv) '' (S.graph : Set (H × H)))
    (x : S.domain) :
    T ⟨U (x : H),(domain_iff U S T hg _).mpr x.property⟩ = U (S x) := by
  have hh : (U (x : H),U (S x)) ∈ T.graph := by
    change _ ∈ (T.graph : Set (G × G))
    rw [hg]
    exact ⟨((x : H),S x),S.mem_graph x,rfl⟩
  exact T.mem_graph_snd_inj (T.mem_graph ⟨U (x : H),(domain_iff U S T hg _).mpr x.property⟩) hh rfl

end SteklovLean.IsometricOperatorGraphTransport

/-- info: 'SteklovLean.IsometricOperatorGraphTransport.embedded_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricOperatorGraphTransport.embedded_graph

/-- info: 'SteklovLean.IsometricOperatorGraphTransport.embedded_graph_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricOperatorGraphTransport.embedded_graph_transport

/-- info: 'SteklovLean.IsometricOperatorGraphTransport.closure_graph_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricOperatorGraphTransport.closure_graph_transport

/-- info: 'SteklovLean.IsometricOperatorGraphTransport.domain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricOperatorGraphTransport.domain_iff

/-- info: 'SteklovLean.IsometricOperatorGraphTransport.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricOperatorGraphTransport.action
