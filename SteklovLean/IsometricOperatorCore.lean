module

public import SteklovLean.IsometricRobinTransport

@[expose] public section

/-! # Graph cores under exact isometric intertwining -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Function Set
open scoped LinearPMap
namespace SteklovLean.IsometricOperatorCore
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Enlarging a core inside the same operator domain preserves the core. -/
theorem mono (S : H →ₗ.[ℝ] H) (hclosed : S.IsClosed)
    {P Q : Submodule ℝ H} (hP : S.HasCore P) (hPQ : P ≤ Q) (hQ : Q ≤ S.domain) :
    S.HasCore Q := by
  refine ⟨hQ, le_antisymm ?_ ?_⟩
  · have h := hclosed.isClosable.closure_mono (show S.domRestrict Q ≤ S from LinearPMap.domRestrict_le)
    have heq : S.closure = S := LinearPMap.eq_of_eq_graph
      (hclosed.isClosable.graph_closure_eq_closure_graph.symm.trans
        hclosed.submodule_topologicalClosure_eq)
    exact h.trans heq.le
  · apply hP.closure_eq.symm.le.trans
    apply (hclosed.isClosable.leIsClosable
      (show S.domRestrict Q ≤ S from LinearPMap.domRestrict_le)).closure_mono
    refine ⟨inf_le_inf_right _ hPQ, ?_⟩
    intro x y hxy
    exact congrArg (fun z : S.domain ↦ S z) (Subtype.ext hxy)

/-- A surjective isometry carrying the full domain and action carries every
core to a core; the topology used is the actual graph topology. -/
theorem transport (U : H ≃ₗᵢ[ℝ] G) (S : H →ₗ.[ℝ] H) (T : G →ₗ.[ℝ] G)
    (hS : S.IsClosed) (hT : T.IsClosed)
    (hdom : ∀ x, U x ∈ T.domain ↔ x ∈ S.domain)
    (hact : ∀ x : S.domain, T ⟨U (x : H), (hdom _).mpr x.property⟩ = U (S x))
    (P : Submodule ℝ H) (hP : S.HasCore P) :
    T.HasCore (P.map U.toLinearEquiv.toLinearMap) := by
  let V := U.toContinuousLinearEquiv.prodCongr U.toContinuousLinearEquiv
  let Q := P.map U.toLinearEquiv.toLinearMap
  have hQ : Q ≤ T.domain := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hdom x).mpr (hP.le_domain hx)
  have hg : (T.graph : Set (G × G)) = V '' (S.graph : Set (H × H)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, hTy⟩ := (LinearPMap.mem_graph_iff _).mp hz
      let x : S.domain := ⟨U.symm (y : G), (hdom _).mp (by simpa using y.property)⟩
      refine ⟨((x : H), S x), (LinearPMap.mem_graph_iff _).mpr ⟨x, rfl, rfl⟩, ?_⟩
      apply Prod.ext
      · exact (U.apply_symm_apply (y : G)).trans hy
      · change U (S x) = z.2
        rw [← hact x]
        have heq : (⟨U (x : H), (hdom _).mpr x.property⟩ : T.domain) = y :=
          Subtype.ext (U.apply_symm_apply _)
        rw [heq, hTy]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hSx⟩ := (LinearPMap.mem_graph_iff _).mp hz
      refine (LinearPMap.mem_graph_iff _).mpr
        ⟨⟨U (x : H), (hdom _).mpr x.property⟩, congrArg U hx, ?_⟩
      exact (hact x).trans (congrArg U hSx)
  have hgr : ((T.domRestrict Q).graph : Set (G × G)) =
      V '' ((S.domRestrict P).graph : Set (H × H)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, hTy⟩ := (LinearPMap.mem_graph_iff _).mp hz
      obtain ⟨a, ha, hay⟩ := y.property.1
      let x : (S.domRestrict P).domain := ⟨a, ha, hP.le_domain ha⟩
      refine ⟨((x : H), S.domRestrict P x),
        (LinearPMap.mem_graph_iff _).mpr ⟨x, rfl, rfl⟩, ?_⟩
      apply Prod.ext
      · exact hay.trans hy
      · change U (S ⟨a, hP.le_domain ha⟩) = z.2
        rw [← hact ⟨a, hP.le_domain ha⟩]
        have heq : (⟨U a, (hdom _).mpr (hP.le_domain ha)⟩ : T.domain) =
            ⟨(y : G), y.property.2⟩ := Subtype.ext hay
        rw [heq]
        exact hTy
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hSx⟩ := (LinearPMap.mem_graph_iff _).mp hz
      refine (LinearPMap.mem_graph_iff _).mpr
        ⟨⟨U (x : H), ⟨(x : H), x.property.1, rfl⟩, (hdom _).mpr x.property.2⟩,
          congrArg U hx, ?_⟩
      exact (hact ⟨(x : H), x.property.2⟩).trans (congrArg U hSx)
  have hsclos := hS.isClosable.leIsClosable (show S.domRestrict P ≤ S from LinearPMap.domRestrict_le)
  have hsgraph : closure ((S.domRestrict P).graph : Set (H × H)) =
      (S.graph : Set (H × H)) := by
    have hh := hsclos.graph_closure_eq_closure_graph
    rw [hP.closure_eq] at hh
    exact congrArg (fun A : Submodule ℝ (H × H) ↦ (A : Set (H × H))) hh
  have htgraph : (T.domRestrict Q).graph.topologicalClosure = T.graph := by
    apply SetLike.ext'
    change closure ((T.domRestrict Q).graph : Set (G × G)) = _
    rw [hgr]
    calc
      _ = V '' closure ((S.domRestrict P).graph : Set (H × H)) :=
        (V.toHomeomorph.image_closure _).symm
      _ = _ := by rw [hsgraph, ← hg]
  have htclos : (T.domRestrict Q).IsClosable := ⟨T, htgraph⟩
  exact ⟨hQ, LinearPMap.eq_of_eq_graph
    (htclos.graph_closure_eq_closure_graph.symm.trans htgraph)⟩

end SteklovLean.IsometricOperatorCore

/-- info: 'SteklovLean.IsometricOperatorCore.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricOperatorCore.transport
