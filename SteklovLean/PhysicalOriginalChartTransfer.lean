module

public import SteklovLean.PhysicalCapInteriorEmbedding

@[expose] public section

/-! Transfer an original chart supported away from the physical boundary. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace SteklovLean.PhysicalOriginalChartTransfer
open PhysicalBoundaryCapPushout PhysicalCapInteriorEmbedding
universe u
variable {B M C : Type u} [TopologicalSpace B] [TopologicalSpace M] [TopologicalSpace C]
  (i : C(B,M)) (j : C(B,C))

/-- Every original chart lying in the old interior transfers to a chart of the
actual attachment, with exactly its original coordinate values and target. -/
theorem exists_chart {E : Type*} [TopologicalSpace E] [Nonempty E]
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (e : OpenPartialHomeomorph M E) (he : e.source ⊆ (range i)ᶜ)
    (x : M) (hx : x ∈ e.source) :
    ∃ k : OpenPartialHomeomorph (attached i j) E,
      k.source = oldInclusion i j '' e.source ∧ k.target = e.target ∧
      oldInclusion i j x ∈ k.source ∧
      ∀ y ∈ e.source, k (oldInclusion i j y) = e y := by
  let U : TopologicalSpace.Opens M := ⟨(range i)ᶜ, hi.isClosed_range.isOpen_compl⟩
  have hU : Nonempty U := ⟨⟨x,he hx⟩⟩
  let a := e.subtypeRestr hU
  let h := old_interior_isOpenEmbedding i j hi hj
  let k := a.lift_openEmbedding h
  have hs : k.source = oldInclusion i j '' e.source := by
    change (fun z : U => oldInclusion i j z.val) '' a.source = _
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩; exact ⟨y.val,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩; exact ⟨⟨y,he hy⟩,hy,rfl⟩
  have ht : k.target = e.target := by
    change (e.subtypeRestr hU).target = e.target
    simp only [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    apply inter_eq_left.mpr
    intro y hy
    exact he (e.mapsTo_symm hy)
  refine ⟨k,hs,ht,hs ▸ ⟨x,hx,rfl⟩,?_⟩
  intro y hy
  exact a.lift_openEmbedding_apply h (x := ⟨y,he hy⟩)
end SteklovLean.PhysicalOriginalChartTransfer

/-- info: 'SteklovLean.PhysicalOriginalChartTransfer.exists_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalOriginalChartTransfer.exists_chart
