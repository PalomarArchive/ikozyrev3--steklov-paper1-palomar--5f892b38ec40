module

public import SteklovLean.PhysicalBoundaryCapHausdorff
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

@[expose] public section

/-! The two interiors are actual open subspaces of the attached carrier. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace SteklovLean.PhysicalCapInteriorEmbedding
open PhysicalBoundaryCapPushout PhysicalBoundaryCapHausdorff
universe u
variable {B M C : Type u}
  [TopologicalSpace B] [TopologicalSpace M] [TopologicalSpace C]
  (i : C(B,M)) (j : C(B,C))

/-- Removing the old seam leaves exactly the complement of the entire cap piece. -/
theorem old_interior_range (hi : Function.Injective i) :
    range (fun x : {x : M // x ∉ range i} => oldInclusion i j x.val) = (range (capInclusion i j))ᶜ := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩ ⟨c, hc⟩
    obtain ⟨b, hb, _⟩ := (old_eq_cap_iff i j hi x.val c).mp hc.symm
    exact x.property ⟨b, hb⟩
  · intro hz
    have hc : z ∈ range (oldInclusion i j) ∪ range (capInclusion i j) := by
      rw [attached_cover]; trivial
    rcases hc with ⟨m, hm⟩ | hc
    · refine ⟨⟨m, ?_⟩, hm⟩
      rintro ⟨b, hb⟩
      apply hz
      refine ⟨j b, ?_⟩
      rw [← hm, ← hb, boundary_identified]
    · exact False.elim (hz hc)

/-- Removing the cap rim leaves exactly the complement of the entire old piece. -/
theorem cap_interior_range (hi : Function.Injective i) :
    range (fun x : {x : C // x ∉ range j} => capInclusion i j x.val) = (range (oldInclusion i j))ᶜ := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩ ⟨m, hm⟩
    obtain ⟨b, _, hb⟩ := (old_eq_cap_iff i j hi m x.val).mp hm
    exact x.property ⟨b, hb⟩
  · intro hz
    have hc : z ∈ range (oldInclusion i j) ∪ range (capInclusion i j) := by
      rw [attached_cover]; trivial
    rcases hc with hc | ⟨c, hc⟩
    · exact False.elim (hz hc)
    · refine ⟨⟨c, ?_⟩, hc⟩
      rintro ⟨b, hb⟩
      apply hz
      refine ⟨i b, ?_⟩
      rw [← hc, ← hb, boundary_identified]

theorem old_interior_isOpenEmbedding (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j) :
    IsOpenEmbedding (fun x : {x : M // x ∉ range i} => oldInclusion i j x.val) := by
  refine ⟨(oldInclusion_closedEmbedding i j hj).isEmbedding.comp .subtypeVal, ?_⟩
  rw [old_interior_range i j hi.injective]
  exact (capInclusion_closedEmbedding i j hi).isClosed_range.isOpen_compl

theorem cap_interior_isOpenEmbedding (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j) :
    IsOpenEmbedding (fun x : {x : C // x ∉ range j} => capInclusion i j x.val) := by
  refine ⟨(capInclusion_closedEmbedding i j hi).isEmbedding.comp .subtypeVal, ?_⟩
  rw [cap_interior_range i j hi.injective]
  exact (oldInclusion_closedEmbedding i j hj).isClosed_range.isOpen_compl

/-- The two interiors and the actual seam cover every point of the attachment. -/
theorem interiors_seam_cover (z : attached i j) :
    (∃ m : M, m ∉ range i ∧ oldInclusion i j m = z) ∨
    (∃ c : C, c ∉ range j ∧ capInclusion i j c = z) ∨
    ∃ b : B, oldInclusion i j (i b) = z := by
  classical
  have hz : z ∈ range (oldInclusion i j) ∪ range (capInclusion i j) := by
    rw [attached_cover]; trivial
  rcases hz with ⟨m, hm⟩ | ⟨c, hc⟩
  · by_cases hs : m ∈ range i
    · obtain ⟨b, rfl⟩ := hs; exact Or.inr (Or.inr ⟨b, hm⟩)
    · exact Or.inl ⟨m, hs, hm⟩
  · by_cases hs : c ∈ range j
    · obtain ⟨b, rfl⟩ := hs
      exact Or.inr (Or.inr ⟨b, (boundary_identified i j b).trans hc⟩)
    · exact Or.inr (Or.inl ⟨c, hs, hc⟩)

/-- Interior charts transfer to the actual pushout with unchanged coordinate values. -/
theorem old_chart_transfer {E : Type*} [TopologicalSpace E] [Nonempty E]
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (e : OpenPartialHomeomorph {x : M // x ∉ range i} E) :
    ∃ chart : OpenPartialHomeomorph (attached i j) E,
      chart.source = (fun x : {x : M // x ∉ range i} => oldInclusion i j x.val) '' e.source ∧
      chart.target = e.target ∧
      (∀ x : {x : M // x ∉ range i}, chart (oldInclusion i j x.val) = e x) ∧
      ∀ q, chart.symm q = oldInclusion i j (e.symm q).val := by
  let h := old_interior_isOpenEmbedding i j hi hj
  exact ⟨e.lift_openEmbedding h, rfl, rfl, fun _ => e.lift_openEmbedding_apply h, fun _ => rfl⟩

theorem cap_chart_transfer {E : Type*} [TopologicalSpace E] [Nonempty E]
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (e : OpenPartialHomeomorph {x : C // x ∉ range j} E) :
    ∃ chart : OpenPartialHomeomorph (attached i j) E,
      chart.source = (fun x : {x : C // x ∉ range j} => capInclusion i j x.val) '' e.source ∧
      chart.target = e.target ∧
      (∀ x : {x : C // x ∉ range j}, chart (capInclusion i j x.val) = e x) ∧
      ∀ q, chart.symm q = capInclusion i j (e.symm q).val := by
  let h := cap_interior_isOpenEmbedding i j hi hj
  exact ⟨e.lift_openEmbedding h, rfl, rfl, fun _ => e.lift_openEmbedding_apply h, fun _ => rfl⟩

end SteklovLean.PhysicalCapInteriorEmbedding

/-- info: 'SteklovLean.PhysicalCapInteriorEmbedding.old_chart_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapInteriorEmbedding.old_chart_transfer
/-- info: 'SteklovLean.PhysicalCapInteriorEmbedding.cap_chart_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapInteriorEmbedding.cap_chart_transfer
