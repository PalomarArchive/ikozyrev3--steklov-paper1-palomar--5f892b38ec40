module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace SteklovLean.LocalAECountableCover
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]

/-- Local AE assertions on neighbourhoods of every point of a set combine
into one AE assertion on that set. Countability comes from the topology;
neither the predicate nor the set is assumed measurable. -/
theorem on_set (μ : Measure X) (S : Set X) (P : X → Prop)
    (H : ∀ x ∈ S, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ᵐ y ∂μ.restrict (S ∩ V), P y) :
    ∀ᵐ y ∂μ.restrict S, P y := by
  classical
  choose V hV hxV hP using H
  obtain ⟨t, ht, hcover⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover'
    V (fun x hx ↦ (hV x hx).mem_nhds (hxV x hx))
  have he : (⋃ x ∈ t, S ∩ V x x.property) = S := by
    apply Subset.antisymm
    · exact iUnion₂_subset fun x hx ↦ inter_subset_left
    · intro y hy
      obtain ⟨x, hx, hyV⟩ := mem_iUnion₂.mp (hcover hy)
      exact mem_iUnion₂.mpr ⟨x, hx, hy, hyV⟩
  have ha := (ae_restrict_biUnion_iff (μ := μ) (fun x : S ↦ S ∩ V x x.property) ht P).mpr
    (fun x _ ↦ hP x x.property)
  rwa [he] at ha

end SteklovLean.LocalAECountableCover

/-- info: 'SteklovLean.LocalAECountableCover.on_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalAECountableCover.on_set
