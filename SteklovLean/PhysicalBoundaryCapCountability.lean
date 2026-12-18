module

public import SteklovLean.PhysicalBoundaryCapHausdorff
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

/-! Countability of the actual attachment, once its covering atlas is installed. -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.PhysicalBoundaryCapCountability
open PhysicalBoundaryCapPushout PhysicalBoundaryCapHausdorff
universe u
variable {B M C : Type u}
  [TopologicalSpace B] [TopologicalSpace M] [TopologicalSpace C]
  (i : C(B, M)) (j : C(B, C))

/-- The two continuous images cover the literal pushout, so Lindelöfness
passes from the original piece and caps without an open quotient assumption. -/
theorem attached_lindelof [LindelofSpace M] [LindelofSpace C] :
    LindelofSpace (attached i j) := by
  constructor
  rw [← attached_cover i j]
  exact (isLindelof_range (oldInclusion i j).continuous).union
    (isLindelof_range (capInclusion i j).continuous)

/-- A countable subcover of the installed charts yields a countable basis. -/
theorem attached_secondCountable {H : Type*} [TopologicalSpace H]
    [SecondCountableTopology H] [ChartedSpace H (attached i j)]
    [LindelofSpace M] [LindelofSpace C] : SecondCountableTopology (attached i j) := by
  letI := attached_lindelof i j
  obtain ⟨s, hsc, hcover⟩ := countable_cover_nhds
    (fun x : attached i j => chart_source_mem_nhds H x)
  exact ChartedSpace.secondCountable_of_countable_cover H hcover hsc

end SteklovLean.PhysicalBoundaryCapCountability

/-- info: 'SteklovLean.PhysicalBoundaryCapCountability.attached_secondCountable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapCountability.attached_secondCountable
