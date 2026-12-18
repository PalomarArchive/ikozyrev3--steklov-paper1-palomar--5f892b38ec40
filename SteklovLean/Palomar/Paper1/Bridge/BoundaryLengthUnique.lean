module

public import SteklovLean.Palomar.Paper1.Bridge.CanonicalBoundaryCharts

@[expose] public section

/-! B5.15: regular charts cover the boundary, so the public length condition is unique. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

theorem isLength_eq_boundaryMeasure (ν : Measure (Boundary (M := M))) (hν : IsLength S ν) :
    ν = boundaryMeasure S := by
  obtain ⟨r, hr, hcover⟩ := (HereditarilyLindelofSpace.isLindelof
    (univ : Set (Boundary (M := M)))).elim_countable_subcover
      (fun c : boundaryModel.boundary M ↦ (canonicalBoundaryChart c).target)
      (fun c ↦ (canonicalBoundaryChart c).open_target)
      (fun q _ ↦ by
        obtain ⟨c, hc⟩ := canonicalBoundaryChart_cover q
        exact mem_iUnion.mpr ⟨c, hc⟩)
  apply Measure.ext_of_biUnion_eq_univ hr (eq_univ_of_univ_subset hcover)
  intro c hc
  exact (hν (canonicalBoundaryChart c) (canonicalBoundaryChart_smooth S c)
    (canonicalBoundaryChart_regular S c)).trans
      ((boundaryMeasure_isLength S) (canonicalBoundaryChart c)
        (canonicalBoundaryChart_smooth S c) (canonicalBoundaryChart_regular S c)).symm

theorem boundary_length_unique (ν ν' : Measure (Boundary (M := M)))
    (hν : IsLength S ν) (hν' : IsLength S ν') : ν = ν' :=
  (isLength_eq_boundaryMeasure S ν hν).trans (isLength_eq_boundaryMeasure S ν' hν').symm

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.boundary_length_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.boundary_length_unique
