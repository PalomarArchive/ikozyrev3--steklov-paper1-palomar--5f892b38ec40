module

public import SteklovLean.Palomar.Paper1.Bridge.Normalization

@[expose] public section

/-! The physical measure on M is transported to the actual boundary subtype. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

def physicalMeasure : Measure M :=
  ConformalBoundaryMeasure.measure (surfaceMetricOne S) S.boundary_compact

def boundaryMeasure : Measure (Boundary (M := M)) :=
  (physicalMeasure S).comap Subtype.val

instance physicalMeasure_finite : IsFiniteMeasure (physicalMeasure S) :=
  ConformalBoundaryMeasure.measure_finite _ _

instance boundaryMeasure_finite : IsFiniteMeasure (boundaryMeasure S) :=
  MeasureTheory.IsFiniteMeasure_comap _

theorem boundary_inclusion_measurableEmbedding :
    MeasurableEmbedding (Subtype.val : Boundary (M := M) → M) :=
  (I.isClosed_boundary (M := M) (n := ∞) (by simp)).isClosedEmbedding_subtypeVal.measurableEmbedding

theorem map_boundaryMeasure :
    Measure.map (Subtype.val : Boundary (M := M) → M) (boundaryMeasure S) = physicalMeasure S := by
  rw [boundaryMeasure, (boundary_inclusion_measurableEmbedding (M := M)).map_comap]
  simp only [Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem
    (ConformalBoundaryMeasure.ae_mem_boundary (surfaceMetricOne S) S.boundary_compact)

theorem boundaryMeasure_apply (s : Set (Boundary (M := M))) :
    boundaryMeasure S s = physicalMeasure S (Subtype.val '' s) :=
  (boundary_inclusion_measurableEmbedding (M := M)).comap_apply _ _

end Palomar.Paper1.Bridge
