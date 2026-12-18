module
public import SteklovLean.Palomar.Paper1.BridgeV2.Ends
public import SteklovLean.ConformalBoundaryMeasure
@[expose] public section
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L)

include G in
theorem boundary_compact : IsCompact (I.boundary M) :=
  G.core_compact.of_isClosed_subset (I.isClosed_boundary (n := ∞) (by simp)) G.boundary_core

variable
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

def physicalMeasure : Measure M :=
  ConformalBoundaryMeasure.measure (nativeMetricOne G.metric) (boundary_compact G)

def boundaryMeasure : Measure (Boundary (M := M)) :=
  (physicalMeasure G).comap Subtype.val

instance physicalMeasure_finite : IsFiniteMeasure (physicalMeasure G) :=
  ConformalBoundaryMeasure.measure_finite _ _

instance boundaryMeasure_finite : IsFiniteMeasure (boundaryMeasure G) :=
  MeasureTheory.IsFiniteMeasure_comap _

theorem boundary_inclusion_measurableEmbedding :
    MeasurableEmbedding (Subtype.val : Boundary (M := M) → M) :=
  (I.isClosed_boundary (M := M) (n := ∞) (by simp)).isClosedEmbedding_subtypeVal.measurableEmbedding

theorem map_boundaryMeasure :
    Measure.map (Subtype.val : Boundary (M := M) → M) (boundaryMeasure G) = physicalMeasure G := by
  rw [boundaryMeasure, (boundary_inclusion_measurableEmbedding (M := M)).map_comap]
  simp only [Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem
    (ConformalBoundaryMeasure.ae_mem_boundary (nativeMetricOne G.metric) (boundary_compact G))

theorem boundaryMeasure_apply (s : Set (Boundary (M := M))) :
    boundaryMeasure G s = physicalMeasure G (Subtype.val '' s) :=
  (boundary_inclusion_measurableEmbedding (M := M)).comap_apply _ _

end Palomar.Paper1.BridgeV2
