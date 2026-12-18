module
public import SteklovLean.Palomar.Paper1.BridgeV2.PhysicalWeakH1
public import SteklovLean.BoundaryPhysicalWeakAtlas
public import SteklovLean.BoundarySobolevPresentationWeakAtlas
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean
open Palomar.Paper1.Bridge (boundaryModel boundaryIdentity)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

theorem presentation_isH1_iff
    (P : ConformalBoundarySobolevPresentation.Presentation I boundaryIdentity
      Palomar.Paper1.Bridge.boundaryModel_eq.symm (physicalMeasure G))
    (f : BoundaryL2 (boundaryMeasure G)) :
    P.IsH1 ((boundaryL2Equiv G).symm f) ↔ V2.IsH1 (boundaryMeasure G) f := by
  rw [isH1_iff_physical_local_weak]
  exact P.isH1_iff_local_weak_readings
    ((boundaryL2Equiv G).symm f) (boundaryZeroExtend f) (boundaryL2Equiv_symm_coe G f)
end Palomar.Paper1.BridgeV2
