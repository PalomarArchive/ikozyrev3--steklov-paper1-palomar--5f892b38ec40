module

public import SteklovLean.Palomar.Paper1.Bridge.AllNormalizations

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalBoundedAsymptoticSurjectivity ConformalPhysicalInteractionMap ConformalHarmonicSelection ConformalSmoothBoundaryData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]



theorem realizes_operator_unique (L : Submodule ℝ DataSpace)
    (A B : BoundaryL2 (boundaryMeasure S) →ₗ.[ℝ] BoundaryL2 (boundaryMeasure S))
    (hA : Realizes S P (boundaryMeasure S) L A) (hB : Realizes S P (boundaryMeasure S) L B) : A = B := by
  apply LinearPMap.eq_of_eq_graph
  exact SetLike.coe_injective (hA.2.trans hB.2.symm)

end Palomar.Paper1.Bridge
