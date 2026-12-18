module
public import SteklovLean.Palomar.Paper1.BridgeV2.AllNormalizations
public import SteklovLean.Palomar.Paper1.BridgeV2.CoordinateSpaces
public import SteklovLean.IsometricSteklovSpectralTransport
public import SteklovLean.HigherCodimensionPhysicalCoordinateCriterion
import all Mathlib.Basic.Real.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalPhysicalInteractionMap ConformalHarmonicSelection
open ConformalSmoothBoundaryData HigherCodimensionAdmissibleCoordinates HigherCodimensionCoordinateTransversality
open ConformalPhysicalLagrangianNormalization
open Palomar.Paper1.Bridge (conjugatePartial_graph)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L n : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ) (S : V2.Exterior G n)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
def coordinateValueMap (a : nativeDirections G order S) : libraryHilbert G :=
  boundaryValueMap order (analyticGeometry G) (coordinate (surfaceC2Immersion S) order (analyticGeometry G) a)

theorem coordinateValueMap_trace (a : nativeDirections G order S) :
    Trace (boundaryMeasure G) (fun p ↦ inner ℝ a.val (S.position p))
      (libraryL2Equiv G (coordinateValueMap G order S a)) := by
  have h := libraryL2Equiv_toL2 G (boundaryTrace order (endRadii G) (endCharts G)
    (nativeMetric G.metric) (coordinate (surfaceC2Immersion S) order (analyticGeometry G) a))
  filter_upwards [h] with p hp
  exact hp.trans (congrFun (linearCoordinate_eq G S a.val) p)

theorem boundary_compatible_iff
    (D : CorrectedModes order (analyticGeometry G))
    (B : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order) (hB : B.IsSymmetric)
    (horder : ∀ j, 1 ≤ order j) :
    V2.Compatible G order (boundaryMeasure G) S (boundaryOperator G order D B hB).S ↔
      coordinateDataSpace G order S ≤ publicNormalization G order D B := by
  change V2.Compatible G order (boundaryMeasure G) S (boundaryOperator G order D B hB).S ↔
    HigherCodimensionCoordinateNormalization.EuclideanCoordinateDataSpace
      (surfaceC2Immersion S) order (analyticGeometry G) ≤
        ConformalLagrangianDictionary.normalization (euclideanInteractionMap order (analyticGeometry G) D) B
  rw [← HigherCodimensionPhysicalCoordinateCriterion.coordinates_eigen_neg_one_iff_compatible
    (surfaceC2Immersion S) (surfaceExteriorFBMS S) order (analyticGeometry G)
    (nativeMetricOne_eq_pullback S) horder D B hB]
  constructor
  · intro h a
    obtain ⟨f,hf,hdom,he⟩ := h a.val (by rw [X_eq_native];exact a.property)
    have heq : libraryL2Equiv G (coordinateValueMap G order S a) = f := by
      apply Lp.ext
      filter_upwards [coordinateValueMap_trace G order S a,hf] with p hp hpf
      exact hp.trans hpf.symm
    have hm : libraryL2Equiv G (coordinateValueMap G order S a) ∈
        (boundaryOperator G order D B hB).eigenspace (-1) := by
      rw [heq]
      exact ⟨hdom,by simpa using he⟩
    exact (IsometricSteklovSpectralTransport.eigenspace_mem_iff (libraryL2Equiv G)
      (libraryOperator G order D B hB) (boundaryOperator G order D B hB)
      (conjugatePartial_graph _ _) (-1) _).mp hm
  · intro h a ha
    have ha' : a ∈ nativeDirections G order S := by rwa [X_eq_native] at ha
    let a' : nativeDirections G order S := ⟨a,ha'⟩
    have hm := (IsometricSteklovSpectralTransport.eigenspace_mem_iff (libraryL2Equiv G)
      (libraryOperator G order D B hB) (boundaryOperator G order D B hB)
      (conjugatePartial_graph _ _) (-1) _).mpr (h a')
    exact ⟨libraryL2Equiv G (coordinateValueMap G order S a'),
      coordinateValueMap_trace G order S a',hm.1,by simpa only [coordinateValueMap,neg_one_smul] using hm.2⟩
end Palomar.Paper1.BridgeV2
