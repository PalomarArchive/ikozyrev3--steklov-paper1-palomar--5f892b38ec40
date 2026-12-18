module
public import SteklovLean.Palomar.Paper1.BridgeV2.SmoothGraph
public import SteklovLean.Palomar.Paper1.Bridge.SpectralDictionary
public import SteklovLean.Palomar.Paper1.Bridge.OperatorConjugation
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open Palomar.Paper1.Bridge (conjugateSteklov conjugatePartial conjugatePartial_graph spectral_of_steklov identity_halfSpace_model)
open SteklovLean ConformalBoundedAsymptoticSurjectivity ConformalPhysicalInteractionMap ConformalHarmonicSelection ConformalSmoothBoundaryData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (D : CorrectedModes order (analyticGeometry G)) (M₀ : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order)

  (hM : M₀.IsSymmetric)
  (horder : ∀ j, 1 ≤ order j)

abbrev boundaryOperator := conjugateSteklov (libraryL2Equiv G) (libraryOperator G order D M₀ hM)

theorem library_closure_eq : (librarySmoothOperator G order D M₀).IsClosable ∧
    (librarySmoothOperator G order D M₀).closure = (libraryOperator G order D M₀ hM).S :=
  ConformalPhysicalSpectralRealization.closure_eq
    (endCharts G) (endRadii G) (analyticGeometry G).standing
    (analyticGeometry G).chart_smooth (analyticGeometry G).chart_inverse_smooth
    (analyticGeometry G).metric (analyticGeometry G).factor (analyticGeometry G).conformal
    (analyticGeometry G).factor_smooth G.component_boundary (analyticGeometry G).factor_pos
    (boundaryCompact (analyticGeometry G)) D M₀ hM

include horder in
theorem boundaryOperator_realizes :
    V2.Realizes G order (boundaryMeasure G) (publicNormalization G order D M₀) (boundaryOperator G order D M₀ hM).S := by
  refine ⟨unique_matrix_extension G order D M₀ horder, ?_⟩
  change ((conjugatePartial (libraryL2Equiv G) (libraryOperator G order D M₀ hM).S).graph : Set (BoundaryL2 (boundaryMeasure G) × BoundaryL2 (boundaryMeasure G))) = _
  rw [conjugatePartial_graph, smoothGraph_eq_transport G order D M₀ horder]
  obtain ⟨hc, he⟩ := library_closure_eq G order D M₀ hM
  rw [← he]
  have hg := congrArg (fun Q : Submodule ℝ (libraryHilbert G × libraryHilbert G) ↦ (Q : Set (libraryHilbert G × libraryHilbert G)))
    hc.graph_closure_eq_closure_graph
  change closure ((librarySmoothOperator G order D M₀).graph : Set (libraryHilbert G × libraryHilbert G)) =
    ((librarySmoothOperator G order D M₀).closure.graph : Set (libraryHilbert G × libraryHilbert G)) at hg
  rw [← hg]
  exact ((libraryL2Equiv G).toContinuousLinearEquiv.prodCongr
    (libraryL2Equiv G).toContinuousLinearEquiv).toHomeomorph.image_closure _

end Palomar.Paper1.BridgeV2

