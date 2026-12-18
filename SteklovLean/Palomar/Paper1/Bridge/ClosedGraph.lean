module

public import SteklovLean.Palomar.Paper1.Bridge.SmoothGraph
public import SteklovLean.Palomar.Paper1.Bridge.OperatorConjugation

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
  (D : CorrectedModes (fun _ : Unit ↦ 1) (punctureGeometry S P)) (M₀ : Coeff →ₗ[ℝ] Coeff)

  (hM : M₀.IsSymmetric)

abbrev boundaryOperator := conjugateSteklov (libraryL2Equiv S P) (libraryOperator S P D M₀ hM)

theorem library_closure_eq : (librarySmoothOperator S P D M₀).IsClosable ∧
    (librarySmoothOperator S P D M₀).closure = (libraryOperator S P D M₀ hM).S :=
  ConformalPhysicalSpectralRealization.closure_eq
    (fun _ : Unit ↦ P.chart) (fun _ ↦ P.radius) (punctureGeometry S P).standing
    (punctureGeometry S P).chart_smooth (punctureGeometry S P).chart_inverse_smooth
    (punctureGeometry S P).metric (punctureGeometry S P).factor (punctureGeometry S P).conformal
    (punctureGeometry S P).factor_smooth S.component_boundary (punctureGeometry S P).factor_pos
    (boundaryCompact (punctureGeometry S P)) D (libraryParameter M₀) (libraryParameter_symmetric M₀ hM)

theorem boundaryOperator_realizes :
    Realizes S P (boundaryMeasure S) (publicNormalization S P D M₀) (boundaryOperator S P D M₀ hM).S := by
  refine ⟨unique_normalized_extension S P D M₀, ?_⟩
  change ((conjugatePartial (libraryL2Equiv S P) (libraryOperator S P D M₀ hM).S).graph : Set (BoundaryL2 (boundaryMeasure S) × BoundaryL2 (boundaryMeasure S))) = _
  rw [conjugatePartial_graph, smoothGraph_eq_transport]
  obtain ⟨hc, he⟩ := library_closure_eq S P D M₀ hM
  rw [← he]
  have hg := congrArg (fun Q : Submodule ℝ (libraryHilbert S P × libraryHilbert S P) ↦ (Q : Set (libraryHilbert S P × libraryHilbert S P)))
    hc.graph_closure_eq_closure_graph
  change closure ((librarySmoothOperator S P D M₀).graph : Set (libraryHilbert S P × libraryHilbert S P)) =
    ((librarySmoothOperator S P D M₀).closure.graph : Set (libraryHilbert S P × libraryHilbert S P)) at hg
  rw [← hg]
  exact ((libraryL2Equiv S P).toContinuousLinearEquiv.prodCongr
    (libraryL2Equiv S P).toContinuousLinearEquiv).toHomeomorph.image_closure _

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.boundaryOperator_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.boundaryOperator_realizes
