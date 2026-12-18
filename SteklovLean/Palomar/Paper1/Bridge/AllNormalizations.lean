module

public import SteklovLean.Palomar.Paper1.Bridge.BoundarySpectral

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


theorem exists_realizes_spectral (L : Submodule ℝ DataSpace) (hL : Normalization S P L) :
    ∃ A, Realizes S P (boundaryMeasure S) L A ∧ Spectral A := by
  obtain ⟨D, hbij, _, _⟩ := exists_interactionMap_with_kernel_graph (fun _ : Unit ↦ 1)
    (fun _ ↦ P.chart) (fun _ ↦ P.radius) (punctureGeometry S P) S.component_boundary
  obtain ⟨M₀, ⟨hM, he⟩, _⟩ := normalization_parameter_exists S P D hbij L hL
  rw [he]
  exact ⟨(boundaryOperator S P D M₀ hM).S, boundaryOperator_realizes S P D M₀ hM,
    boundaryOperator_spectral S P D M₀ hM⟩

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.exists_realizes_spectral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.exists_realizes_spectral
