module

public import SteklovLean.Palomar.Paper1.Bridge.CoordinateParameter
public import SteklovLean.Palomar.Paper1.Bridge.NegativeSpectrum
public import SteklovLean.Palomar.Paper1.Bridge.RealizationUniqueness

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


open ConformalLagrangianDictionary

theorem conclusion : Conclusion S P (boundaryMeasure S) := by
  refine ⟨exists_realizes_spectral S P, ?_⟩
  intro hn
  obtain ⟨D, hbij, _, _⟩ := exists_interactionMap_with_kernel_graph (fun _ : Unit ↦ 1)
    (fun _ ↦ P.chart) (fun _ ↦ P.radius) (punctureGeometry S P) S.component_boundary
  have hnorm (M₀ : Coeff →ₗ[ℝ] Coeff) (hM : M₀.IsSymmetric) :
      Normalization S P (publicNormalization S P D M₀) := by
    apply (normalization_iff_lagrangian_complement S P _ (kernelData_eq_graph S P D hbij) _).mpr
    exact ⟨normalization_isCompl _ _, (normalization_isLagrangian_iff _ _
      (publicInteractionMap_symmetric S P D)).mpr hM⟩
  constructor
  · obtain ⟨M₀, ⟨hM, hc⟩, hu⟩ := unique_public_coordinate_parameter S P D hn
    refine ⟨publicNormalization S P D M₀, ⟨hnorm M₀ hM,
      ⟨(boundaryOperator S P D M₀ hM).S, boundaryOperator_realizes S P D M₀ hM, hc⟩⟩, ?_⟩
    rintro L ⟨hL, A, hA, hcA⟩
    obtain ⟨N, ⟨hN, he⟩, _⟩ := normalization_parameter_exists S P D hbij L hL
    have hAN : A = (boundaryOperator S P D N hN).S := by
      apply realizes_operator_unique S P L A _ hA
      rw [he]
      exact boundaryOperator_realizes S P D N hN
    have hNcompat : Compatible S (boundaryMeasure S) (boundaryOperator S P D N hN).S := hAN ▸ hcA
    exact he.trans (congrArg (publicNormalization S P D) (hu N ⟨hN, hNcompat⟩))
  · intro L hL A hA hcA
    obtain ⟨N, ⟨hN, he⟩, _⟩ := normalization_parameter_exists S P D hbij L hL
    have hAN : A = (boundaryOperator S P D N hN).S := by
      apply realizes_operator_unique S P L A _ hA
      rw [he]
      exact boundaryOperator_realizes S P D N hN
    subst A
    exact boundary_negative_spectrum S P D N hN hn hcA

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.conclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.conclusion
