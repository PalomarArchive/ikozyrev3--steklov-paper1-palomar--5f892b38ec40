module

public import SteklovLean.Palomar.Paper1.Bridge.CoordinateCompatibility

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


open ConformalVariableOrderAsymptoticData ConformalArticleAsymptoticExtraction

theorem boundary_negative_spectrum (hn : Nonplanar S)
    (hc : Compatible S (boundaryMeasure S) (boundaryOperator S P D M₀ hM).S) :
    {t ∈ realSpectrum (boundaryOperator S P D M₀ hM).S | t < 0} = {-1} ∧
      Module.finrank ℝ (eigenspace (boundaryOperator S P D M₀ hM).S (-1)) = 3 := by
  have hcompat := (boundary_compatible_iff S P D M₀ hM hn).mp hc
  have hN : Module.finrank ℝ (EuclideanCoefficients Unit (fun _ ↦ 1)) = 3 := by
    simp [EuclideanCoefficients, ModeIndex]
  have hh := HigherCodimensionStandardExteriorFBMSSpectral.negative_spectrum_eq_singleton_of_full_coordinate_rank
    (surfaceC2Immersion S) (surfaceExteriorFBMS S) (fun _ : Unit ↦ 1) (punctureGeometry S P)
    (punctureGeometry_metric S P) (by simp) D (libraryParameter M₀) (libraryParameter_symmetric M₀ hM)
    hcompat (coordinate_rank_full S P hn) (by rw [hN]; norm_num)
  change {t ∈ PMapRealSpectrum.spectrum (libraryOperator S P D M₀ hM).S | t < 0} = {-1} ∧
    Module.finrank ℝ ((libraryOperator S P D M₀ hM).eigenspace (-1)) = _ at hh
  constructor
  · rw [realSpectrum_eq, IsometricSteklovSpectralTransport.spectrum_eq (libraryL2Equiv S P)
      (libraryOperator S P D M₀ hM) (boundaryOperator S P D M₀ hM) (conjugatePartial_graph _ _)]
    exact hh.1
  · rw [(domainEigenspaceEquiv (boundaryOperator S P D M₀ hM) (-1)).finrank_eq,
      IsometricSteklovSpectralTransport.multiplicity_eq (libraryL2Equiv S P)
        (libraryOperator S P D M₀ hM) (boundaryOperator S P D M₀ hM) (conjugatePartial_graph _ _)]
    exact hh.2.trans hN

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.boundary_negative_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.boundary_negative_spectrum
