module
public import SteklovLean.Palomar.Paper1.BridgeV2.CoordinateCompatibility
public import SteklovLean.Palomar.Paper1.BridgeV2.CoordinateGeometry
public import SteklovLean.HigherCodimensionCoordinateSpectral
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalPhysicalInteractionMap HigherCodimensionCoordinateSpectral
open Palomar.Paper1.Bridge (domainEigenspaceEquiv conjugatePartial_graph realSpectrum_eq)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L n : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ) (S : V2.Exterior G n)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (D : CorrectedModes order (analyticGeometry G))
  (B : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order) (hB : B.IsSymmetric)

theorem boundaryMultiplicity_eq (σ : ℝ) :
    Module.finrank ℝ (Palomar.Paper1.eigenspace (boundaryOperator G order D B hB).S σ) =
      Module.finrank ℝ ((libraryOperator G order D B hB).eigenspace σ) :=
  (domainEigenspaceEquiv (boundaryOperator G order D B hB) σ).finrank_eq.trans
    (IsometricSteklovSpectralTransport.multiplicity_eq (libraryL2Equiv G)
      (libraryOperator G order D B hB) (boundaryOperator G order D B hB)
      (conjugatePartial_graph _ _) σ)

theorem boundaryRealSpectrum_eq : realSpectrum (boundaryOperator G order D B hB).S =
    PMapRealSpectrum.spectrum (libraryOperator G order D B hB).S := by
  rw [realSpectrum_eq]
  exact IsometricSteklovSpectralTransport.spectrum_eq (libraryL2Equiv G)
    (libraryOperator G order D B hB) (boundaryOperator G order D B hB)
    (conjugatePartial_graph _ _)

variable (horder : ∀ j, 1 ≤ order j)
  (hcompat : coordinateDataSpace G order S ≤ publicNormalization G order D B)
include horder hcompat

theorem boundary_coordinate_rank_bound : V2.coordinateRank G order S ≤
    Module.finrank ℝ (Palomar.Paper1.eigenspace (boundaryOperator G order D B hB).S (-1)) := by
  rw [boundaryMultiplicity_eq,coordinateRank_eq]
  exact coordinate_rank_le_neg_one_eigenspace_finrank
    (surfaceC2Immersion S) order (analyticGeometry G) (nativeMetricOne_eq_pullback S)
    (fun q hq ↦ (surfaceExteriorFBMS S).boundaryPointData q hq)
    (fun _ _ ↦ rfl) G.component_boundary horder D B hB hcompat

theorem boundary_negative_full_rank (hfull : V2.coordinateRank G order S = V2.modeCount order) :
    {t ∈ realSpectrum (boundaryOperator G order D B hB).S | t < 0} = {-1} ∧
      Module.finrank ℝ (Palomar.Paper1.eigenspace (boundaryOperator G order D B hB).S (-1)) =
        V2.modeCount order := by
  letI : Nonempty (Fin L) := ⟨⟨0,G.ends_pos⟩⟩
  have hdim : Module.finrank ℝ (V2.Coefficients order) = V2.modeCount order := by
    simp [V2.Coefficients,V2.Modes,V2.modeCount,Fintype.card_sigma]
  have hfull' : Module.finrank ℝ (nativeDirections G order S) -
      Module.finrank ℝ (nativeVanishing G order S) =
        Module.finrank ℝ (V2.Coefficients order) := by
    rw [← coordinateRank_eq,hdim]
    exact hfull
  have hN := euclideanCoefficients_finrank_pos (J := Fin L) order
  have hh := negative_spectrum_eq_singleton_of_full_coordinate_rank
    (surfaceC2Immersion S) order (analyticGeometry G) (nativeMetricOne_eq_pullback S)
    (fun q hq ↦ (surfaceExteriorFBMS S).boundaryPointData q hq)
    (fun _ _ ↦ rfl) G.component_boundary horder D B hB hcompat hfull' hN
  rw [boundaryRealSpectrum_eq,boundaryMultiplicity_eq]
  exact ⟨hh.1,hh.2.trans hdim⟩
end Palomar.Paper1.BridgeV2
