module

public import SteklovLean.HigherCodimensionStandardExteriorFBMS
public import SteklovLean.HigherCodimensionMultiEndNormalization
public import SteklovLean.ConformalSigmaMinusOne

@[expose] public section

/-!
# Spectral consequences of a literal standard-model exterior FBMS

This module discharges the pointwise free-boundary data, conormal identity,
and boundary-component hypotheses in the coordinate spectral API directly
from `HigherCodimensionStandardExteriorFBMS.ExteriorFBMS`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Bundle InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionStandardExteriorFBMSSpectral

open ConformalArticleAsymptoticExtraction
open ConformalBoundaryMeasure
open ConformalBoundedAsymptoticSurjectivity
open ConformalHarmonicSelection
open ConformalKreinClassification
open ConformalLagrangianDictionary
open ConformalPhysicalInteractionMap
open ConformalPhysicalLagrangianNormalization
open ConformalSmoothBoundaryData
open ConformalSmoothBoundaryL2
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity
open HigherCodimensionAdmissibleCoordinates
open HigherCodimensionCoordinateNormalization
open HigherCodimensionCoordinateSpectral
open HigherCodimensionCoordinateTransversality
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionStandardExteriorFBMS

variable {n : ℕ} {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- Every admissible ambient coordinate of a literal exterior FBMS is a
genuine `-1` eigenfunction of each compatible physical realization. -/
theorem coordinate_mem_neg_one_eigenspace
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (S : ExteriorFBMS F)
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (horder : ∀ l, 1 ≤ order l)
    (D : CorrectedModes order G)
    (M₀ : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order)
    (hM₀ : M₀.IsSymmetric)
    (hcompat : EuclideanCoordinateDataSpace F order G ≤
      normalization (euclideanInteractionMap order G D) M₀)
    (a : AdmissibleDirections F order G) :
    boundaryValueMap order G (coordinate F order G a) ∈
      (ConformalPhysicalSpectralRealization.operator p R G.standing
        G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
        G.factor_smooth S.boundary_on_component G.factor_pos
        (boundaryCompact G) D M₀ hM₀).eigenspace (-1) := by
  apply HigherCodimensionCoordinateSpectral.coordinate_mem_neg_one_eigenspace
    F order G hmetric (fun q hq ↦ S.boundaryPointData q hq)
      (fun q hq ↦ S.boundaryPointData_outwardConormal q hq)
      S.boundary_on_component horder D M₀ hM₀ hcompat a

/-- At full coordinate rank, the literal global geometry forces the whole
negative spectrum to be the singleton `{-1}` with the asserted multiplicity. -/
theorem negative_spectrum_eq_singleton_of_full_coordinate_rank
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (S : ExteriorFBMS F)
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (horder : ∀ l, 1 ≤ order l)
    (D : CorrectedModes order G)
    (M₀ : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order)
    (hM₀ : M₀.IsSymmetric)
    (hcompat : EuclideanCoordinateDataSpace F order G ≤
      normalization (euclideanInteractionMap order G D) M₀)
    (hfull : Module.finrank ℝ (AdmissibleDirections F order G) -
        Module.finrank ℝ (VanishingDirections F order G) =
      Module.finrank ℝ (EuclideanCoefficients J order))
    (hN : 0 < Module.finrank ℝ (EuclideanCoefficients J order)) :
    let Op := ConformalPhysicalSpectralRealization.operator p R G.standing
      G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
      G.factor_smooth S.boundary_on_component G.factor_pos
      (boundaryCompact G) D M₀ hM₀
    {s : ℝ | s ∈ PMapRealSpectrum.spectrum Op.S ∧ s < 0} = {-1} ∧
      Module.finrank ℝ (Op.eigenspace (-1)) =
        Module.finrank ℝ (EuclideanCoefficients J order) := by
  exact HigherCodimensionCoordinateSpectral.negative_spectrum_eq_singleton_of_full_coordinate_rank
    F order G hmetric (fun q hq ↦ S.boundaryPointData q hq)
      (fun q hq ↦ S.boundaryPointData_outwardConormal q hq)
      S.boundary_on_component horder D M₀ hM₀ hcompat hfull hN

/-- If the retained end-mode count exceeds the ambient dimension, the
literal global geometry admits two distinct compatible normalizations. -/
theorem coordinate_normalization_not_unique_of_ambient_lt_modeCount
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (S : ExteriorFBMS F)
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (horder : ∀ l, 1 ≤ order l)
    [DecidableEq (ModeIndex J order)]
    (hlarge : n < Fintype.card (ModeIndex J order)) :
    ∃ (D : CorrectedModes order G)
      (L₁ L₂ : Submodule ℝ
        (EuclideanCoefficients J order × EuclideanCoefficients J order)),
      IsCompl (euclideanInteractionMap order G D).graph L₁ ∧
      IsLagrangian ConformalLagrangianDictionary.omega L₁ ∧
      EuclideanCoordinateDataSpace F order G ≤ L₁ ∧
      IsCompl (euclideanInteractionMap order G D).graph L₂ ∧
      IsLagrangian ConformalLagrangianDictionary.omega L₂ ∧
      EuclideanCoordinateDataSpace F order G ≤ L₂ ∧
      L₁ ≠ L₂ := by
  exact HigherCodimensionMultiEndNormalization.coordinate_normalization_not_unique_of_ambient_lt_modeCount
    F order p R G hmetric (fun q hq ↦ S.boundaryPointData q hq)
      (fun q hq ↦ S.boundaryPointData_outwardConormal q hq)
      S.boundary_on_component horder hlarge

end SteklovLean.HigherCodimensionStandardExteriorFBMSSpectral

/-! Axiom audit. -/

/-- info: 'SteklovLean.HigherCodimensionStandardExteriorFBMSSpectral.coordinate_mem_neg_one_eigenspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionStandardExteriorFBMSSpectral.coordinate_mem_neg_one_eigenspace

/-- info: 'SteklovLean.HigherCodimensionStandardExteriorFBMSSpectral.negative_spectrum_eq_singleton_of_full_coordinate_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionStandardExteriorFBMSSpectral.negative_spectrum_eq_singleton_of_full_coordinate_rank

/-- info: 'SteklovLean.HigherCodimensionStandardExteriorFBMSSpectral.coordinate_normalization_not_unique_of_ambient_lt_modeCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionStandardExteriorFBMSSpectral.coordinate_normalization_not_unique_of_ambient_lt_modeCount
