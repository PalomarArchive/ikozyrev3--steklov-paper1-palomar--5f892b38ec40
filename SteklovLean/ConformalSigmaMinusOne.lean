module

public import SteklovLean.HigherCodimensionCoordinateSpectral

@[expose] public section

/-!
# The normalized largest negative eigenvalue at full coordinate rank

When the negative spectrum is the singleton `{-1}`, every negative spectral
value equals `-1`.  Consequently multiplication of any real boundary length
by its absolute value leaves that length unchanged.  The final theorem
instantiates this observation for the genuine physical realization already
constructed from the conformal geometry and full coordinate rank.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Bundle InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.ConformalSigmaMinusOne

open ConformalArticleAsymptoticExtraction
open ConformalBoundaryMeasure
open ConformalBoundedAsymptoticSurjectivity
open ConformalHarmonicSelection
open ConformalKreinClassification
open ConformalPhysicalInteractionMap
open ConformalPhysicalLagrangianNormalization
open ConformalSmoothBoundaryL2
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity
open HigherCodimensionAdmissibleCoordinates
open HigherCodimensionCoordinateNormalization
open HigherCodimensionCoordinateSpectral
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry
open PMapSpectral

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

/-- A singleton negative spectrum forces every negative spectral value to be
exactly `-1`; hence the proposed length-normalized quantity is just the
length itself. -/
theorem normalized_negative_spectral_value_eq_length
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →ₗ.[ℝ] H) (boundaryLength σ : ℝ)
    (hspec : {s : ℝ | s ∈ PMapRealSpectrum.spectrum S ∧ s < 0} = {-1})
    (hσ : σ ∈ PMapRealSpectrum.spectrum S) (hσneg : σ < 0) :
    σ = -1 ∧ |σ| * boundaryLength = boundaryLength := by
  have hm : σ ∈ ({-1} : Set ℝ) := by
    rw [← hspec]
    exact ⟨hσ, hσneg⟩
  have heq : σ = -1 := Set.mem_singleton_iff.mp hm
  subst σ
  norm_num

variable {n : ℕ} {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- At full physical coordinate rank, every negative spectral value of the
coordinate-compatible realization is `-1`, and the proposed normalized
quantity equals the supplied physical boundary length. -/
theorem normalized_negative_spectral_value_eq_boundaryLength_of_full_coordinate_rank
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (hfree : ∀ q, q ∈ (𝓡∂ 2).boundary M →
      IntrinsicExteriorFreeBoundaryPointData F q)
    (hout : ∀ q (hq : q ∈ (𝓡∂ 2).boundary M),
      (hfree q hq).outwardConormal =
        HigherCodimensionImmersionChartConormal.conormal F
          (FullChartAffineWeakJet.halfSpaceBasis
            (ContinuousLinearEquiv.refl ℝ Model2)) q q)
    (hcomponent : ∀ q : M,
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (horder : ∀ l, 1 ≤ order l)
    (D : CorrectedModes order G)
    (M₀ : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order)
    (hM₀ : M₀.IsSymmetric)
    (hcompat : EuclideanCoordinateDataSpace F order G ≤
      ConformalLagrangianDictionary.normalization
        (euclideanInteractionMap order G D) M₀)
    (hfull : Module.finrank ℝ (AdmissibleDirections F order G) -
        Module.finrank ℝ (VanishingDirections F order G) =
      Module.finrank ℝ (EuclideanCoefficients J order))
    (hN : 0 < Module.finrank ℝ (EuclideanCoefficients J order))
    (boundaryLength σ : ℝ)
    (hσ : σ ∈ PMapRealSpectrum.spectrum
      (ConformalPhysicalSpectralRealization.operator p R G.standing
        G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
        G.factor_smooth hcomponent G.factor_pos (boundaryCompact G)
        D M₀ hM₀).S)
    (hσneg : σ < 0) :
    σ = -1 ∧ |σ| * boundaryLength = boundaryLength := by
  have hs := negative_spectrum_eq_singleton_of_full_coordinate_rank
    F order G hmetric hfree hout hcomponent horder D M₀ hM₀ hcompat hfull hN
  exact normalized_negative_spectral_value_eq_length
    (ConformalPhysicalSpectralRealization.operator p R G.standing
      G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
      G.factor_smooth hcomponent G.factor_pos (boundaryCompact G)
      D M₀ hM₀).S boundaryLength σ hs.1 hσ hσneg

end SteklovLean.ConformalSigmaMinusOne

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalSigmaMinusOne.normalized_negative_spectral_value_eq_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSigmaMinusOne.normalized_negative_spectral_value_eq_length

/-- info: 'SteklovLean.ConformalSigmaMinusOne.normalized_negative_spectral_value_eq_boundaryLength_of_full_coordinate_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSigmaMinusOne.normalized_negative_spectral_value_eq_boundaryLength_of_full_coordinate_rank
