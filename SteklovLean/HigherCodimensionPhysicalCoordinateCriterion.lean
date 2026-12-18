module

public import SteklovLean.ConformalPhysicalNormalizationConverse
public import SteklovLean.HigherCodimensionStandardExteriorFBMSSpectral

@[expose] public section

/-! # Exact physical coordinate eigenfunction criterion

The simultaneous physical L² eigenvalue equations are equivalent to the
literal containment of coordinate asymptotic data in the normalization.
-/
noncomputable section
set_option autoImplicit false
open Manifold Set
open scoped ContDiff
namespace SteklovLean.HigherCodimensionPhysicalCoordinateCriterion
open ConformalArticleAsymptoticExtraction ConformalBoundedAsymptoticSurjectivity
open ConformalPhysicalInteractionMap
open ConformalHarmonicSelection ConformalPhysicalLagrangianNormalization
open ConformalSmoothBoundaryL2 ConformalVariableOrderAsymptoticData
open ConformalLagrangianDictionary FinitePunctureConformalHarmonicity
open HigherCodimensionImmersionCoordinates HigherCodimensionStandardExteriorFBMS
open HigherCodimensionAdmissibleCoordinates HigherCodimensionCoordinateNormalization
open HigherCodimensionCoordinateTransversality

variable {n : ℕ} {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

theorem coordinates_eigen_neg_one_iff_compatible
    (F : C2Immersion n (M := M) (𝓡∂ 2)) (S : ExteriorFBMS F)
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric =
      HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F)
    (horder : ∀ l, 1 ≤ order l) (D : CorrectedModes order G)
    (M₀ : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order)
    (hM₀ : M₀.IsSymmetric) :
    (∀ a : AdmissibleDirections F order G,
      boundaryValueMap order G (coordinate F order G a) ∈
        (ConformalPhysicalSpectralRealization.operator p R G.standing
          G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
          G.factor_smooth S.boundary_on_component G.factor_pos (boundaryCompact G)
          D M₀ hM₀).eigenspace (-1)) ↔
      EuclideanCoordinateDataSpace F order G ≤
        normalization (euclideanInteractionMap order G D) M₀ := by
  constructor
  · intro heigen
    rintro z ⟨a, rfl⟩
    let u := coordinate F order G a
    let f := boundaryTrace order R p G.metric u
    let ι := toL2 (metricAtOne G.metric) (boundaryCompact G)
    let Op := ConformalPhysicalSpectralRealization.operator p R G.standing
      G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
      G.factor_smooth S.boundary_on_component G.factor_pos (boundaryCompact G) D M₀ hM₀
    obtain ⟨hfmem, heq⟩ := heigen a
    have haction := ConformalPhysicalSpectralRealization.smooth_action p R
      G.standing G.chart_smooth G.chart_inverse_smooth G.metric G.factor
      G.conformal G.factor_smooth S.boundary_on_component G.factor_pos
      (boundaryCompact G) D M₀ hM₀ f
    have hrobin := coordinate_boundaryNormalMap_eq_neg F order G hmetric
      (fun q hq ↦ S.boundaryPointData q hq)
      (fun q hq ↦ S.boundaryPointData_outwardConormal q hq) a
    have hsmooth : ι (ConformalPhysicalSpectralRealization.smoothAction p R
        G.standing G.chart_smooth G.chart_inverse_smooth G.metric G.factor
        G.conformal G.factor_smooth S.boundary_on_component G.factor_pos
        (boundaryCompact G) D M₀ f) = -ι f := by
      change Op.S ⟨ι f, hfmem⟩ = (-1 : ℝ) • ι f at heq
      rw [haction] at heq
      simpa using heq
    apply ConformalPhysicalNormalizationConverse.data_mem_normalization_of_normal_eq_smoothAction
      order G horder S.boundary_on_component D M₀ f u rfl
    apply toL2_injective (metricAtOne G.metric) (boundaryCompact G)
    exact (show ι (normalTrace order R p G.metric u) = -ι f by
      simpa only [u, f, ι, boundaryValueMap, boundaryNormalMap,
        LinearMap.comp_apply] using hrobin).trans hsmooth.symm
  · intro hcompat a
    exact HigherCodimensionStandardExteriorFBMSSpectral.coordinate_mem_neg_one_eigenspace
      F S order G hmetric horder D M₀ hM₀ hcompat a

end SteklovLean.HigherCodimensionPhysicalCoordinateCriterion

/-- info: 'SteklovLean.HigherCodimensionPhysicalCoordinateCriterion.coordinates_eigen_neg_one_iff_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionPhysicalCoordinateCriterion.coordinates_eigen_neg_one_iff_compatible
