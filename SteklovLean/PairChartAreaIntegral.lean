module

public import SteklovLean.PairChartAreaMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.PairChartAreaIntegral
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive PairChartAreaMeasure
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- Exact integration over the physical image of a compact pair chart piece.
The original measure, actual inverse representative and induced area are retained. -/
theorem integral_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKT : K ⊆ planeTarget e c) (φ : M → ℝ) (hφ : Continuous φ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (∫ p in point e c '' K, φ p ∂Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b) =
      ∫ z in K, area F b c (point e c z) * φ (point e c z) := by
  intro g instMetric instContinuous
  have hsource : point e c '' K ⊆ (chartAt (EuclideanHalfSpace 2) c).source := by
    rintro x ⟨z, hz, rfl⟩
    rw [point_eq_inverse e c (hKT hz)]
    simpa only [extChartAt_source] using
      (extChartAt I c).map_target (inverse_mem_target e c (hKT hz))
  have ha : ContinuousOn (area F b c) (point e c '' K) := fun x hx ↦
    (contMDiffAt_area F b c x (hsource hx)).continuousAt.continuousWithinAt
  have hw : AEMeasurable (fun z ↦ ENNReal.ofReal (area F b c (point e c z)))
      (volume.restrict K) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (ha.comp ((continuousOn_point e c).mono hKT) (mapsTo_image _ _))).aemeasurable hK.measurableSet
  rw [riemannianMeasure_basisHaar_compact e c F hK hKT,
    integral_map (measurable_point e c).aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hw
      (Filter.Eventually.of_forall (fun z ↦ ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  rw [ENNReal.toReal_ofReal (area_pos F b c (point e c z)
    (hsource (mem_image_of_mem _ hz))).le, smul_eq_mul]

end SteklovLean.PairChartAreaIntegral

/-- info: 'SteklovLean.PairChartAreaIntegral.integral_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaIntegral.integral_compact
