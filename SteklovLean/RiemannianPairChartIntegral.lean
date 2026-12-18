module

public import SteklovLean.RiemannianPairChartMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RiemannianPairChartIntegral
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive PairChartAreaMeasure
open RiemannianPairChartMeasure
open RiemannianChartArea
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)] (c : M)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- Exact integration over the physical image of a compact pair chart piece.
The intrinsic measure, actual inverse representative and metric area are retained. -/
theorem integral_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKT : K ⊆ planeTarget e c) (φ : M → ℝ) (hφ : Continuous φ) :
    (∫ p in point e c '' K, φ p ∂Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b) =
      ∫ z in K, area I b c (point e c z) * φ (point e c z) := by
  have hsource : point e c '' K ⊆ (chartAt (EuclideanHalfSpace 2) c).source := by
    rintro x ⟨z, hz, rfl⟩
    rw [point_eq_inverse e c (hKT hz)]
    simpa only [extChartAt_source] using
      (extChartAt I c).map_target (inverse_mem_target e c (hKT hz))
  have ha : ContinuousOn (area I b c) (point e c '' K) := fun x hx ↦
    (continuousAt_area I b c x (hsource hx)).continuousWithinAt
  have hw : AEMeasurable (fun z ↦ ENNReal.ofReal (area I b c (point e c z)))
      (volume.restrict K) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (ha.comp ((continuousOn_point e c).mono hKT) (mapsTo_image _ _))).aemeasurable hK.measurableSet
  rw [riemannianMeasure_basisHaar_compact e c hK hKT,
    integral_map (measurable_point e c).aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hw
      (Filter.Eventually.of_forall (fun z ↦ ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  rw [ENNReal.toReal_ofReal (area_pos I b c (point e c z)
    (hsource (mem_image_of_mem _ hz))).le, smul_eq_mul]

end SteklovLean.RiemannianPairChartIntegral

/-- info: 'SteklovLean.RiemannianPairChartIntegral.integral_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairChartIntegral.integral_compact
