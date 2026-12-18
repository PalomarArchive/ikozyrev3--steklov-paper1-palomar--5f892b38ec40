module

public import SteklovLean.FullChartCenteredSourceEquiv
public import SteklovLean.FullChartCenteredAreaIntegration

@[expose] public section

/-! # Physical area integration without an extra measurability premise
The genuine inverse-chart equivalence transfers integrability itself.
The original Riemannian measure and the exact Haar multiplier are retained.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartPhysicalAreaIntegration
open FullChartCenteredAreaMeasure FullChartCenteredSourceEquiv
open FullChartAffineWeakJet AffineHaarWeakTransport HalfSpaceW22Extension
open ImmersionCoordinates ImmersionPullbackMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- The old induced coordinate area is supported on the actual target. -/
theorem ae_mem_planeTarget : ∀ᵐ y ∂areaMeasure e z c F, y ∈ planeTarget e z c :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (measurableSet_planeTarget e z c))

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Physical integrability is equivalent to integrability of the original
coordinate reading under actual area. No measurability premise on f is needed. -/
theorem integrable_riemannian_iff :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ f : M → ℝ,
      Integrable f ((Pointwise.riemannianMeasure I μ b).restrict
        (chartAt (EuclideanHalfSpace 2) c).source) ↔
      Integrable (fun y ↦ f (point e z c y)) (areaMeasure e z c F) := by
  intro g instMetric instContinuous f
  rw [riemannianMeasure_restrict_eq_map e z c F μ,
    integrable_smul_measure (haarFactor_pos μ volume (coordinateFrame e)).ne'
      (haarFactor_ne_top μ volume (coordinateFrame e))]
  exact integrable_map_point_iff e z c _ (ae_mem_planeTarget e z c F) f

/-- Exact integration in the original physical measure, for every scalar
function and with the arbitrary Haar normalization explicit. -/
theorem integral_riemannian :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ f : M → ℝ,
      (∫ p, f p ∂((Pointwise.riemannianMeasure I μ b).restrict
        (chartAt (EuclideanHalfSpace 2) c).source)) =
      (haarFactor μ volume (coordinateFrame e)).toReal *
        ∫ y, f (point e z c y) ∂areaMeasure e z c F := by
  intro g instMetric instContinuous f
  rw [riemannianMeasure_restrict_eq_map e z c F μ, integral_smul_measure,
    integral_map_point e z c _ (ae_mem_planeTarget e z c F), smul_eq_mul]

end SteklovLean.FullChartPhysicalAreaIntegration

/-- info: 'SteklovLean.FullChartPhysicalAreaIntegration.ae_mem_planeTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalAreaIntegration.ae_mem_planeTarget

/-- info: 'SteklovLean.FullChartPhysicalAreaIntegration.integrable_riemannian_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalAreaIntegration.integrable_riemannian_iff

/-- info: 'SteklovLean.FullChartPhysicalAreaIntegration.integral_riemannian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalAreaIntegration.integral_riemannian
