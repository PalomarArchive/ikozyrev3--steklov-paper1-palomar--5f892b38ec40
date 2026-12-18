module

public import SteklovLean.OriginalChartPhysicalIntegration
public import SteklovLean.RiemannianChartArea

@[expose] public section

/-! # Exact full-chart integration for an arbitrary intrinsic metric
Reuse the measurable chart inverse and its exact measure transport. The density
is the one already defining the intrinsic Riemannian volume, for all integrands.
-/
noncomputable section
set_option autoImplicit false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RiemannianChartPhysicalIntegration
open WeakCotangentRiemannian OriginalChartPhysicalIntegration RiemannianChartArea
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M] (c : M)
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- The existing intrinsic Riemannian measure has the exact area-weighted
coordinate integral and equivalent integrability for every physical scalar. -/
theorem integrable_integral_area (f : M → ℝ) :
      (Integrable f ((Pointwise.riemannianMeasure I μ b).restrict (chartAt H c).source) ↔
        Integrable (fun y ↦ area I b c ((extChartAt I c).symm y) * f ((extChartAt I c).symm y))
          (μ.restrict (extChartAt I c).target)) ∧
      (∫ p, f p ∂((Pointwise.riemannianMeasure I μ b).restrict (chartAt H c).source)) =
        ∫ y, area I b c ((extChartAt I c).symm y) * f ((extChartAt I c).symm y)
          ∂(μ.restrict (extChartAt I c).target) := by
  let ν := (μ.withDensity (riemannianChartDensity I b c)).restrict (extChartAt I c).target
  have hν : ∀ᵐ y ∂ν, y ∈ (extChartAt I c).target :=
    ae_restrict_mem (measurableSet_extChartAt_target c)
  have hfinite : ∀ᵐ y ∂μ.restrict (extChartAt I c).target, riemannianChartDensity I b c y < (⊤ : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with y hy
    rw [chartDensity_eq I b c hy]
    exact ENNReal.ofReal_lt_top
  have he : (fun y ↦ (riemannianChartDensity I b c y).toReal • f (chartPull I c y))
      =ᵐ[μ.restrict (extChartAt I c).target]
        (fun y ↦ area I b c ((extChartAt I c).symm y) * f ((extChartAt I c).symm y)) := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with y hy
    have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
      simpa only [extChartAt_source] using (extChartAt I c).map_target hy
    rw [chartDensity_eq I b c hy, ENNReal.toReal_ofReal (area_pos I b c _ hp).le,
      chartPull_eqOn c hy, smul_eq_mul]
  rw [riemannian_restrict_eq_map I c μ b]
  constructor
  · rw [integrable_map_chartPull_iff I c ν hν f]
    dsimp only [ν]
    rw [restrict_withDensity (measurableSet_extChartAt_target c),
      integrable_withDensity_iff_integrable_smul' (measurable_riemannianChartDensity I b c) hfinite]
    exact integrable_congr he
  · rw [integral_map_chartPull I c ν hν f]
    dsimp only [ν]
    rw [restrict_withDensity (measurableSet_extChartAt_target c),
      integral_withDensity_eq_integral_toReal_smul (measurable_riemannianChartDensity I b c) hfinite]
    exact integral_congr_ae he

end SteklovLean.RiemannianChartPhysicalIntegration

/-- info: 'SteklovLean.RiemannianChartPhysicalIntegration.integrable_integral_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartPhysicalIntegration.integrable_integral_area
