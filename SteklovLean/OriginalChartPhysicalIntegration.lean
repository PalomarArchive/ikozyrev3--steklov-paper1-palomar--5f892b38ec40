module

public import SteklovLean.WeakCotangentRiemannian
public import SteklovLean.ImmersionChartFlux
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! # Physical integration through the original full chart
Restriction to the genuine target makes the existing chartPull a measurable
embedding. Integrability itself transfers, without an extra measurability
premise on the physical integrand. The original Haar measure is retained.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.OriginalChartPhysicalIntegration
open WeakCotangentRiemannian ImmersionCoordinates ImmersionPullbackMetric ImmersionChartFlux

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M] (c : M)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [IsManifold I ∞ M] in
private theorem pull_mem_source (y : (extChartAt I c).target) :
    chartPull I c y ∈ (chartAt H c).source := by
  rw [chartPull_eqOn c y.property]
  simpa only [extChartAt_source] using (extChartAt I c).map_target y.property

private def sourceEquiv : (extChartAt I c).target ≃ᵐ (chartAt H c).source where
  toFun y := ⟨chartPull I c y, pull_mem_source I c y⟩
  invFun p := ⟨extChartAt I c p, (extChartAt I c).map_source
    (by simpa only [extChartAt_source] using p.property)⟩
  left_inv y := by
    apply Subtype.ext
    exact (congrArg (extChartAt I c) (chartPull_eqOn c y.property)).trans
      ((extChartAt I c).right_inv y.property)
  right_inv p := by
    apply Subtype.ext
    have hp : (p : M) ∈ (extChartAt I c).source := by
      simpa only [extChartAt_source] using p.property
    exact (chartPull_eqOn c ((extChartAt I c).map_source hp)).trans ((extChartAt I c).left_inv hp)
  measurable_toFun := ((measurable_chartPull c).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := by
    apply Measurable.subtype_mk
    have hc : ContinuousOn (extChartAt I c) (chartAt H c).source := by
      simpa only [extChartAt_source] using
        (show ContinuousOn (extChartAt I c) (extChartAt I c).source from continuousOn_extChartAt c)
    exact hc.domRestrict.measurable

private theorem embedding_pull :
    MeasurableEmbedding (fun y : (extChartAt I c).target ↦ chartPull I c y) :=
  (MeasurableEmbedding.subtype_coe (chartAt H c).open_source.measurableSet).comp
    (sourceEquiv I c).measurableEmbedding

/-- Arbitrary almost-everywhere predicates transfer through the genuine chart
embedding, without a measurability assumption on the predicate. -/
theorem ae_map_chartPull_iff (ν : Measure E)
    (hν : ∀ᵐ y ∂ν, y ∈ (extChartAt I c).target) (P : M → Prop) :
    (∀ᵐ p ∂Measure.map (chartPull I c) ν, P p) ↔
      ∀ᵐ y ∂ν, P (chartPull I c y) := by
  let D := (extChartAt I c).target
  have hv : Measure.map (Subtype.val : D → E) (ν.comap (Subtype.val : D → E)) = ν := by
    rw [map_comap_subtype_coe (measurableSet_extChartAt_target c),
      Measure.restrict_eq_self_of_ae_mem hν]
  have hm : Measure.map (fun y : D ↦ chartPull I c y) (ν.comap (Subtype.val : D → E)) =
      Measure.map (chartPull I c) ν := by
    change Measure.map (chartPull I c ∘ Subtype.val) _ = _
    rw [← Measure.map_map (measurable_chartPull c) measurable_subtype_coe, hv]
  rw [← hm, (embedding_pull I c).ae_map_iff]
  exact ((MeasurableEmbedding.subtype_coe (measurableSet_extChartAt_target c)).ae_map_iff
    (p := fun y ↦ P (chartPull I c y))).symm.trans (by rw [hv])

/-- Integrability transfers through the actual inverse chart on its full target. -/
theorem integrable_map_chartPull_iff (ν : Measure E)
    (hν : ∀ᵐ y ∂ν, y ∈ (extChartAt I c).target) (f : M → ℝ) :
    Integrable f (Measure.map (chartPull I c) ν) ↔
      Integrable (fun y ↦ f (chartPull I c y)) ν := by
  let D := (extChartAt I c).target
  have hv : Measure.map (Subtype.val : D → E) (ν.comap (Subtype.val : D → E)) = ν := by
    rw [map_comap_subtype_coe (measurableSet_extChartAt_target c),
      Measure.restrict_eq_self_of_ae_mem hν]
  have hm : Measure.map (fun y : D ↦ chartPull I c y) (ν.comap (Subtype.val : D → E)) =
      Measure.map (chartPull I c) ν := by
    change Measure.map (chartPull I c ∘ Subtype.val) _ = _
    rw [← Measure.map_map (measurable_chartPull c) measurable_subtype_coe, hv]
  rw [← hm, (embedding_pull I c).integrable_map_iff]
  exact ((MeasurableEmbedding.subtype_coe (measurableSet_extChartAt_target c)).integrable_map_iff
    (g := fun y ↦ f (chartPull I c y))).symm.trans (by rw [hv])

/-- The total Bochner integral is preserved by the genuine inverse chart. -/
theorem integral_map_chartPull (ν : Measure E)
    (hν : ∀ᵐ y ∂ν, y ∈ (extChartAt I c).target) (f : M → ℝ) :
    (∫ p, f p ∂Measure.map (chartPull I c) ν) = ∫ y, f (chartPull I c y) ∂ν := by
  let D := (extChartAt I c).target
  have hv : Measure.map (Subtype.val : D → E) (ν.comap (Subtype.val : D → E)) = ν := by
    rw [map_comap_subtype_coe (measurableSet_extChartAt_target c),
      Measure.restrict_eq_self_of_ae_mem hν]
  have hm : Measure.map (fun y : D ↦ chartPull I c y) (ν.comap (Subtype.val : D → E)) =
      Measure.map (chartPull I c) ν := by
    change Measure.map (chartPull I c ∘ Subtype.val) _ = _
    rw [← Measure.map_map (measurable_chartPull c) measurable_subtype_coe, hv]
  rw [← hm, (embedding_pull I c).integral_map]
  rw [← (MeasurableEmbedding.subtype_coe (measurableSet_extChartAt_target c)).integral_map
    (fun y ↦ f (chartPull I c y)), hv]

variable (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- The original physical measure restricted to the source is the pushforward
of its original chart density, using the already measurable chart inverse. -/
theorem riemannian_restrict_eq_map :
    (Pointwise.riemannianMeasure I μ b).restrict (chartAt H c).source =
      Measure.map (chartPull I c)
        ((μ.withDensity (riemannianChartDensity I b c)).restrict (extChartAt I c).target) := by
  have hself : ((extChartAt I c).symm.trans (extChartAt I c)).target = (extChartAt I c).target := by
    rw [ext_coord_change_target_eq]
    exact inter_eq_left.mpr (fun _ hy ↦ (extChartAt I c).map_target hy)
  have hm := riemannianMeasure_restrict_overlap_eq_map I μ b c c
  rw [inter_self, hself] at hm
  exact hm.trans (Measure.map_congr (by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with y hy
    exact (chartPull_eqOn c hy).symm))

omit [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Installing the original induced metric gives the exact area-weighted
coordinate integral and equivalent integrability for every physical scalar. -/
theorem integrable_integral_area (F : C2Immersion (M := M) I) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ f : M → ℝ,
      (Integrable f ((Pointwise.riemannianMeasure I μ b).restrict (chartAt H c).source) ↔
        Integrable (fun y ↦ area F b c ((extChartAt I c).symm y) * f ((extChartAt I c).symm y))
          (μ.restrict (extChartAt I c).target)) ∧
      (∫ p, f p ∂((Pointwise.riemannianMeasure I μ b).restrict (chartAt H c).source)) =
        ∫ y, area F b c ((extChartAt I c).symm y) * f ((extChartAt I c).symm y)
          ∂(μ.restrict (extChartAt I c).target) := by
  intro g instMetric instContinuous f
  let ν := (μ.withDensity (riemannianChartDensity I b c)).restrict (extChartAt I c).target
  have hν : ∀ᵐ y ∂ν, y ∈ (extChartAt I c).target :=
    ae_restrict_mem (measurableSet_extChartAt_target c)
  have hfinite : ∀ᵐ y ∂μ.restrict (extChartAt I c).target, riemannianChartDensity I b c y < (⊤ : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with y hy
    rw [riemannianChartDensity_eq F b c hy]
    exact ENNReal.ofReal_lt_top
  have he : (fun y ↦ (riemannianChartDensity I b c y).toReal • f (chartPull I c y))
      =ᵐ[μ.restrict (extChartAt I c).target]
        (fun y ↦ area F b c ((extChartAt I c).symm y) * f ((extChartAt I c).symm y)) := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with y hy
    have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
      simpa only [extChartAt_source] using (extChartAt I c).map_target hy
    rw [riemannianChartDensity_eq F b c hy, ENNReal.toReal_ofReal (area_pos F b c _ hp).le,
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

end SteklovLean.OriginalChartPhysicalIntegration

/-- info: 'SteklovLean.OriginalChartPhysicalIntegration.integrable_map_chartPull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalChartPhysicalIntegration.integrable_map_chartPull_iff

/-- info: 'SteklovLean.OriginalChartPhysicalIntegration.integral_map_chartPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalChartPhysicalIntegration.integral_map_chartPull

/-- info: 'SteklovLean.OriginalChartPhysicalIntegration.riemannian_restrict_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalChartPhysicalIntegration.riemannian_restrict_eq_map

/-- info: 'SteklovLean.OriginalChartPhysicalIntegration.integrable_integral_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalChartPhysicalIntegration.integrable_integral_area

/-- info: 'SteklovLean.OriginalChartPhysicalIntegration.ae_map_chartPull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalChartPhysicalIntegration.ae_map_chartPull_iff
