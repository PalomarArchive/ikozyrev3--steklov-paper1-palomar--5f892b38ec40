module

public import SteklovLean.RiemannianIsothermalManifoldLift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.RiemannianIsothermalTangentMetric
open ClosableManifold RiemannianBeltramiCoefficient BeltramiL2Resolvent
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (b : Basis (Fin 2) ℝ E) (c : M)



open RiemannianSmallBeltramiSolution TemperedDistribution


open RiemannianNoncriticalMetricEquation





open RiemannianIsothermalManifoldLift

/-- Actual inverse original chart derivative is the actual original tangent
frame at every original interior chart point. -/
theorem inverse_chart_derivative {y : E} (hy : y ∈ ClosableManifold.chartU I c) :
    mfderiv 𝓘(ℝ,E) I (extChartAt I c).symm y =
      chartFrame I c ((extChartAt I c).symm y) := by
  have htarget := ClosableManifold.chartU_subset_target I c hy
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target htarget
  have H := TangentBundle.symmL_trivializationAt (I := I) (x₀ := c) hp
  rw [(extChartAt I c).right_inv htarget] at H
  rw [mfderivWithin_of_mem_nhds (ClosableManifold.range_mem_nhds_of_mem_chartU I hy)] at H
  exact H.symm.trans (chartFrame_eq_symmL I hp).symm

/-- True manifold inverse derivative of the SAME lifted chart, including
its exact original tangent-frame factor. -/
theorem inverse_lift_derivative (f : OpenPartialHomeomorph E (ℝ × ℝ))
    (hsub : f.source ⊆ ClosableManifold.chartU I c)
    (hi : ContDiffOn ℝ ∞ f.symm f.target) {z : ℝ × ℝ} (hz : z ∈ f.target) :
    mfderiv 𝓘(ℝ,ℝ × ℝ) I (lift I c f hsub).symm z =
      (chartFrame I c ((extChartAt I c).symm (f.symm z))).comp (fderiv ℝ f.symm z) := by
  have hm := hsub (f.map_target hz)
  have hext : ContMDiffAt 𝓘(ℝ,E) I ∞ (extChartAt I c).symm (f.symm z) :=
    (contMDiffWithinAt_extChartAt_symm_range c
      (ClosableManifold.chartU_subset_target I c hm)).contMDiffAt
      (ClosableManifold.range_mem_nhds_of_mem_chartU I hm)
  have hfi := (hi.contDiffAt (f.open_target.mem_nhds hz)).contMDiffAt
  change mfderiv 𝓘(ℝ,ℝ × ℝ) I ((extChartAt I c).symm ∘ f.symm) z = _
  rw [mfderiv_comp z (hext.mdifferentiableAt (by simp)) (hfi.mdifferentiableAt (by simp)),
    inverse_chart_derivative I c hm,mfderiv_eq_fderiv]
  rfl

/-- Exact original FIBER metric reading of the actual manifold inverse
map, before any conformal conclusion is inserted. -/
theorem inverse_lift_metric (f : OpenPartialHomeomorph E (ℝ × ℝ))
    (hsub : f.source ⊆ ClosableManifold.chartU I c)
    (hi : ContDiffOn ℝ ∞ f.symm f.target) {z : ℝ × ℝ} (hz : z ∈ f.target)
    (ξ η : ℝ × ℝ) :
    metricOn I ((lift I c f hsub).symm z)
      (mfderiv 𝓘(ℝ,ℝ × ℝ) I (lift I c f hsub).symm z ξ)
      (mfderiv 𝓘(ℝ,ℝ × ℝ) I (lift I c f hsub).symm z η) =
    chartMetric I c ((extChartAt I c).symm (f.symm z))
      (fderiv ℝ f.symm z ξ) (fderiv ℝ f.symm z η) := by
  rw [inverse_lift_derivative I c f hsub hi hz]
  rfl

include b in
/-- The actual original manifold has a constructed smooth conformal chart;
its true inverse manifold differential reads the GIVEN intrinsic fiber metric
as a positive scalar times the Euclidean metric, for EVERY vector pair. -/
theorem exists_conformal_manifold_chart {x : E} (hx : x ∈ ClosableManifold.chartU I c) :
    ∃ (e : OpenPartialHomeomorph M (ℝ × ℝ)) (κ : (ℝ × ℝ) → ℝ),
      (extChartAt I c).symm x ∈ e.source ∧
      ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ e.symm e.target ∧
      ContinuousOn κ e.target ∧
      ∀ z ∈ e.target, 0 < κ z ∧ ∀ ξ η : ℝ × ℝ,
        metricOn I (e.symm z)
          (mfderiv 𝓘(ℝ,ℝ × ℝ) I e.symm z ξ)
          (mfderiv 𝓘(ℝ,ℝ × ℝ) I e.symm z η) =
          κ z * (ξ.1*η.1+ξ.2*η.2) := by
  obtain ⟨f,hxf,hsub,hf,hfi,hform,hinv,_hdet⟩ :=
    RiemannianConstructedIsothermalChart.exists_isothermal_chart I b c hx
  let e := lift I c f hsub
  let κ : (ℝ × ℝ) → ℝ := fun z ↦
    (RiemannianConstructedIsothermalChart.factor I b c f (f.symm z))⁻¹
  have htarget : e.target = f.target := target_eq I c f hsub
  have hcenter : (extChartAt I c).symm x ∈ e.source := by
    change (extChartAt I c).symm x ∈ (extChartAt I c).source ∧
      extChartAt I c ((extChartAt I c).symm x) ∈ f.source
    exact ⟨(extChartAt I c).map_target (ClosableManifold.chartU_subset_target I c hx),
      by rwa [(extChartAt I c).right_inv (ClosableManifold.chartU_subset_target I c hx)]⟩
  have hfactorComp : ContinuousOn
      (fun z => RiemannianConstructedIsothermalChart.factor I b c f (f.symm z)) f.target :=
    (RiemannianConstructedIsothermalChart.factor_continuousOn I b c f hsub hf).comp
      hfi.continuousOn (fun z hz => f.map_target hz)
  have hκ : ContinuousOn κ f.target := by
    dsimp [κ]
    exact hfactorComp.inv₀ (fun z hz => (hform (f.symm z) (f.map_target hz)).1.ne')
  obtain ⟨he,hei⟩ := lift_smooth I c f hsub hf hfi
  have hκe : ContinuousOn κ e.target := by rwa [htarget]
  refine ⟨e,κ,hcenter,he,hei,hκe,?_⟩
  intro z hz
  have hz' : z ∈ f.target := by rwa [htarget] at hz
  refine ⟨inv_pos.mpr (hform _ (f.map_target hz')).1,?_⟩
  intro ξ η
  rw [inverse_lift_metric I c f hsub hfi hz']
  exact hinv z hz' ξ η

include b in
/-- Every point of a boundaryless smooth intrinsic surface has an actual
smooth conformal chart with the original fiber metric formula. -/
theorem exists_conformal_chart_at [I.Boundaryless] :
    ∃ (e : OpenPartialHomeomorph M (ℝ × ℝ)) (κ : (ℝ × ℝ) → ℝ),
      c ∈ e.source ∧
      ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ e.symm e.target ∧
      ∀ z ∈ e.target, 0 < κ z ∧ ∀ ξ η : ℝ × ℝ,
        metricOn I (e.symm z)
          (mfderiv 𝓘(ℝ,ℝ × ℝ) I e.symm z ξ)
          (mfderiv 𝓘(ℝ,ℝ × ℝ) I e.symm z η) =
          κ z * (ξ.1*η.1+ξ.2*η.2) := by
  have hx : extChartAt I c c ∈ ClosableManifold.chartU I c := by
    refine ⟨mem_extChartAt_target c,?_⟩
    rw [ModelWithCorners.range_eq_univ]
    simp
  obtain ⟨e,κ,hc,he,hi,_hκ,hmetric⟩ := exists_conformal_manifold_chart I b c hx
  refine ⟨e,κ,?_,he,hi,hmetric⟩
  simpa only [extChartAt_to_inv] using hc

end SteklovLean.RiemannianIsothermalTangentMetric
/-- info: 'SteklovLean.RiemannianIsothermalTangentMetric.inverse_chart_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalTangentMetric.inverse_chart_derivative
/-- info: 'SteklovLean.RiemannianIsothermalTangentMetric.inverse_lift_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalTangentMetric.inverse_lift_derivative
/-- info: 'SteklovLean.RiemannianIsothermalTangentMetric.inverse_lift_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalTangentMetric.inverse_lift_metric
/-- info: 'SteklovLean.RiemannianIsothermalTangentMetric.exists_conformal_manifold_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalTangentMetric.exists_conformal_manifold_chart

/-- info: 'SteklovLean.RiemannianIsothermalTangentMetric.exists_conformal_chart_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalTangentMetric.exists_conformal_chart_at
