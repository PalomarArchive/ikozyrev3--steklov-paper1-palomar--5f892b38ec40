module

public import SteklovLean.RiemannianConstructedIsothermalChart

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.RiemannianIsothermalManifoldLift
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




theorem target_eq (f : OpenPartialHomeomorph E (ℝ × ℝ))
    (hsub : f.source ⊆ ClosableManifold.chartU I c) :
    ((extChartAt I c).trans f.toPartialEquiv).target = f.target := by
  change f.target ∩ f.symm ⁻¹' (extChartAt I c).target = f.target
  apply inter_eq_left.mpr
  intro z hz
  exact ClosableManifold.chartU_subset_target I c (hsub (f.map_target hz))

/-- Actual open chart on the ORIGINAL manifold, obtained by composition
with the original extended chart only on its actual interior domain. -/
def lift (f : OpenPartialHomeomorph E (ℝ × ℝ))
    (hsub : f.source ⊆ ClosableManifold.chartU I c) : OpenPartialHomeomorph M (ℝ × ℝ) where
  toPartialEquiv := (extChartAt I c).trans f.toPartialEquiv
  continuousOn_toFun := f.continuousOn.comp
    ((continuousOn_extChartAt c).mono inter_subset_left) (fun _ hp ↦ hp.2)
  continuousOn_invFun := (continuousOn_extChartAt_symm c).comp
    (f.symm.continuousOn.mono inter_subset_left) (fun _ hp ↦ hp.2)
  open_source := isOpen_extChartAt_preimage' c f.open_source
  open_target := by rw [target_eq I c f hsub]; exact f.open_target

theorem lift_apply (f : OpenPartialHomeomorph E (ℝ × ℝ))
    (hsub : f.source ⊆ ClosableManifold.chartU I c) (p : M) :
    lift I c f hsub p = f (extChartAt I c p) := rfl

theorem lift_symm_apply (f : OpenPartialHomeomorph E (ℝ × ℝ))
    (hsub : f.source ⊆ ClosableManifold.chartU I c) (z : ℝ × ℝ) :
    (lift I c f hsub).symm z = (extChartAt I c).symm (f.symm z) := rfl

theorem lift_smooth (f : OpenPartialHomeomorph E (ℝ × ℝ))
    (hsub : f.source ⊆ ClosableManifold.chartU I c)
    (hf : ContDiffOn ℝ ∞ f f.source) (hi : ContDiffOn ℝ ∞ f.symm f.target) :
    ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ (lift I c f hsub) (lift I c f hsub).source ∧
    ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ (lift I c f hsub).symm (lift I c f hsub).target := by
  constructor
  · intro p hp
    have hps : p ∈ (extChartAt I c).source := hp.1
    rw [extChartAt_source] at hps
    have hext : ContMDiffAt I 𝓘(ℝ,E) ∞ (extChartAt I c) p :=
      contMDiffAt_extChartAt' (I := I) (x := c) hps
    have hmodel := hf.contDiffAt (f.open_source.mem_nhds hp.2)
    exact (hmodel.contMDiffAt.comp p hext).contMDiffWithinAt
  · intro z hz
    have hz' : z ∈ f.target := by
      change z ∈ ((extChartAt I c).trans f.toPartialEquiv).target at hz
      rwa [target_eq I c f hsub] at hz
    have hm := hsub (f.map_target hz')
    have hext : ContMDiffAt 𝓘(ℝ,E) I ∞ (extChartAt I c).symm (f.symm z) :=
      (contMDiffWithinAt_extChartAt_symm_range c
        (ClosableManifold.chartU_subset_target I c hm)).contMDiffAt
        (ClosableManifold.range_mem_nhds_of_mem_chartU I hm)
    have hmodel := hi.contDiffAt (f.open_target.mem_nhds hz')
    exact (hext.comp z hmodel.contMDiffAt).contMDiffWithinAt

/-- Construct an actual smooth chart on the ORIGINAL manifold from the
intrinsic metric, retaining SAME model chart and its exact metric readings. -/
theorem exists_manifold_chart {x : E} (hx : x ∈ ClosableManifold.chartU I c) :
    ∃ (f : OpenPartialHomeomorph E (ℝ × ℝ)) (e : OpenPartialHomeomorph M (ℝ × ℝ)),
      x ∈ f.source ∧ f.source ⊆ ClosableManifold.chartU I c ∧
      (extChartAt I c).symm x ∈ e.source ∧
      e.source = (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' f.source ∧
      e.target = f.target ∧
      (∀ p, e p = f (extChartAt I c p)) ∧
      (∀ z, e.symm z = (extChartAt I c).symm (f.symm z)) ∧
      ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ e.symm e.target ∧
      (∀ y ∈ f.source, 0 < RiemannianConstructedIsothermalChart.factor I b c f y ∧
        MinimalConformalMetricFactor.pairForm (fderiv ℝ f y) =
          RiemannianConstructedIsothermalChart.factor I b c f y •
            chartMetric I c ((extChartAt I c).symm y)) ∧
      (∀ z ∈ e.target, ∀ ξ η : ℝ × ℝ,
        chartMetric I c ((extChartAt I c).symm (f.symm z))
          (fderiv ℝ f.symm z ξ) (fderiv ℝ f.symm z η) =
          (RiemannianConstructedIsothermalChart.factor I b c f (f.symm z))⁻¹ *
            (ξ.1*η.1+ξ.2*η.2)) ∧
      (∀ y ∈ f.source,
        0 < (LinearMap.toMatrix b (Basis.finTwoProd ℝ)
          (fderiv ℝ f y).toLinearMap).det) := by
  obtain ⟨f,hxf,hsub,hf,hfi,hform,hinv,hdet⟩ :=
    RiemannianConstructedIsothermalChart.exists_isothermal_chart I b c hx
  let e := lift I c f hsub
  have htarget : e.target = f.target := target_eq I c f hsub
  have hcenter : (extChartAt I c).symm x ∈ e.source := by
    change (extChartAt I c).symm x ∈ (extChartAt I c).source ∧
      extChartAt I c ((extChartAt I c).symm x) ∈ f.source
    exact ⟨(extChartAt I c).map_target (ClosableManifold.chartU_subset_target I c hx),
      by rwa [(extChartAt I c).right_inv (ClosableManifold.chartU_subset_target I c hx)]⟩
  obtain ⟨he,hei⟩ := lift_smooth I c f hsub hf hfi
  refine ⟨f,e,hxf,hsub,hcenter,rfl,htarget,(fun p ↦ rfl),(fun z ↦ rfl),he,hei,hform,?_⟩
  constructor
  · intro z hz ξ η
    exact hinv z (by rwa [htarget] at hz) ξ η
  · exact hdet

end SteklovLean.RiemannianIsothermalManifoldLift
/-- info: 'SteklovLean.RiemannianIsothermalManifoldLift.target_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalManifoldLift.target_eq
/-- info: 'SteklovLean.RiemannianIsothermalManifoldLift.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalManifoldLift.lift
/-- info: 'SteklovLean.RiemannianIsothermalManifoldLift.lift_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalManifoldLift.lift_apply
/-- info: 'SteklovLean.RiemannianIsothermalManifoldLift.lift_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalManifoldLift.lift_symm_apply
/-- info: 'SteklovLean.RiemannianIsothermalManifoldLift.lift_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalManifoldLift.lift_smooth

/-- info: 'SteklovLean.RiemannianIsothermalManifoldLift.exists_manifold_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalManifoldLift.exists_manifold_chart
