module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndGraphAreaTransport
public import SteklovLean.ImmersionSecondFundamentalFormSymmetry
public import SteklovLean.RegularEndSmoothParametrization

@[expose] public section

/-!
# Pullback-metric compatibility of a genuine regular graph end

This module removes the metric-equality premise left by `RegularEndGraphAreaTransport`.
For the genuine pullback metric of a `C2Immersion`, the metric in a fixed atlas chart is first
identified with the Euclidean Gram form of the actual fixed-chart immersion differential.  An
exact equality of the chart representative with the literal Cartesian graph is then
differentiated on the open chart target, producing
`chartMetric = graphPullbackBilinForm (fderiv f)`.

The S1 structure `SmoothImmersedRegularGraphEndIdentification` already supplies a genuine local
`C1` diffeomorphism and the exact ambient immersion identity.  The only additional structure in
the paper-facing endpoint is `SmoothEndAtlasCompatibility`: it selects one actual atlas chart in
which that Cartesian parameter is the identity.  No metric equality, Jacobian, area equality, or
integrability statement is accepted as a premise.  From this coordinate compatibility the
module derives the standard intrinsic `riemannianMeasure` identity and a literal end-transport
consumer with no `harea` argument.  The independent invariant-Hessian bridge remains explicit.
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.RegularEndGraphMetricCompatibility

open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.ImmersionGaussTensoriality
open SteklovLean.ImmersionSecondFundamentalFormSymmetry
open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndCoordinateLiteralIntegrability
open SteklovLean.RegularEndCoordinateGradientNorm
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.RegularEndGraphTransportConstructor
open SteklovLean.RegularEndFirstDerivativeCompatibility
open SteklovLean.RegularEndGraphAreaTransport
open SteklovLean.RegularEndSmoothParametrization
open SteklovLean.SecondOrderPre

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ GraphBase H)
  [ChartedSpace H M] [IsManifold I 2 M]

set_option linter.unusedSectionVars false in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
theorem chartMetric_eq_pullbackInnerInCoordinates
    (F : C2Immersion (M := M) I) (c p : M)
    (hp : p ∈ (extChartAt I c).source) (v w : GraphBase) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    chartMetric I c p v w = pullbackInnerInCoordinates F c p v w := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  have hp' : p ∈ (trivializationAt GraphBase (TangentSpace I) c).baseSet := by
    simpa [TangentSpace] using hp
  have h := pullbackInner_trivializationAt F c p hp'
  rw [← h]
  unfold chartMetric metricOn
  rw [hom_trivializationAt_apply]
  change _ = ((ContinuousLinearMap.inCoordinates GraphBase (TangentSpace I)
    (GraphBase →L[ℝ] ℝ) (fun q : M ↦ TangentSpace I q →L[ℝ] ℝ)
    c p c p (pullbackInner F p)) v) w
  unfold ContinuousLinearMap.inCoordinates
  simp only [ContinuousLinearMap.comp_apply]
  have hpChart : p ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using hp
  have hpInner : p ∈ (trivializationAt (GraphBase →L[ℝ] ℝ)
      (fun q : M ↦ TangentSpace I q →L[ℝ] ℝ) c).baseSet := by
    simp [hom_trivializationAt_baseSet, hpChart]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt (GraphBase →L[ℝ] ℝ)
      (fun q : M ↦ TangentSpace I q →L[ℝ] ℝ) c) hpInner]
  rw [hom_trivializationAt_apply]
  change pullbackInner F p (chartFrameFib I c p v) (chartFrameFib I c p w) = _
  rw [pullbackInner_apply]
  simp [pullbackInner, tangentModelEquiv, ContinuousLinearMap.inCoordinates]
  rw [show chartFrameFib I c p v =
      (Trivialization.symmL ℝ (trivializationAt GraphBase (TangentSpace I) c) p) v by
        exact DFunLike.congr_fun (chartFrame_eq_symmL I hpChart) v,
    show chartFrameFib I c p w =
      (Trivialization.symmL ℝ (trivializationAt GraphBase (TangentSpace I) c) p) w by
        exact DFunLike.congr_fun (chartFrame_eq_symmL I hpChart) w]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
theorem chartMetric_eq_graphPullback_of_ambientDifferentialChart_eq
    (F : C2Immersion (M := M) I) (c p : M)
    (f' : GraphBase →L[ℝ] ℝ)
    (hp : p ∈ (extChartAt I c).source)
    (hD : ambientDifferentialChart F c (extChartAt I c p) =
      transportedGraphDifferential f') :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    chartMetric I c p = graphPullbackBilinForm f' := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  ext v w
  rw [chartMetric_eq_pullbackInnerInCoordinates I F c p hp v w]
  unfold pullbackInnerInCoordinates
  have hcoord : ambientDifferentialInCoordinates F c p =
      ambientDifferentialChart F c (extChartAt I c p) := by
    unfold ambientDifferentialChart
    rw [show (extChartAt I c).symm (extChartAt I c p) = p by
      exact (extChartAt I c).left_inv hp]
  rw [hcoord, hD]
  change inner ℝ (graphAmbientToAmbient3CLM (graphDifferential f' v))
      (graphAmbientToAmbient3CLM (graphDifferential f' w)) = _
  change inner ℝ
      (graphAmbientAmbient3LinearIsometryEquiv (graphDifferential f' v))
      (graphAmbientAmbient3LinearIsometryEquiv (graphDifferential f' w)) = _
  rw [graphAmbientAmbient3LinearIsometryEquiv.inner_map_map]
  rfl

/-- The literal Cartesian graph read in the actual ambient three-space. -/
def graphMapAmbient3 (f : GraphBase → ℝ) : GraphBase → Ambient3 :=
  fun y ↦ graphAmbientToAmbient3 (graphMap f y)

theorem hasFDerivAt_graphMapAmbient3
    {f : GraphBase → ℝ} {y : GraphBase} {f' : GraphBase →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' y) :
    HasFDerivAt (graphMapAmbient3 f) (transportedGraphDifferential f') y := by
  change HasFDerivAt (graphAmbientToAmbient3CLM ∘ graphMap f)
    (graphAmbientToAmbient3CLM.comp (graphDifferential f')) y
  exact graphAmbientToAmbient3CLM.hasFDerivAt.comp y (hasFDerivAt_graphMap hf)

/-- The source and coordinate compatibility of an immersed graph end with one actual atlas
chart.  Unlike `EndChartMetricCompatibility`, this contains no metric equality. -/
structure EndChartCompatibility
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) (hf : ContDiff ℝ 1 f)
    (F : C2Immersion (M := M) I)
    (G : ImmersedRegularGraphEndIdentification I hR f F) where
  center : M
  endSet_eq_chartSource : G.endSet = (chartAt H center).source
  chart_coordinates : ∀ p : positiveExteriorCylinderDomain R,
    extChartAt I center (G.chart I hf.continuous p : M) =
      (exteriorBaseCylinderMap hR p.1 : GraphBase)

set_option linter.unusedSectionVars false in
theorem EndChartCompatibility.chartTarget_eq
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 1 f}
    {F : C2Immersion (M := M) I}
    {G : ImmersedRegularGraphEndIdentification I hR f F}
    (C : EndChartCompatibility I hR f hf F G) :
    (extChartAt I C.center).target =
      SteklovLean.RegularEndGraphAreaTransport.positiveGraphBaseExterior R := by
  rw [← image_exteriorBaseCylinderMap_positiveCylinderSet hR]
  ext y
  constructor
  · intro hy
    let x : G.endSet := ⟨(extChartAt I C.center).symm y, by
      rw [C.endSet_eq_chartSource]
      simpa only [extChartAt_source] using (extChartAt I C.center).map_target hy⟩
    let p : positiveExteriorCylinderDomain R := (G.chart I hf.continuous).symm x
    refine ⟨p.1, p.2, ?_⟩
    have hpchart : G.chart I hf.continuous p = x :=
      (G.chart I hf.continuous).apply_symm_apply x
    have hc := C.chart_coordinates p
    rw [hpchart] at hc
    simpa [x] using hc.symm.trans ((extChartAt I C.center).right_inv hy)
  · rintro ⟨p, hp, rfl⟩
    let q : positiveExteriorCylinderDomain R := ⟨p, hp⟩
    have hc := C.chart_coordinates q
    change (exteriorBaseCylinderMap hR q.1 : GraphBase) ∈
      (extChartAt I C.center).target
    rw [← hc]
    exact (extChartAt I C.center).map_source (by
      simpa only [extChartAt_source, ← C.endSet_eq_chartSource] using
        (G.chart I hf.continuous q).2)

set_option linter.unusedSectionVars false in
theorem EndChartCompatibility.immersionInChart_eq_graphMapAmbient3
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 1 f}
    {F : C2Immersion (M := M) I}
    {G : ImmersedRegularGraphEndIdentification I hR f F}
    (C : EndChartCompatibility I hR f hf F G)
    {y : GraphBase} (hy : y ∈ (extChartAt I C.center).target) :
    immersionInChart F C.center y = graphMapAmbient3 f y := by
  have hyImage : y ∈
      (fun p : exteriorCylinderDomain R ↦
        (exteriorBaseCylinderMap hR p : GraphBase)) '' positiveCylinderSet R := by
    rw [image_exteriorBaseCylinderMap_positiveCylinderSet hR]
    rw [← C.chartTarget_eq I]
    exact hy
  rcases hyImage with ⟨p, hp, rfl⟩
  let q : positiveExteriorCylinderDomain R := ⟨p, hp⟩
  have hqSource : (G.chart I hf.continuous q : M) ∈
      (extChartAt I C.center).source := by
    simpa only [extChartAt_source, ← C.endSet_eq_chartSource] using
      (G.chart I hf.continuous q).2
  unfold immersionInChart graphMapAmbient3
  change F.toFun ((extChartAt I C.center).symm
      (exteriorBaseCylinderMap hR p : GraphBase)) =
    graphAmbientToAmbient3
      (graphMap f (exteriorBaseCylinderMap hR p : GraphBase))
  rw [← C.chart_coordinates q]
  rw [(extChartAt I C.center).left_inv hqSource]
  rw [G.immersion_chart I hf.continuous]
  rw [C.chart_coordinates q]
  rfl

set_option linter.unusedSectionVars false in
theorem EndChartCompatibility.ambientDifferentialChart_eq_graphDifferential
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 1 f}
    {F : C2Immersion (M := M) I}
    {G : ImmersedRegularGraphEndIdentification I hR f F}
    (C : EndChartCompatibility I hR f hf F G)
    {y : GraphBase} (hy : y ∈ (extChartAt I C.center).target) :
    ambientDifferentialChart F C.center y =
      transportedGraphDifferential (fderiv ℝ f y) := by
  rw [ambientDifferentialChart_eq_fderivWithin_of_mem_target F C.center hy]
  have heq : immersionInChart F C.center =ᶠ[nhdsWithin y (range I)]
      graphMapAmbient3 f := by
    have htargetOpen : IsOpen (extChartAt I C.center).target := by
      rw [C.chartTarget_eq I]
      exact isOpen_positiveGraphBaseExterior R
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (htargetOpen.mem_nhds hy)] with z hz
    exact C.immersionInChart_eq_graphMapAmbient3 I hz
  rw [heq.fderivWithin_eq_of_mem (extChartAt_target_subset_range C.center hy)]
  rw [fderivWithin_eq_fderiv
    (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range C.center hy))
    (hasFDerivAt_graphMapAmbient3
      ((hf.differentiable (by norm_num)) y).hasFDerivAt).differentiableAt]
  exact (hasFDerivAt_graphMapAmbient3
    ((hf.differentiable (by norm_num)) y).hasFDerivAt).fderiv

set_option linter.style.haveILetI false in
/-- The actual pullback metric and the metric-free atlas compatibility produce the complete
metric compatibility required by the intrinsic-area theorem. -/
def EndChartCompatibility.toEndChartMetricCompatibility
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 1 f}
    {F : C2Immersion (M := M) I}
    {G : ImmersedRegularGraphEndIdentification I hR f F}
    (C : EndChartCompatibility I hR f hf F G) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    SteklovLean.RegularEndGraphAreaTransport.EndChartMetricCompatibility
      I hR f hf F G := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  refine {
    center := C.center
    endSet_eq_chartSource := C.endSet_eq_chartSource
    chart_coordinates := C.chart_coordinates
    chartMetric_eq_graphPullback := ?_ }
  intro y hy
  let p : M := (extChartAt I C.center).symm y
  have hp : p ∈ (extChartAt I C.center).source :=
    (extChartAt I C.center).map_target hy
  apply chartMetric_eq_graphPullback_of_ambientDifferentialChart_eq I F C.center p _ hp
  have hright : extChartAt I C.center p = y :=
    (extChartAt I C.center).right_inv hy
  rw [hright]
  exact C.ambientDifferentialChart_eq_graphDifferential I hy

/-- Compatibility of the genuine smooth Cartesian parameter with one actual atlas chart.  The
local-diffeomorphism property and immersion identity are already fields/theorems of `G`; this
structure only selects the atlas chart in which that Cartesian parameter is the identity. -/
structure SmoothEndAtlasCompatibility
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) (hf : ContDiff ℝ 2 f)
    (F : C2Immersion (M := M) I)
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F) where
  center : M
  endSet_eq_chartSource : G.toImmersed.endSet = (chartAt H center).source
  chart_cartesianParam : ∀ x : positiveExteriorBase R,
    extChartAt I center (G.cartesianParam I x) = (x : GraphBase)

/-- The S1 smooth Cartesian parameter and its exact atlas reading give the metric-free chart
compatibility used above. -/
def SmoothEndAtlasCompatibility.toEndChartCompatibility
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndAtlasCompatibility I hR f hf F G) :
    EndChartCompatibility I hR f (hf.of_le (by norm_num)) F G.toImmersed where
  center := A.center
  endSet_eq_chartSource := A.endSet_eq_chartSource
  chart_coordinates p := by
    let x : positiveExteriorBase R := positiveExteriorBaseHomeomorph hR p
    calc
      extChartAt I A.center (G.toImmersed.chart I hf.continuous p : M) =
          extChartAt I A.center (G.cartesianParam I x) := by
            rw [show G.cartesianParam I x =
                (G.toImmersed.chart I hf.continuous p : M) by
              exact G.cartesianParam_baseMap I p]
      _ = (x : GraphBase) := A.chart_cartesianParam x
      _ = (exteriorBaseCylinderMap hR p.1 : GraphBase) := rfl

set_option linter.style.haveILetI false in
/-- The standard intrinsic area identity follows from the smooth immersed end plus its atlas
coordinate compatibility.  Neither a metric equality nor a measure equality is an input. -/
theorem SmoothEndAtlasCompatibility.riemannianMeasure_restrict_eq_map_geometricArea
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndAtlasCompatibility I hR f hf F G) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (riemannianMeasure (M := M) I (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis).restrict G.toImmersed.endSet =
      Measure.map
        (fun p : positiveExteriorCylinderDomain R ↦
          (G.toImmersed.chart I hf.continuous p : M))
        (positiveLiteralGraphGeometricAreaMeasure hR f) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  let C := A.toEndChartCompatibility I
  let D := C.toEndChartMetricCompatibility I
  exact D.riemannianMeasure_restrict_eq_map_geometricArea I

set_option linter.style.haveILetI false in
/-- Paper-shaped consumer: for S1's genuine smooth end, exact atlas-coordinate compatibility
removes both the former tangent-range input and the former area-equality input.  The independent
invariant-Hessian bridge remains explicit. -/
def SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_atlasCompatibility
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F)
    (A : SmoothEndAtlasCompatibility I hR f hf F G) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (cov : CovariantDerivative I GraphBase (fun p : M ↦ TangentSpace I p))
      (hE : Module.finrank ℝ GraphBase = 2) (i : Fin 3),
      (∀ p : positiveExteriorCylinderDomain R,
        ((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i)
            (G.toImmersed.chart I hf.continuous p : M) : ℝ) : ℂ) =
          exteriorCoordinateHessianNorm hR f hf i p) →
      LiteralGraphEndTransport I (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis hR f (immersionPlanarRadius F)
        (fun p ↦ ((F.immersionCoordinate i p : ℝ) : ℂ))
        (fun p ↦ ((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ))
        (fun p ↦ ((hessianHilbertSchmidtNorm I hE cov
          (F.immersionCoordinate i) p : ℝ) : ℂ))
        (exteriorCoordinateValue hR f i)
        (exteriorCoordinateGradientNorm hR f i)
        (exteriorCoordinateHessianNorm hR f hf i) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro cov hE i hhessian
  exact G.toLiteralGraphEndTransport I (volume : Measure GraphBase)
    polarCoordinateOrthonormalBasis.toBasis cov hE i
    (A.riemannianMeasure_restrict_eq_map_geometricArea I) hhessian

end SteklovLean.RegularEndGraphMetricCompatibility

section AxiomCheck

/-- info: 'SteklovLean.RegularEndGraphMetricCompatibility.chartMetric_eq_pullbackInnerInCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphMetricCompatibility.chartMetric_eq_pullbackInnerInCoordinates

/-- info: 'SteklovLean.RegularEndGraphMetricCompatibility.chartMetric_eq_graphPullback_of_ambientDifferentialChart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphMetricCompatibility.chartMetric_eq_graphPullback_of_ambientDifferentialChart_eq

/-- info: 'SteklovLean.RegularEndGraphMetricCompatibility.EndChartCompatibility.ambientDifferentialChart_eq_graphDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphMetricCompatibility.EndChartCompatibility.ambientDifferentialChart_eq_graphDifferential

/-- info: 'SteklovLean.RegularEndGraphMetricCompatibility.EndChartCompatibility.toEndChartMetricCompatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphMetricCompatibility.EndChartCompatibility.toEndChartMetricCompatibility

/-- info: 'SteklovLean.RegularEndGraphMetricCompatibility.SmoothEndAtlasCompatibility.toEndChartCompatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphMetricCompatibility.SmoothEndAtlasCompatibility.toEndChartCompatibility

/-- info: 'SteklovLean.RegularEndGraphMetricCompatibility.SmoothEndAtlasCompatibility.riemannianMeasure_restrict_eq_map_geometricArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphMetricCompatibility.SmoothEndAtlasCompatibility.riemannianMeasure_restrict_eq_map_geometricArea

/-- info: 'SteklovLean.RegularEndGraphMetricCompatibility.SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_atlasCompatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphMetricCompatibility.SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_atlasCompatibility

end AxiomCheck
