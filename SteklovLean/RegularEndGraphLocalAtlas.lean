module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndGraphMetricCompatibility

@[expose] public section

/-!
# Local atlas compatibility for a smooth regular graph end

The Cartesian parameter of a smooth regular graph end is a genuine local diffeomorphism, but
that fact does not imply that one pre-existing `chartAt` covers the whole non-compact end.  This
module replaces that global requirement by a countable cover by adapted atlas patches.  The
patch data contain only open-set and coordinate compatibility: metric, Jacobian, and measure
identities are derived.
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff Manifold RealInnerProductSpace ENNReal

noncomputable section

namespace SteklovLean.RegularEndGraphLocalAtlas

open SteklovLean
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.ImmersionGaussTensoriality
open SteklovLean.ImmersionSecondFundamentalFormSymmetry
open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndGraphAreaTransport
open SteklovLean.RegularEndGraphMetricCompatibility
open SteklovLean.RegularEndSmoothParametrization
open SteklovLean.RegularEndFirstDerivativeCompatibility
open SteklovLean.RegularEndCoordinateLiteralIntegrability
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.GraphInducedAreaBridge
open SteklovLean.RegularEndCoordinateGradientNorm
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.RegularEndGraphTransportConstructor
open SteklovLean.SecondOrderPre

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ GraphBase H)
  [ChartedSpace H M] [IsManifold I 2 M]

/-- A countable cover by actual atlas charts adapted to the Cartesian end parameter.  Unlike
`SmoothEndAtlasCompatibility`, no single chart is required to contain the end and no chart
source is required to equal the end.  The fields contain no metric, determinant, Jacobian, or
measure equality. -/
structure SmoothEndLocalAtlasCompatibility
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) (hf : ContDiff ℝ 2 f)
    (F : C2Immersion (M := M) I)
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F) where
  patch : ℕ → Set (positiveExteriorBase R)
  patch_open : ∀ n, IsOpen (patch n)
  patch_cover : ⋃ n, patch n = Set.univ
  center : ℕ → M
  cartesianParam_mem_source : ∀ n x, x ∈ patch n →
    G.cartesianParam I x ∈ (chartAt H (center n)).source
  chart_cartesianParam : ∀ n x, x ∈ patch n →
    extChartAt I (center n) (G.cartesianParam I x) = (x : GraphBase)

/-- The ambient Cartesian realization of one local patch. -/
def SmoothEndLocalAtlasCompatibility.basePatch
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G) (n : ℕ) : Set GraphBase :=
  Subtype.val '' A.patch n

/-- The corresponding patch on the immersed end. -/
def SmoothEndLocalAtlasCompatibility.endPatch
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G) (n : ℕ) : Set M :=
  G.cartesianParam I '' A.patch n

theorem SmoothEndLocalAtlasCompatibility.basePatch_open
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G) (n : ℕ) :
    IsOpen (A.basePatch I n) := by
  exact (isOpen_positiveExteriorBase_set R).isOpenMap_subtype_val _ (A.patch_open n)

theorem SmoothEndLocalAtlasCompatibility.endPatch_open
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G) (n : ℕ) :
    IsOpen (A.endPatch I n) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  exact G.cartesianParam_isLocalDiffeomorph.isOpenMap _ (A.patch_open n)

theorem SmoothEndLocalAtlasCompatibility.basePatch_cover
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G) :
    ⋃ n, A.basePatch I n = SteklovLean.RegularEndGraphAreaTransport.positiveGraphBaseExterior R := by
  ext y
  constructor
  · simp only [mem_iUnion, SmoothEndLocalAtlasCompatibility.basePatch, mem_image]
    rintro ⟨n, x, -, rfl⟩
    exact x.2
  · intro hy
    let x : positiveExteriorBase R := ⟨y, hy⟩
    have hx : x ∈ ⋃ n, A.patch n := by rw [A.patch_cover]; trivial
    simp only [mem_iUnion] at hx ⊢
    rcases hx with ⟨n, hn⟩
    exact ⟨n, x, hn, rfl⟩

theorem SmoothEndLocalAtlasCompatibility.endPatch_cover
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G) :
    ⋃ n, A.endPatch I n = G.toImmersed.endSet := by
  ext p
  constructor
  · simp only [mem_iUnion, SmoothEndLocalAtlasCompatibility.endPatch, mem_image]
    rintro ⟨n, x, -, rfl⟩
    unfold SmoothImmersedRegularGraphEndIdentification.cartesianParam
    exact (G.toImmersed.chart I hf.continuous
      ((positiveExteriorBaseHomeomorph hR).symm x)).2
  · intro hp
    let q : G.toImmersed.endSet := ⟨p, hp⟩
    let z : positiveExteriorCylinderDomain R :=
      (G.toImmersed.chart I hf.continuous).symm q
    let x : positiveExteriorBase R := positiveExteriorBaseHomeomorph hR z
    have hx : x ∈ ⋃ n, A.patch n := by rw [A.patch_cover]; trivial
    simp only [mem_iUnion, SmoothEndLocalAtlasCompatibility.endPatch, mem_image] at hx ⊢
    rcases hx with ⟨n, hn⟩
    refine ⟨n, x, hn, ?_⟩
    calc
      G.cartesianParam I x =
          (G.toImmersed.chart I hf.continuous z : M) :=
        G.cartesianParam_baseMap I z
      _ = q := congrArg Subtype.val
        ((G.toImmersed.chart I hf.continuous).apply_symm_apply q)
      _ = p := rfl

theorem SmoothEndLocalAtlasCompatibility.immersionInChart_eq_graphMapAmbient3
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    immersionInChart F (A.center n) (x : GraphBase) = graphMapAmbient3 f x := by
  have hsource := A.cartesianParam_mem_source n x hx
  unfold immersionInChart graphMapAmbient3
  change F.toFun ((extChartAt I (A.center n)).symm (x : GraphBase)) =
    graphAmbientToAmbient3 (graphMap f x)
  have hinv : (extChartAt I (A.center n)).symm (x : GraphBase) =
      G.cartesianParam I x := by
    rw [← A.chart_cartesianParam n x hx]
    exact (extChartAt I (A.center n)).left_inv (by
      simpa only [extChartAt_source] using hsource)
  rw [hinv]
  exact G.immersion_cartesianParam I x

set_option linter.style.haveILetI false in
theorem SmoothEndLocalAtlasCompatibility.ambientDifferentialChart_eq_graphDifferential
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    ambientDifferentialChart F (A.center n) x =
      transportedGraphDifferential (fderiv ℝ f x) := by
  have hy : (x : GraphBase) ∈ (extChartAt I (A.center n)).target := by
    rw [← A.chart_cartesianParam n x hx]
    exact (extChartAt I (A.center n)).map_source (by
      simpa only [extChartAt_source] using A.cartesianParam_mem_source n x hx)
  rw [ambientDifferentialChart_eq_fderivWithin_of_mem_target F (A.center n) hy]
  have hbaseOpen : IsOpen (A.basePatch I n) := A.basePatch_open I n
  have hxbase : (x : GraphBase) ∈ A.basePatch I n := ⟨x, hx, rfl⟩
  have heq : immersionInChart F (A.center n) =ᶠ[nhdsWithin (x : GraphBase) (range I)]
      graphMapAmbient3 f := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hbaseOpen.mem_nhds hxbase)] with y hy'
    rcases hy' with ⟨z, hz, rfl⟩
    exact A.immersionInChart_eq_graphMapAmbient3 I n z hz
  rw [heq.fderivWithin_eq_of_mem (extChartAt_target_subset_range (A.center n) hy)]
  rw [fderivWithin_eq_fderiv
    (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range (A.center n) hy))
    (hasFDerivAt_graphMapAmbient3
      ((hf.differentiable (by norm_num)) x).hasFDerivAt).differentiableAt]
  exact (hasFDerivAt_graphMapAmbient3
    ((hf.differentiable (by norm_num)) x).hasFDerivAt).fderiv

set_option linter.style.haveILetI false in
theorem SmoothEndLocalAtlasCompatibility.chartMetric_eq_graphPullback
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    chartMetric I (A.center n) (G.cartesianParam I x) =
      graphPullbackBilinForm (fderiv ℝ f x) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  have hp : G.cartesianParam I x ∈ (extChartAt I (A.center n)).source := by
    simpa only [extChartAt_source] using A.cartesianParam_mem_source n x hx
  apply chartMetric_eq_graphPullback_of_ambientDifferentialChart_eq I F
    (A.center n) (G.cartesianParam I x) _ hp
  rw [A.chart_cartesianParam n x hx]
  exact A.ambientDifferentialChart_eq_graphDifferential I n x hx

set_option linter.style.haveILetI false in
/-- On every adapted local patch, the actual intrinsic chart density is the literal graph
`sqrt(det g)` density. -/
theorem SmoothEndLocalAtlasCompatibility.chartDensity_eq_graphDensity
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    riemannianChartDensity I polarCoordinateOrthonormalBasis.toBasis
        (A.center n) (x : GraphBase) =
      (graphCartesianCoordinateAreaDensityNNReal f x : ENNReal) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  have hy : (x : GraphBase) ∈ (extChartAt I (A.center n)).target := by
    rw [← A.chart_cartesianParam n x hx]
    exact (extChartAt I (A.center n)).map_source (by
      simpa only [extChartAt_source] using A.cartesianParam_mem_source n x hx)
  rw [riemannianChartDensity_of_mem I polarCoordinateOrthonormalBasis.toBasis
    (A.center n) hy]
  have hinv : (extChartAt I (A.center n)).symm (x : GraphBase) =
      G.cartesianParam I x := by
    rw [← A.chart_cartesianParam n x hx]
    exact (extChartAt I (A.center n)).left_inv (by
      simpa only [extChartAt_source] using A.cartesianParam_mem_source n x hx)
  rw [hinv, chartGram, A.chartMetric_eq_graphPullback I n x hx]
  change ENNReal.ofReal (Real.sqrt ((LinearMap.BilinForm.toMatrix
    polarCoordinateOrthonormalBasis.toBasis
    (graphPullbackBilinForm (fderiv ℝ f x))).det)) = _
  rw [sqrt_graphPullbackBilinForm_toMatrix_det_cartesian_of_fderiv]
  unfold graphCartesianCoordinateAreaDensityNNReal
  rw [ENNReal.coe_nnreal_eq]
  congr 1
  exact (Real.coe_toNNReal _ (by
    unfold graphCartesianCoordinateAreaDensity
    positivity)).symm

set_option linter.style.haveILetI false in
/-- The coordinate measure on each adapted patch is the literal graph-area measure.  This is a
derived density identity, not a Jacobian or measure premise. -/
theorem SmoothEndLocalAtlasCompatibility.coordinateMeasure_restrict_basePatch
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G) (n : ℕ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    (volume.withDensity
      (riemannianChartDensity I polarCoordinateOrthonormalBasis.toBasis (A.center n))).restrict
        (A.basePatch I n) =
      (graphCartesianCoordinateAreaMeasure f).restrict (A.basePatch I n) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hpMeas : MeasurableSet (A.basePatch I n) := (A.basePatch_open I n).measurableSet
  have hinter : MeasurableSet (s ∩ A.basePatch I n) := hs.inter hpMeas
  rw [withDensity_apply _ hinter]
  unfold graphCartesianCoordinateAreaMeasure
  rw [withDensity_apply _ hinter]
  apply setLIntegral_congr_fun hinter
  intro y hy
  rcases hy.2 with ⟨x, hx, rfl⟩
  exact A.chartDensity_eq_graphDensity I n x hx

set_option linter.style.haveILetI false in
/-- Local intrinsic area transport on an adapted patch, expressed without the quotient-cylinder
normalization.  The chart inverse transports the already proved graph-area density to the actual
surface patch. -/
theorem SmoothEndLocalAtlasCompatibility.riemannianMeasure_restrict_endPatch_eq
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G) (n : ℕ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (riemannianMeasure (M := M) I (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis).restrict (A.endPatch I n) =
      Measure.map (chartPull I (A.center n))
        ((graphCartesianCoordinateAreaMeasure f).restrict (A.basePatch I n)) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  let c := A.center n
  let U := A.basePatch I n
  let V := A.endPatch I n
  let η := volume.withDensity
    (riemannianChartDensity I polarCoordinateOrthonormalBasis.toBasis c)
  have hVopen : IsOpen V := A.endPatch_open I n
  have hVmeas : MeasurableSet V := hVopen.measurableSet
  have hVsub : V ⊆ (chartAt H c).source := by
    rintro p ⟨x, hx, rfl⟩
    exact A.cartesianParam_mem_source n x hx
  have hpre : chartPull I c ⁻¹' V ∩ (extChartAt I c).target = U := by
    ext y
    constructor
    · rintro ⟨hyV, hyt⟩
      rcases hyV with ⟨x, hx, hxy⟩
      have hcp : chartPull I c y = (extChartAt I c).symm y := chartPull_eqOn c hyt
      have hyEq : y = (x : GraphBase) := by
        rw [hcp] at hxy
        have := congrArg (fun p : M ↦ extChartAt I c p) hxy
        rw [(extChartAt I c).right_inv hyt,
          A.chart_cartesianParam n x hx] at this
        exact this.symm
      exact hyEq.symm ▸ ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hs := A.cartesianParam_mem_source n x hx
      have ht : (x : GraphBase) ∈ (extChartAt I c).target := by
        rw [← A.chart_cartesianParam n x hx]
        exact (extChartAt I c).map_source (by simpa only [extChartAt_source] using hs)
      refine ⟨?_, ht⟩
      refine ⟨x, hx, ?_⟩
      rw [chartPull_eqOn c ht]
      rw [← A.chart_cartesianParam n x hx]
      exact ((extChartAt I c).left_inv (by simpa only [extChartAt_source] using hs)).symm
  calc
    (riemannianMeasure (M := M) I (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis).restrict V =
      ((riemannianMeasure (M := M) I (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis).restrict
          (chartAt H c).source).restrict V := by
            rw [Measure.restrict_restrict hVmeas]
            congr 1
            exact (Set.inter_eq_left.mpr hVsub).symm
    _ = (chartPullback I c η).restrict V := by
      rw [riemannianMeasure_restrict]
      rw [← chartPullback_eq]
      rw [RefIcc.chartPullback_restrict_self]
    _ = Measure.map (chartPull I c) (η.restrict U) := by
      unfold chartPullback
      rw [Measure.restrict_map (measurable_chartPull c) hVmeas]
      rw [Measure.restrict_restrict ((measurable_chartPull c) hVmeas), hpre]
    _ = Measure.map (chartPull I c)
        ((graphCartesianCoordinateAreaMeasure f).restrict U) := by
      rw [A.coordinateMeasure_restrict_basePatch I n]

/-- The Cartesian base map used by the local cover, now viewed in the ambient model space. -/
def positiveExteriorBaseValMap {R : ℝ} (hR : 0 < R) :
    positiveExteriorCylinderDomain R → GraphBase :=
  fun p ↦ (positiveExteriorBaseMap hR p : GraphBase)

theorem measurableEmbedding_positiveExteriorBaseValMap {R : ℝ} (hR : 0 < R) :
    MeasurableEmbedding (positiveExteriorBaseValMap hR) := by
  have hemb : Topology.IsEmbedding (positiveExteriorBaseValMap hR) :=
    (isOpen_positiveExteriorBase_set R).isOpenEmbedding_subtypeVal.isEmbedding.comp
      (positiveExteriorBaseHomeomorph hR).isEmbedding
  apply hemb.measurableEmbedding
  have hrange : Set.range (positiveExteriorBaseValMap hR) =
      SteklovLean.RegularEndGraphAreaTransport.positiveGraphBaseExterior R := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact (positiveExteriorBaseMap hR p).2
    · intro hy
      let x : positiveExteriorBase R := ⟨y, hy⟩
      refine ⟨(positiveExteriorBaseHomeomorph hR).symm x, ?_⟩
      unfold positiveExteriorBaseValMap positiveExteriorBaseMap
      exact congrArg Subtype.val ((positiveExteriorBaseHomeomorph hR).apply_symm_apply x)
  rw [hrange]
  exact (isOpen_positiveGraphBaseExterior R).measurableSet

theorem SmoothImmersedRegularGraphEndIdentification.cartesianParam_injective
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F) :
    Function.Injective (G.cartesianParam I) := by
  intro x y hxy
  have hsub :
      G.toImmersed.chart I hf.continuous ((positiveExteriorBaseHomeomorph hR).symm x) =
        G.toImmersed.chart I hf.continuous ((positiveExteriorBaseHomeomorph hR).symm y) :=
    Subtype.ext hxy
  have hcyl := (G.toImmersed.chart I hf.continuous).injective hsub
  exact (positiveExteriorBaseHomeomorph hR).symm.injective hcyl

theorem SmoothEndLocalAtlasCompatibility.base_preimage_eq_end_preimage
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G) (n : ℕ) :
    positiveExteriorBaseValMap hR ⁻¹' A.basePatch I n =
      (fun p : positiveExteriorCylinderDomain R ↦
        (G.toImmersed.chart I hf.continuous p : M)) ⁻¹' A.endPatch I n := by
  ext p
  let x : positiveExteriorBase R := positiveExteriorBaseHomeomorph hR p
  have hbase : positiveExteriorBaseValMap hR p = (x : GraphBase) := rfl
  have hchart : (G.toImmersed.chart I hf.continuous p : M) = G.cartesianParam I x := by
    exact (G.cartesianParam_baseMap I p).symm
  rw [mem_preimage, mem_preimage, hbase, hchart]
  constructor
  · rintro ⟨z, hz, hzval⟩
    have hzx : z = x := Subtype.ext hzval
    exact ⟨x, hzx ▸ hz, rfl⟩
  · rintro ⟨z, hz, hzP⟩
    have hzx : z = x :=
      SteklovLean.RegularEndGraphLocalAtlas.SmoothImmersedRegularGraphEndIdentification.cartesianParam_injective
        I G hzP
    exact ⟨x, hzx ▸ hz, rfl⟩

set_option linter.style.haveILetI false in
/-- The quotient-cylinder geometric area gives the same restriction on every local end patch.
All normalization and restriction identities are derived from the previously proved global
Cartesian change of variables. -/
theorem SmoothEndLocalAtlasCompatibility.riemannianMeasure_restrict_endPatch_eq_map
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G) (n : ℕ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (riemannianMeasure (M := M) I (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis).restrict (A.endPatch I n) =
      (Measure.map
        (fun p : positiveExteriorCylinderDomain R ↦
          (G.toImmersed.chart I hf.continuous p : M))
        (positiveLiteralGraphGeometricAreaMeasure hR f)).restrict (A.endPatch I n) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  let ν := positiveLiteralGraphGeometricAreaMeasure hR f
  let baseMap := positiveExteriorBaseValMap hR
  let chartMap : positiveExteriorCylinderDomain R → M := fun p ↦
    (G.toImmersed.chart I hf.continuous p : M)
  let U := A.basePatch I n
  let V := A.endPatch I n
  have hbaseEmb : MeasurableEmbedding baseMap :=
    measurableEmbedding_positiveExteriorBaseValMap hR
  have hbase : Measure.map baseMap ν =
      (graphCartesianCoordinateAreaMeasure f).restrict
        (positiveGraphBaseExterior R) := by
    exact map_positiveExteriorBaseMap_geometricGraphArea hR (hf.of_le (by norm_num))
  have hbasePres : MeasurePreserving baseMap ν
      ((graphCartesianCoordinateAreaMeasure f).restrict
        (positiveGraphBaseExterior R)) := ⟨hbaseEmb.measurable, hbase⟩
  have hUmeas : MeasurableSet U := (A.basePatch_open I n).measurableSet
  have hUsub : U ⊆ positiveGraphBaseExterior R := by
    rintro y ⟨x, -, rfl⟩
    exact x.2
  have hbaseLocal := hbasePres.restrict_preimage_emb hbaseEmb U
  have hbaseLocalMap : Measure.map baseMap (ν.restrict (baseMap ⁻¹' U)) =
      (graphCartesianCoordinateAreaMeasure f).restrict U := by
    rw [hbaseLocal.map_eq]
    rw [Measure.restrict_restrict hUmeas]
    congr 1
    exact Set.inter_eq_left.mpr hUsub
  have hchartEmb : MeasurableEmbedding chartMap := by
    exact (MeasurableEmbedding.subtype_coe G.toImmersed.endSet_open.measurableSet).comp
      (G.toImmersed.chart I hf.continuous).measurableEmbedding
  have hVmeas : MeasurableSet V := (A.endPatch_open I n).measurableSet
  have hpre : baseMap ⁻¹' U = chartMap ⁻¹' V :=
    A.base_preimage_eq_end_preimage I n
  have hfun : ∀ p ∈ baseMap ⁻¹' U,
      chartPull I (A.center n) (baseMap p) = chartMap p := by
    intro p hp
    let x : positiveExteriorBase R := positiveExteriorBaseHomeomorph hR p
    have hxbase : baseMap p = (x : GraphBase) := rfl
    have hx : x ∈ A.patch n := by
      rw [mem_preimage, hxbase] at hp
      rcases hp with ⟨z, hz, hzval⟩
      exact (Subtype.ext hzval) ▸ hz
    have ht : (x : GraphBase) ∈ (extChartAt I (A.center n)).target := by
      rw [← A.chart_cartesianParam n x hx]
      exact (extChartAt I (A.center n)).map_source (by
        simpa only [extChartAt_source] using A.cartesianParam_mem_source n x hx)
    rw [hxbase, chartPull_eqOn (A.center n) ht]
    rw [← A.chart_cartesianParam n x hx]
    rw [(extChartAt I (A.center n)).left_inv (by
      simpa only [extChartAt_source] using A.cartesianParam_mem_source n x hx)]
    exact G.cartesianParam_baseMap I p
  have hmapLocal : Measure.map (chartPull I (A.center n))
      ((graphCartesianCoordinateAreaMeasure f).restrict U) =
      Measure.map chartMap (ν.restrict (chartMap ⁻¹' V)) := by
    rw [← hbaseLocalMap]
    rw [Measure.map_map (measurable_chartPull (A.center n)) hbaseEmb.measurable]
    rw [← hpre]
    exact Measure.map_congr (by
      filter_upwards [ae_restrict_mem ((hbaseEmb.measurable hUmeas))] with p hp
      exact hfun p hp)
  have hchartPres : MeasurePreserving chartMap ν (Measure.map chartMap ν) :=
    ⟨hchartEmb.measurable, rfl⟩
  calc
    (riemannianMeasure (M := M) I (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis).restrict V =
      Measure.map (chartPull I (A.center n))
        ((graphCartesianCoordinateAreaMeasure f).restrict U) :=
          A.riemannianMeasure_restrict_endPatch_eq I n
    _ = Measure.map chartMap (ν.restrict (chartMap ⁻¹' V)) := hmapLocal
    _ = (Measure.map chartMap ν).restrict V :=
      (hchartPres.restrict_preimage_emb hchartEmb V).map_eq

set_option linter.style.haveILetI false in
/-- The countable local equalities glue to the exact global end-area identity.  This eliminates
the former requirement that the whole end be one `chartAt` source. -/
theorem SmoothEndLocalAtlasCompatibility.riemannianMeasure_restrict_eq_map_geometricArea
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G) :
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
  let μM := riemannianMeasure (M := M) I (volume : Measure GraphBase)
    polarCoordinateOrthonormalBasis.toBasis
  let ν := positiveLiteralGraphGeometricAreaMeasure hR f
  let chartMap : positiveExteriorCylinderDomain R → M := fun p ↦
    (G.toImmersed.chart I hf.continuous p : M)
  let νM := Measure.map chartMap ν
  have hlocal : ∀ n, μM.restrict (A.endPatch I n) =
      νM.restrict (A.endPatch I n) := by
    intro n
    exact A.riemannianMeasure_restrict_endPatch_eq_map I n
  have hglue : μM.restrict G.toImmersed.endSet =
      νM.restrict G.toImmersed.endSet := by
    have h := (Measure.restrict_iUnion_congr (μ := μM) (ν := νM)).2 hlocal
    rw [A.endPatch_cover I] at h
    exact h
  have hchartEmb : MeasurableEmbedding chartMap := by
    exact (MeasurableEmbedding.subtype_coe G.toImmersed.endSet_open.measurableSet).comp
      (G.toImmersed.chart I hf.continuous).measurableEmbedding
  have hsupport : ∀ᵐ p ∂νM, p ∈ G.toImmersed.endSet := by
    rw [hchartEmb.ae_map_iff]
    exact Filter.Eventually.of_forall fun p ↦
      (G.toImmersed.chart I hf.continuous p).2
  exact hglue.trans (Measure.restrict_eq_self_of_ae_mem hsupport)

set_option linter.style.haveILetI false in
/-- Paper-facing constructor with global single-chart compatibility replaced by the countable
local adapted-atlas cover.  No metric, Jacobian, area, or measure identity is an argument. -/
def SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_localAtlas
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F)
    (A : SmoothEndLocalAtlasCompatibility I hR f hf F G) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (cov : CovariantDerivative I GraphBase (fun p : M ↦ TangentSpace I p))
      (hE : Module.finrank ℝ GraphBase = 2) (i : Fin 3),
      (∀ p : positiveExteriorCylinderDomain R,
        ((SecondOrderPre.hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i)
            (G.toImmersed.chart I hf.continuous p : M) : ℝ) : ℂ) =
          exteriorCoordinateHessianNorm hR f hf i p) →
      LiteralGraphEndTransport I (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis hR f (immersionPlanarRadius F)
        (fun p ↦ ((F.immersionCoordinate i p : ℝ) : ℂ))
        (fun p ↦ ((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ))
        (fun p ↦ ((SecondOrderPre.hessianHilbertSchmidtNorm I hE cov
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

end SteklovLean.RegularEndGraphLocalAtlas

section AxiomCheck

/-- info: 'SteklovLean.RegularEndGraphLocalAtlas.SmoothEndLocalAtlasCompatibility.ambientDifferentialChart_eq_graphDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphLocalAtlas.SmoothEndLocalAtlasCompatibility.ambientDifferentialChart_eq_graphDifferential

/-- info: 'SteklovLean.RegularEndGraphLocalAtlas.SmoothEndLocalAtlasCompatibility.chartMetric_eq_graphPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphLocalAtlas.SmoothEndLocalAtlasCompatibility.chartMetric_eq_graphPullback

/-- info: 'SteklovLean.RegularEndGraphLocalAtlas.SmoothEndLocalAtlasCompatibility.riemannianMeasure_restrict_endPatch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphLocalAtlas.SmoothEndLocalAtlasCompatibility.riemannianMeasure_restrict_endPatch_eq

/-- info: 'SteklovLean.RegularEndGraphLocalAtlas.SmoothEndLocalAtlasCompatibility.riemannianMeasure_restrict_endPatch_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphLocalAtlas.SmoothEndLocalAtlasCompatibility.riemannianMeasure_restrict_endPatch_eq_map

/-- info: 'SteklovLean.RegularEndGraphLocalAtlas.SmoothEndLocalAtlasCompatibility.riemannianMeasure_restrict_eq_map_geometricArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphLocalAtlas.SmoothEndLocalAtlasCompatibility.riemannianMeasure_restrict_eq_map_geometricArea

/-- info: 'SteklovLean.RegularEndGraphLocalAtlas.SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_localAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphLocalAtlas.SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_localAtlas

end AxiomCheck
