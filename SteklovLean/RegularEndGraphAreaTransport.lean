module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndGraphTransportConstructor
public import SteklovLean.GraphIntrinsicRiemannianMeasure
public import SteklovLean.QuotientCylinderChangeOfVariables

@[expose] public section

/-!
# Intrinsic area transport for a literal regular graph end

This module removes the measure-equality premise from the paper-facing regular-end constructor
when the graph end is represented by one actual atlas chart.  It proves two separate facts.

* Probability Haar measure on `AddCircle (2π)`, scaled by the already audited factor `2π`,
  pushes from the positive logarithmic cylinder to the exact Cartesian graph-area measure on
  `{x | R < ‖x‖ ∧ 1 < ‖x‖}`.
* If the metric read in the actual end chart is the Euclidean graph pullback metric
  `I + Df ⊗ Df`, the chart formula for the repository's intrinsic `riemannianMeasure` gives the
  exact end-area identity required by `LiteralGraphEndTransport`.

No equality of measures is assumed.  The residual geometric seam is the source-shaped
`EndChartMetricCompatibility`: the end must be one actual atlas chart, and its chart metric must
be proved equal to the graph pullback metric.  This is a differentiable metric-transport theorem,
not a disguised integrability or volume premise.  A future generic naturality theorem for the
project's custom `riemannianMeasure` would let the same argument use an arbitrary end
diffeomorphism instead of a single atlas chart.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace SteklovLean.RegularEndGraphAreaTransport

open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndCoordinateLiteralIntegrability
open SteklovLean.RegularEndWeightedTransport
open SteklovLean.GraphInducedAreaBridge
open SteklovLean.QuotientCylinderChangeOfVariables
open SteklovLean.RegularEndGraph

def positiveCylinderSet (R : ℝ) : Set (exteriorCylinderDomain R) :=
  {p | 0 < (p.1.1 : ℝ)}

def exteriorCylinderFlatInclusion (R : ℝ) :
    exteriorCylinderDomain R → ℝ × AddCircle (2 * Real.pi) :=
  fun p ↦ ((p.1.1 : ℝ), p.2)

theorem measurableEmbedding_exteriorCylinderFlatInclusion (R : ℝ) :
    MeasurableEmbedding (exteriorCylinderFlatInclusion R) := by
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap
    MeasurableEmbedding.id

theorem flatInclusion_comp_positiveSubtype (R : ℝ) :
    exteriorCylinderFlatInclusion R ∘
      (Subtype.val : positiveExteriorCylinderDomain R → exteriorCylinderDomain R) =
        positiveExteriorCylinderFlatInclusion R := rfl

theorem range_positiveExteriorCylinderFlatInclusion (R : ℝ) :
    Set.range (positiveExteriorCylinderFlatInclusion R) =
      (Set.Ioi (Real.log R) ∩ Set.Ioi 0) ×ˢ Set.univ := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.1.1.2, q.2⟩, Set.mem_univ _⟩
  · rintro ⟨⟨hlog, hpos⟩, hp⟩
    exact ⟨⟨⟨⟨p.1, hlog⟩, p.2⟩, hpos⟩, rfl⟩

theorem image_exteriorCylinderFlatInclusion_positiveCylinderSet (R : ℝ) :
    exteriorCylinderFlatInclusion R '' positiveCylinderSet R =
      (Set.Ioi (Real.log R) ∩ Set.Ioi 0) ×ˢ Set.univ := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q.1.2, hq⟩, Set.mem_univ _⟩
  · rintro ⟨⟨hlog, hpos⟩, hp⟩
    exact ⟨⟨⟨p.1, hlog⟩, p.2⟩, hpos, rfl⟩

theorem map_positiveExteriorCylinderFlatInclusion_productMeasure (R : ℝ) :
    Measure.map (positiveExteriorCylinderFlatInclusion R)
        (positiveExteriorCylinderProductMeasure R) =
      ((volume.restrict (Set.Ioi 0)).prod AddCircle.haarAddCircle).restrict
        ((Set.Ioi (Real.log R) ∩ Set.Ioi 0) ×ˢ Set.univ) := by
  unfold positiveExteriorCylinderProductMeasure
  rw [(measurableEmbedding_positiveExteriorCylinderFlatInclusion R).map_comap,
    range_positiveExteriorCylinderFlatInclusion]

set_option linter.style.haveILetI false in
theorem measurePreserving_exteriorCylinderFlatInclusion (R : ℝ) :
    MeasurePreserving (exteriorCylinderFlatInclusion R)
      (exteriorCylinderProductMeasure R)
      ((volume.restrict (Set.Ioi (Real.log R))).prod
        (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))) := by
  letI : LocallyCompactSpace (Set.Ioi (Real.log R)) :=
    isOpen_Ioi.locallyCompactSpace
  letI : IsFiniteMeasureOnCompacts
      (Measure.comap (fun t : Set.Ioi (Real.log R) ↦ (t : ℝ)) volume) :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
  have hrad := measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (Real.log R)))
  have hprod := hrad.prod (MeasurePreserving.id
    (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))))
  change MeasurePreserving
    (Prod.map ((↑) : Set.Ioi (Real.log R) → ℝ) id)
    ((Measure.comap (fun t : Set.Ioi (Real.log R) ↦ (t : ℝ)) volume).prod
      AddCircle.haarAddCircle)
    ((volume.restrict (Set.Ioi (Real.log R))).prod AddCircle.haarAddCircle)
  simpa [exteriorCylinderProductMeasure] using hprod

theorem restricted_flat_product_measures_eq (R : ℝ) :
    ((volume.restrict (Set.Ioi 0)).prod
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))).restrict
        ((Set.Ioi (Real.log R) ∩ Set.Ioi 0) ×ˢ Set.univ) =
      ((volume.restrict (Set.Ioi (Real.log R))).prod
        (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))).restrict
        ((Set.Ioi (Real.log R) ∩ Set.Ioi 0) ×ˢ Set.univ) := by
  let ν : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let A : Set (ℝ × AddCircle (2 * Real.pi)) :=
    (Set.Ioi (Real.log R) ∩ Set.Ioi 0) ×ˢ Set.univ
  have hA : MeasurableSet A :=
    ((measurableSet_Ioi.inter measurableSet_Ioi).prod MeasurableSet.univ)
  change ((volume.restrict (Set.Ioi 0)).prod ν).restrict A =
    ((volume.restrict (Set.Ioi (Real.log R))).prod ν).restrict A
  rw [show ν = ν.restrict Set.univ by simp,
    Measure.prod_restrict, Measure.prod_restrict,
    Measure.restrict_restrict hA, Measure.restrict_restrict hA]
  congr 1
  ext p
  simp [A, and_left_comm, and_comm]

theorem map_positiveSubtype_productMeasure (R : ℝ) :
    Measure.map (Subtype.val : positiveExteriorCylinderDomain R → exteriorCylinderDomain R)
        (positiveExteriorCylinderProductMeasure R) =
      (exteriorCylinderProductMeasure R).restrict (positiveCylinderSet R) := by
  let inc : positiveExteriorCylinderDomain R → exteriorCylinderDomain R := Subtype.val
  have hpos := map_positiveExteriorCylinderFlatInclusion_productMeasure R
  have hfull := (measurePreserving_exteriorCylinderFlatInclusion R).restrict_image_emb
    (measurableEmbedding_exteriorCylinderFlatInclusion R) (positiveCylinderSet R)
  rw [image_exteriorCylinderFlatInclusion_positiveCylinderSet,
    ← restricted_flat_product_measures_eq R] at hfull
  have hcomp : exteriorCylinderFlatInclusion R ∘ inc =
      positiveExteriorCylinderFlatInclusion R := flatInclusion_comp_positiveSubtype R
  rw [← hcomp] at hpos
  have hpositive : MeasurableSet (positiveCylinderSet R) := by
    apply (isOpen_lt continuous_const
      (continuous_subtype_val.comp continuous_fst)).measurableSet
  have hinc : Measurable inc :=
    (MeasurableEmbedding.subtype_coe hpositive).measurable
  have hpos' : Measure.map (exteriorCylinderFlatInclusion R)
      (Measure.map inc (positiveExteriorCylinderProductMeasure R)) =
      ((volume.restrict (Set.Ioi 0)).prod AddCircle.haarAddCircle).restrict
        ((Set.Ioi (Real.log R) ∩ Set.Ioi 0) ×ˢ Set.univ) := by
    rw [Measure.map_map
      (measurableEmbedding_exteriorCylinderFlatInclusion R).measurable hinc]
    exact hpos
  have hmapped : Measure.map (exteriorCylinderFlatInclusion R)
      (Measure.map inc (positiveExteriorCylinderProductMeasure R)) =
      Measure.map (exteriorCylinderFlatInclusion R)
        ((exteriorCylinderProductMeasure R).restrict (positiveCylinderSet R)) := by
    rw [hpos', hfull.map_eq]
  have hcomap := congrArg
    (Measure.comap (exteriorCylinderFlatInclusion R)) hmapped
  simpa only [(measurableEmbedding_exteriorCylinderFlatInclusion R).comap_map] using hcomap

theorem map_positiveSubtype_geometricGraphArea
    {R : ℝ} (hR : 0 < R) (f : WithLp 2 (ℝ × ℝ) → ℝ) :
    Measure.map
        (Subtype.val : positiveExteriorCylinderDomain R → exteriorCylinderDomain R)
        (positiveLiteralGraphGeometricAreaMeasure hR f) =
      (quotientLiteralGraphAreaMeasure hR f).restrict (positiveCylinderSet R) := by
  have hpositive : MeasurableSet (positiveCylinderSet R) := by
    apply (isOpen_lt continuous_const
      (continuous_subtype_val.comp continuous_fst)).measurableSet
  have hemb : MeasurableEmbedding
      (Subtype.val : positiveExteriorCylinderDomain R → exteriorCylinderDomain R) :=
    MeasurableEmbedding.subtype_coe hpositive
  unfold positiveLiteralGraphGeometricAreaMeasure positiveLiteralGraphAreaMeasure
    quotientLiteralGraphAreaMeasure literalGraphCylinderNormalizedAreaMeasure
  rw [Measure.map_smul _ hemb.measurable.aemeasurable, Measure.restrict_smul]
  congr 1
  let g : exteriorCylinderDomain R → ENNReal := fun p ↦
    (Real.toNNReal (literalGraphCylinderNormalizedAreaFactor hR f p) : ENNReal)
  change Measure.map Subtype.val
      ((positiveExteriorCylinderProductMeasure R).withDensity (g ∘ Subtype.val)) =
    ((exteriorCylinderProductMeasure R).withDensity g).restrict (positiveCylinderSet R)
  rw [map_withDensity_comp_of_measurableEmbedding hemb,
    map_positiveSubtype_productMeasure, restrict_withDensity hpositive]

def positiveGraphBaseExterior (R : ℝ) : Set (WithLp 2 (ℝ × ℝ)) :=
  {x | R < ‖x‖ ∧ 1 < ‖x‖}

theorem isOpen_positiveGraphBaseExterior (R : ℝ) :
    IsOpen (positiveGraphBaseExterior R) := by
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_const continuous_norm)

theorem image_exteriorBaseCylinderMap_positiveCylinderSet
    {R : ℝ} (hR : 0 < R) :
    (fun p : exteriorCylinderDomain R ↦
      (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))) '' positiveCylinderSet R =
        positiveGraphBaseExterior R := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    constructor
    · exact (exteriorBaseCylinderMap hR p).2
    · rw [norm_exteriorBaseCylinderMap hR]
      simpa only [← Real.exp_zero] using Real.exp_lt_exp.mpr hp
  · intro hx
    let y : exteriorBase R := ⟨x, hx.1⟩
    let p : exteriorCylinderDomain R := (exteriorBaseCylinderHomeomorph hR).symm y
    have hpmap : exteriorBaseCylinderMap hR p = y := by
      rw [← exteriorBaseCylinderHomeomorph_apply]
      exact (exteriorBaseCylinderHomeomorph hR).apply_symm_apply y
    have hpnorm : Real.exp (p.1 : ℝ) = ‖x‖ := by
      rw [← norm_exteriorBaseCylinderMap hR]
      exact congrArg norm (congrArg Subtype.val hpmap)
    have hp : 0 < (p.1 : ℝ) := by
      rw [← Real.exp_lt_exp, Real.exp_zero, hpnorm]
      exact hx.2
    refine ⟨p, hp, ?_⟩
    exact congrArg Subtype.val hpmap

theorem measurableEmbedding_exteriorBaseCylinderMap
    {R : ℝ} (hR : 0 < R) :
    MeasurableEmbedding (fun p : exteriorCylinderDomain R ↦
      (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))) := by
  have hemb := Topology.IsEmbedding.subtypeVal.comp
    (exteriorBaseCylinderHomeomorph hR).isEmbedding
  have hfun : (Subtype.val ∘ exteriorBaseCylinderHomeomorph hR) =
      (fun p : exteriorCylinderDomain R ↦
        (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))) := by
    funext p
    exact congrArg Subtype.val (exteriorBaseCylinderHomeomorph_apply hR p)
  rw [hfun] at hemb
  apply hemb.measurableEmbedding
  have hrange : Set.range (fun p : exteriorCylinderDomain R ↦
      (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))) =
      {x | R < ‖x‖} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact (exteriorBaseCylinderMap hR p).2
    · intro hx
      let y : exteriorBase R := ⟨x, hx⟩
      let p := (exteriorBaseCylinderHomeomorph hR).symm y
      refine ⟨p, ?_⟩
      have hp := (exteriorBaseCylinderHomeomorph hR).apply_symm_apply y
      rw [exteriorBaseCylinderHomeomorph_apply] at hp
      exact congrArg Subtype.val hp
  rw [hrange]
  exact (isOpen_exteriorBase_set R).measurableSet

theorem map_positiveExteriorBaseMap_geometricGraphArea
    {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) :
    Measure.map
        (fun p : positiveExteriorCylinderDomain R ↦
          (exteriorBaseCylinderMap hR p.1 : WithLp 2 (ℝ × ℝ)))
        (positiveLiteralGraphGeometricAreaMeasure hR f) =
      (graphCartesianCoordinateAreaMeasure f).restrict
        (positiveGraphBaseExterior R) := by
  let baseMap : exteriorCylinderDomain R → WithLp 2 (ℝ × ℝ) := fun p ↦
    (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))
  have hfull : MeasurePreserving baseMap (quotientLiteralGraphAreaMeasure hR f)
      ((graphCartesianCoordinateAreaMeasure f).restrict
        (QuotientCylinderChangeOfVariables.graphBaseExterior R)) :=
    ⟨(measurableEmbedding_exteriorBaseCylinderMap hR).measurable,
      map_exteriorBaseCylinderMap_quotientLiteralGraphAreaMeasure hR hf⟩
  have hrest := hfull.restrict_image_emb
    (measurableEmbedding_exteriorBaseCylinderMap hR) (positiveCylinderSet R)
  rw [image_exteriorBaseCylinderMap_positiveCylinderSet hR] at hrest
  have hsubset : positiveGraphBaseExterior R ⊆
      QuotientCylinderChangeOfVariables.graphBaseExterior R := fun x hx ↦ hx.1
  have htarget :
      ((graphCartesianCoordinateAreaMeasure f).restrict
        (QuotientCylinderChangeOfVariables.graphBaseExterior R)).restrict
          (positiveGraphBaseExterior R) =
        (graphCartesianCoordinateAreaMeasure f).restrict
          (positiveGraphBaseExterior R) := by
    rw [Measure.restrict_restrict
      (isOpen_positiveGraphBaseExterior R).measurableSet]
    congr 1
    exact Set.inter_eq_left.mpr hsubset
  rw [htarget] at hrest
  have hsubtype := map_positiveSubtype_geometricGraphArea hR f
  have hmeasSub : Measurable
      (Subtype.val : positiveExteriorCylinderDomain R → exteriorCylinderDomain R) :=
    measurable_subtype_coe
  calc
    Measure.map (fun p : positiveExteriorCylinderDomain R ↦ baseMap p.1)
        (positiveLiteralGraphGeometricAreaMeasure hR f) =
      Measure.map baseMap (Measure.map Subtype.val
        (positiveLiteralGraphGeometricAreaMeasure hR f)) := by
          rw [Measure.map_map (measurableEmbedding_exteriorBaseCylinderMap hR).measurable
            hmeasSub]
          rfl
    _ = Measure.map baseMap
        ((quotientLiteralGraphAreaMeasure hR f).restrict (positiveCylinderSet R)) := by
          rw [hsubtype]
    _ = _ := hrest.map_eq

section ChartMetricTransport

open Bundle Manifold
open SteklovLean
open SteklovLean.ImmersionCoordinates
open SteklovLean.RegularEndGraphTransportConstructor
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.RegularEndCoordinateGradientNorm
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.SecondOrderPre

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ GraphBase H)
  [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle GraphBase (fun p : M ↦ TangentSpace I p)]

/-- The exact remaining differentiable seam when a regular graph end is required to be one
actual atlas chart.  `chart_coordinates` identifies the supplied immersed-end homeomorphism
with that chart, while `chartMetric_eq_graphPullback` states the induced/pullback metric identity
in its coordinates.  No equality of measures is assumed. -/
structure EndChartMetricCompatibility
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) (hf : ContDiff ℝ 1 f)
    (F : C2Immersion (M := M) I)
    (G : ImmersedRegularGraphEndIdentification I hR f F) where
  center : M
  endSet_eq_chartSource : G.endSet = (chartAt H center).source
  chart_coordinates : ∀ p : positiveExteriorCylinderDomain R,
    extChartAt I center (G.chart I hf.continuous p : M) =
      (exteriorBaseCylinderMap hR p.1 : GraphBase)
  chartMetric_eq_graphPullback : ∀ y ∈ (extChartAt I center).target,
    chartMetric I center ((extChartAt I center).symm y) =
      graphPullbackBilinForm (fderiv ℝ f y)

set_option linter.unusedSectionVars false in
theorem EndChartMetricCompatibility.chartTarget_eq
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 1 f}
    {F : C2Immersion (M := M) I}
    {G : ImmersedRegularGraphEndIdentification I hR f F}
    (C : EndChartMetricCompatibility I hR f hf F G) :
    (extChartAt I C.center).target = positiveGraphBaseExterior R := by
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
theorem EndChartMetricCompatibility.chartDensity_eq_graphDensity
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 1 f}
    {F : C2Immersion (M := M) I}
    {G : ImmersedRegularGraphEndIdentification I hR f F}
    (C : EndChartMetricCompatibility I hR f hf F G)
    {y : GraphBase} (hy : y ∈ (extChartAt I C.center).target) :
    riemannianChartDensity I polarCoordinateOrthonormalBasis.toBasis C.center y =
      (graphCartesianCoordinateAreaDensityNNReal f y : ENNReal) := by
  rw [riemannianChartDensity_of_mem I polarCoordinateOrthonormalBasis.toBasis C.center hy]
  rw [chartGram, C.chartMetric_eq_graphPullback y hy]
  change ENNReal.ofReal (Real.sqrt ((LinearMap.BilinForm.toMatrix
    polarCoordinateOrthonormalBasis.toBasis
    (graphPullbackBilinForm (fderiv ℝ f y))).det)) = _
  rw [sqrt_graphPullbackBilinForm_toMatrix_det_cartesian_of_fderiv]
  unfold graphCartesianCoordinateAreaDensityNNReal
  rw [ENNReal.coe_nnreal_eq]
  congr 1
  exact (Real.coe_toNNReal _ (by
    unfold graphCartesianCoordinateAreaDensity
    positivity)).symm

theorem EndChartMetricCompatibility.coordinateMeasure_eq_graphArea
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 1 f}
    {F : C2Immersion (M := M) I}
    {G : ImmersedRegularGraphEndIdentification I hR f F}
    (C : EndChartMetricCompatibility I hR f hf F G) :
    ((volume.withDensity
      (riemannianChartDensity I polarCoordinateOrthonormalBasis.toBasis C.center)).restrict
        (extChartAt I C.center).target) =
      (graphCartesianCoordinateAreaMeasure f).restrict (positiveGraphBaseExterior R) := by
  have ht : (extChartAt I C.center).target = positiveGraphBaseExterior R :=
    C.chartTarget_eq I
  rw [ht]
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hpos : MeasurableSet (positiveGraphBaseExterior R) :=
    (isOpen_positiveGraphBaseExterior R).measurableSet
  have hinter : MeasurableSet (s ∩ positiveGraphBaseExterior R) := hs.inter hpos
  rw [withDensity_apply _ hinter]
  unfold graphCartesianCoordinateAreaMeasure
  rw [withDensity_apply _ hinter]
  apply setLIntegral_congr_fun hinter
  intro y hy
  exact C.chartDensity_eq_graphDensity I (by rw [ht]; exact hy.2)

/-- The exact `harea` identity required by `LiteralGraphEndTransport`, derived from the actual
chart formula for `riemannianMeasure`, the coordinate metric compatibility, and the proved
quotient-cylinder change of variables.  No measure equality is an input. -/
theorem EndChartMetricCompatibility.riemannianMeasure_restrict_eq_map_geometricArea
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 1 f}
    {F : C2Immersion (M := M) I}
    {G : ImmersedRegularGraphEndIdentification I hR f F}
    (C : EndChartMetricCompatibility I hR f hf F G) :
    (riemannianMeasure (M := M) I (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis).restrict G.endSet =
      Measure.map
        (fun p : positiveExteriorCylinderDomain R ↦
          (G.chart I hf.continuous p : M))
        (positiveLiteralGraphGeometricAreaMeasure hR f) := by
  let ν := positiveLiteralGraphGeometricAreaMeasure hR f
  let baseMap : positiveExteriorCylinderDomain R → GraphBase := fun p ↦
    (exteriorBaseCylinderMap hR p.1 : GraphBase)
  let chartMap : positiveExteriorCylinderDomain R → M := fun p ↦
    (G.chart I hf.continuous p : M)
  have hbase : Measure.map baseMap ν =
      (graphCartesianCoordinateAreaMeasure f).restrict (positiveGraphBaseExterior R) := by
    exact map_positiveExteriorBaseMap_geometricGraphArea hR hf
  have hsource : ∀ p : positiveExteriorCylinderDomain R,
      chartMap p ∈ (chartAt H C.center).source := by
    intro p
    rw [← C.endSet_eq_chartSource]
    exact (G.chart I hf.continuous p).2
  have hbaseTarget : ∀ p : positiveExteriorCylinderDomain R,
      baseMap p ∈ (extChartAt I C.center).target := by
    intro p
    rw [C.chartTarget_eq I]
    rw [← image_exteriorBaseCylinderMap_positiveCylinderSet hR]
    exact ⟨p.1, p.2, rfl⟩
  have hmapFun : ∀ p : positiveExteriorCylinderDomain R,
      chartPull I C.center (baseMap p) = chartMap p := by
    intro p
    rw [chartPull_eqOn C.center (hbaseTarget p)]
    rw [show baseMap p = extChartAt I C.center (chartMap p) by
      exact (C.chart_coordinates p).symm]
    exact (extChartAt I C.center).left_inv (by
      simpa only [extChartAt_source] using hsource p)
  have hbaseMeas : Measurable baseMap :=
    (continuous_subtype_val.comp
      ((continuous_exteriorBaseCylinderMap hR).comp continuous_subtype_val)).measurable
  have hchartEmb : MeasurableEmbedding chartMap := by
    exact (MeasurableEmbedding.subtype_coe G.endSet_open.measurableSet).comp
      (G.chart I hf.continuous).measurableEmbedding
  have hmapSupport : ∀ᵐ x ∂Measure.map chartMap ν,
      x ∈ (chartAt H C.center).source := by
    rw [hchartEmb.ae_map_iff]
    exact Filter.Eventually.of_forall hsource
  calc
    (riemannianMeasure (M := M) I (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis).restrict G.endSet =
      (riemannianMeasure (M := M) I (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis).restrict
          (chartAt H C.center).source := by rw [C.endSet_eq_chartSource]
    _ = (chartPullback I C.center
          (volume.withDensity
            (riemannianChartDensity I polarCoordinateOrthonormalBasis.toBasis C.center))).restrict
          (chartAt H C.center).source := by
      rw [riemannianMeasure_restrict]
      rw [← chartPullback_eq]
    _ = (Measure.map (chartPull I C.center) (Measure.map baseMap ν)).restrict
          (chartAt H C.center).source := by
      unfold chartPullback
      rw [C.coordinateMeasure_eq_graphArea I, hbase]
    _ = (Measure.map (chartPull I C.center ∘ baseMap) ν).restrict
          (chartAt H C.center).source := by
      rw [Measure.map_map (measurable_chartPull C.center) hbaseMeas]
    _ = (Measure.map chartMap ν).restrict
          (chartAt H C.center).source := by
      congr 1
      exact Measure.map_congr (Filter.Eventually.of_forall hmapFun)
    _ = Measure.map chartMap ν := Measure.restrict_eq_self_of_ae_mem hmapSupport
    _ = _ := rfl

/-- Paper-facing constructor with the area identity discharged.  The only area-side hypothesis is
the exact chart-level pullback metric compatibility above; the final measure equality is supplied
by `riemannianMeasure_restrict_eq_map_geometricArea`. -/
def ImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_chartMetric
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ}
    {F : C2Immersion (M := M) I} (hf : ContDiff ℝ 2 f)
    (G : ImmersedRegularGraphEndIdentification I hR f F)
    (C : EndChartMetricCompatibility I hR f (hf.of_le (by norm_num)) F G)
    (cov : CovariantDerivative I GraphBase (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ GraphBase = 2) (i : Fin 3)
    (hfirst : CoordinateFirstDerivativeCompatibility I G hf.continuous i)
    (hhessian : ∀ p : positiveExteriorCylinderDomain R,
      ((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i)
          (G.chart I hf.continuous p : M) : ℝ) : ℂ) =
        exteriorCoordinateHessianNorm hR f hf i p) :
    LiteralGraphEndTransport I (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis hR f (immersionPlanarRadius F)
      (fun p ↦ ((F.immersionCoordinate i p : ℝ) : ℂ))
      (fun p ↦ ((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ))
      (fun p ↦ ((hessianHilbertSchmidtNorm I hE cov
        (F.immersionCoordinate i) p : ℝ) : ℂ))
      (exteriorCoordinateValue hR f i)
      (exteriorCoordinateGradientNorm hR f i)
      (exteriorCoordinateHessianNorm hR f hf i) :=
  G.toLiteralGraphEndTransport I (volume : Measure GraphBase)
    polarCoordinateOrthonormalBasis.toBasis hf cov hE i
    (C.riemannianMeasure_restrict_eq_map_geometricArea I)
    hfirst hhessian

end ChartMetricTransport

end SteklovLean.RegularEndGraphAreaTransport

section AxiomCheck

/-- info: 'SteklovLean.RegularEndGraphAreaTransport.map_positiveSubtype_geometricGraphArea' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphAreaTransport.map_positiveSubtype_geometricGraphArea

/-- info: 'SteklovLean.RegularEndGraphAreaTransport.map_positiveExteriorBaseMap_geometricGraphArea' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphAreaTransport.map_positiveExteriorBaseMap_geometricGraphArea

/-- info: 'SteklovLean.RegularEndGraphAreaTransport.EndChartMetricCompatibility.chartDensity_eq_graphDensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphAreaTransport.EndChartMetricCompatibility.chartDensity_eq_graphDensity

/-- info: 'SteklovLean.RegularEndGraphAreaTransport.EndChartMetricCompatibility.riemannianMeasure_restrict_eq_map_geometricArea' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphAreaTransport.EndChartMetricCompatibility.riemannianMeasure_restrict_eq_map_geometricArea

/-- info: 'SteklovLean.RegularEndGraphAreaTransport.ImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_chartMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphAreaTransport.ImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_chartMetric

end AxiomCheck
