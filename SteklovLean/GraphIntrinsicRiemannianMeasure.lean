module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.GraphInducedAreaBridge
public import SteklovLean.WeightedL2

@[expose] public section

/-!
# The intrinsic Riemannian measure of a Euclidean graph

This file installs the actual graph pullback metric

`g_x(v,w) = ⟨v,w⟩ + Df_x(v) Df_x(w)`

on the tangent bundle of the Cartesian graph base.  It then computes the project's constructed
Riemannian measure from its chart-density definition.  The result is the already existing
Cartesian graph coordinate-area measure, with no measure identity taken as a premise.

Composing with the literal graph embedding gives ambient two-dimensional Hausdorff measure
restricted to the graph.  There is no angular quotient in this Cartesian statement and hence no
extra `2π` factor; that factor occurs only when probability Haar measure on `AddCircle (2π)` is
used by `QuotientCylinderChangeOfVariables`.
-/

open scoped Manifold ContDiff ENNReal
open MeasureTheory Bundle Set

noncomputable section

namespace SteklovLean.GraphIntrinsicRiemannianMeasure

open SteklovLean
open SteklovLean.RegularEndGraph
open SteklovLean.GraphInducedAreaBridge

abbrev GraphBase := WithLp 2 (ℝ × ℝ)
abbrev GraphAmbient := WithLp 2 (GraphBase × ℝ)
abbrev graphBaseModel := modelWithCornersSelf ℝ GraphBase

/-- The actual continuous pullback metric of a `C¹` Euclidean graph, installed on the tangent
bundle of the Cartesian base rather than on a parallel trivial carrier. -/
def graphPullbackTangentContinuousRiemannianMetric {f : GraphBase → ℝ}
    (hf : ContDiff ℝ 1 f) :
    Bundle.ContinuousRiemannianMetric GraphBase
      (fun x : GraphBase ↦ TangentSpace graphBaseModel x) where
  inner := fun x ↦ graphPullbackInnerCLM (fderiv ℝ f x)
  symm := fun x v w ↦ graphPullbackInnerCLM_symm (fderiv ℝ f x) v w
  pos := fun x v hv ↦ graphPullbackBilinForm_pos (fderiv ℝ f x) hv
  isVonNBounded := fun x ↦ isVonNBounded_graphPullbackBilinForm_unit (fderiv ℝ f x)
  continuous := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    have hcont : Continuous
        (fun y : GraphBase ↦ graphPullbackInnerCLM (fderiv ℝ f y)) :=
      continuous_graphPullbackInnerCLM_of_continuous
        (hf.continuous_fderiv (by norm_num))
    convert! hcont.continuousAt
    ext v w
    rename_i z
    have hsrc (y : GraphBase) : y ∈ (chartAt GraphBase x).source := by
      have hy : y ∈ (extChartAt graphBaseModel x).source := by
        rw [extChartAt_model_space_eq_id]
        simp
      simpa only [extChartAt_source] using hy
    have hbase (y : GraphBase) :
        y ∈ (trivializationAt GraphBase (TangentSpace graphBaseModel) x).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hsrc y
    have hsymm (y u : GraphBase) :
        (trivializationAt GraphBase (TangentSpace graphBaseModel) x).symm y u = u := by
      have hEq :
          (trivializationAt GraphBase (TangentSpace graphBaseModel) x).symmL ℝ y u = u := by
        rw [TangentBundle.symmL_model_space]
        rfl
      rw [Trivialization.symmL_apply _ (hbase y)] at hEq
      exact hEq
    have hlin (y : GraphBase) :
        (trivializationAt ℝ (fun _ : GraphBase ↦ ℝ) x).linearMapAt ℝ y =
          LinearMap.id := by
      change (Bundle.Trivial.trivialization GraphBase ℝ).linearMapAt ℝ y = LinearMap.id
      exact Bundle.Trivial.linearMapAt_trivialization (𝕜 := ℝ) (B := GraphBase) (ℝ) y
    rw [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (hbase z) (hbase z) (by simp)]
    rw [hsymm z v, hsymm z w, hlin z]
    exact graphPullbackInnerCLM_apply (fderiv ℝ f z) v w

/-- The `RiemannianBundle` carried by the actual graph pullback metric. -/
@[instance_reducible] def graphPullbackTangentRiemannianBundle {f : GraphBase → ℝ}
    (hf : ContDiff ℝ 1 f) :
    RiemannianBundle (fun x : GraphBase ↦ TangentSpace graphBaseModel x) :=
  ⟨(graphPullbackTangentContinuousRiemannianMetric hf).toRiemannianMetric⟩

/-- The companion continuity instance is derived from the displayed continuous metric. -/
theorem graphPullbackTangent_isContinuousRiemannianBundle {f : GraphBase → ℝ}
    (hf : ContDiff ℝ 1 f) :
    letI : RiemannianBundle (fun x : GraphBase ↦ TangentSpace graphBaseModel x) :=
      graphPullbackTangentRiemannianBundle hf
    IsContinuousRiemannianBundle GraphBase
      (fun x : GraphBase ↦ TangentSpace graphBaseModel x) :=
  Bundle.instIsContinuousRiemannianBundle
    (graphPullbackTangentContinuousRiemannianMetric hf)

/-- Every Cartesian model-space chart induces the identity tangent frame. -/
theorem chartFrame_graphBase_eq_id (x y : GraphBase) :
    SteklovLean.chartFrame graphBaseModel x y = ContinuousLinearMap.id ℝ GraphBase := by
  rw [SteklovLean.chartFrame]
  ext v
  change tangentCoordChange graphBaseModel x x y v = v
  exact tangentCoordChange_self (I := graphBaseModel) (x := x) (z := y) (v := v) (by
    rw [extChartAt_model_space_eq_id]
    simp)

/-- The intrinsic chart density of the actual graph pullback metric is exactly the existing
Cartesian graph density at every coordinate point. -/
theorem riemannianChartDensity_graphPullback_eq {f : GraphBase → ℝ}
    (hf : ContDiff ℝ 1 f) (x y : GraphBase) :
    letI : RiemannianBundle
        (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
      graphPullbackTangentRiemannianBundle hf
    SteklovLean.riemannianChartDensity graphBaseModel
        polarCoordinateOrthonormalBasis.toBasis x y =
      (graphCartesianCoordinateAreaDensityNNReal f y : ENNReal) := by
  letI : RiemannianBundle
      (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
    graphPullbackTangentRiemannianBundle hf
  rw [SteklovLean.riemannianChartDensity_of_mem graphBaseModel
    polarCoordinateOrthonormalBasis.toBasis x (by
      rw [extChartAt_model_space_eq_id]
      simp)]
  rw [show (extChartAt graphBaseModel x).symm y = y by
    rw [extChartAt_model_space_eq_id]
    rfl]
  rw [SteklovLean.chartGram, SteklovLean.chartMetric]
  rw [chartFrame_graphBase_eq_id]
  have hform : (SteklovLean.metricOn graphBaseModel y).comp
      (ContinuousLinearMap.id ℝ GraphBase).toLinearMap
      (ContinuousLinearMap.id ℝ GraphBase).toLinearMap =
      graphPullbackBilinForm (fderiv ℝ f y) := by
    ext v w
    rfl
  rw [hform]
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

/-- The Riemannian measure constructed from the actual graph pullback metric is exactly the
Cartesian `sqrt(det g)` coordinate-area measure. -/
theorem riemannianMeasure_graphPullback_eq_graphCartesianCoordinateAreaMeasure
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 1 f) :
    letI : RiemannianBundle
        (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
      graphPullbackTangentRiemannianBundle hf
    letI : IsContinuousRiemannianBundle GraphBase
        (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
      graphPullbackTangent_isContinuousRiemannianBundle hf
    SteklovLean.riemannianMeasure graphBaseModel (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis =
      graphCartesianCoordinateAreaMeasure f := by
  letI : RiemannianBundle
      (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
    graphPullbackTangentRiemannianBundle hf
  letI : IsContinuousRiemannianBundle GraphBase
      (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
    graphPullbackTangent_isContinuousRiemannianBundle hf
  ext s hs
  rw [SteklovLean.riemannianMeasure_apply graphBaseModel (volume : Measure GraphBase)
    polarCoordinateOrthonormalBasis.toBasis 0 hs (by
      intro y hy
      have hmem : y ∈ (extChartAt graphBaseModel 0).source := by
        rw [extChartAt_model_space_eq_id]
        simp
      simpa only [extChartAt_source] using hmem)]
  rw [show extChartAt graphBaseModel 0 '' s = s by
    ext y
    simp only [mem_image, ext_chart_model_space_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨y, hy, rfl⟩]
  rw [graphCartesianCoordinateAreaMeasure, withDensity_apply _ hs]
  apply setLIntegral_congr_fun hs
  intro y hy
  exact riemannianChartDensity_graphPullback_eq hf 0 y

/-- Restricting the intrinsic equality to a Cartesian exterior introduces no normalization
constant. -/
theorem riemannianMeasure_graphPullback_restrict_exterior_eq
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 1 f) (R : ℝ) :
    letI : RiemannianBundle
        (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
      graphPullbackTangentRiemannianBundle hf
    letI : IsContinuousRiemannianBundle GraphBase
        (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
      graphPullbackTangent_isContinuousRiemannianBundle hf
    (SteklovLean.riemannianMeasure graphBaseModel (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis).restrict {x | R < ‖x‖} =
      (graphCartesianCoordinateAreaMeasure f).restrict {x | R < ‖x‖} := by
  letI : RiemannianBundle
      (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
    graphPullbackTangentRiemannianBundle hf
  letI : IsContinuousRiemannianBundle GraphBase
      (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
    graphPullbackTangent_isContinuousRiemannianBundle hf
  rw [riemannianMeasure_graphPullback_eq_graphCartesianCoordinateAreaMeasure hf]

/-- Pushing the intrinsic graph-base measure through the literal graph embedding gives exactly
ambient two-dimensional Hausdorff measure restricted to the graph range. -/
theorem map_graphMap_riemannianMeasure_graphPullback_eq_hausdorff_restrict_range
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 1 f) :
    letI : RiemannianBundle
        (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
      graphPullbackTangentRiemannianBundle hf
    letI : IsContinuousRiemannianBundle GraphBase
        (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
      graphPullbackTangent_isContinuousRiemannianBundle hf
    Measure.map (graphMap f)
        (SteklovLean.riemannianMeasure graphBaseModel (volume : Measure GraphBase)
          polarCoordinateOrthonormalBasis.toBasis) =
      μHE[2].restrict (Set.range (graphMap f)) := by
  letI : RiemannianBundle
      (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
    graphPullbackTangentRiemannianBundle hf
  letI : IsContinuousRiemannianBundle GraphBase
      (fun p : GraphBase ↦ TangentSpace graphBaseModel p) :=
    graphPullbackTangent_isContinuousRiemannianBundle hf
  rw [riemannianMeasure_graphPullback_eq_graphCartesianCoordinateAreaMeasure hf]
  exact graphCartesianCoordinateAreaMeasureOnAmbient_eq_hausdorff_restrict_range hf

end SteklovLean.GraphIntrinsicRiemannianMeasure

section AxiomCheck

/-- info: 'SteklovLean.GraphIntrinsicRiemannianMeasure.riemannianChartDensity_graphPullback_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GraphIntrinsicRiemannianMeasure.riemannianChartDensity_graphPullback_eq

/-- info: 'SteklovLean.GraphIntrinsicRiemannianMeasure.riemannianMeasure_graphPullback_eq_graphCartesianCoordinateAreaMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GraphIntrinsicRiemannianMeasure.riemannianMeasure_graphPullback_eq_graphCartesianCoordinateAreaMeasure

/-- info: 'SteklovLean.GraphIntrinsicRiemannianMeasure.map_graphMap_riemannianMeasure_graphPullback_eq_hausdorff_restrict_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GraphIntrinsicRiemannianMeasure.map_graphMap_riemannianMeasure_graphPullback_eq_hausdorff_restrict_range

end AxiomCheck
