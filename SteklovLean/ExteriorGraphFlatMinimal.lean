module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.RegularEndChartSecond
public import SteklovLean.ExteriorGraphLiteralEndWitness
public import SteklovLean.ImmersionMinimalCoordinates

@[expose] public section

/-!
# The flat exterior plane immersion is a minimal immersion

The flat exterior-graph immersion `exteriorGraphC2Immersion (f := 0)` has underlying map
`x ↦ Lce (x.val, 0)`, an affine (indeed linear) reading in the chart coordinate.  Its pointwise
second fundamental form therefore vanishes at every point, so its mean-curvature vector vanishes and
the immersion is minimal.
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.ExteriorGraphFlatMinimal

open SteklovLean
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionPointwiseSecondFundamentalForm
open SteklovLean.ImmersionSecondFundamentalFormSymmetry
open SteklovLean.ImmersionGaussFormula
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.MinimalCoordinateTrace
open SteklovLean.ImmersionMinimalCoordinates
open SteklovLean.RegularEndSmoothParametrization
open SteklovLean.RegularEndCoordinateHessianCompatibility
open SteklovLean.ExteriorGraphImmersionWitness
open SteklovLean.ExteriorGraphEndIdentificationWitness
open SteklovLean.ExteriorGraphLiteralEndWitness

set_option linter.style.haveILetI false

abbrev Base := WithLp 2 (ℝ × ℝ)

/-- The flat immersion. -/
abbrev flatF (R : ℝ) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    C2Immersion (M := positiveExteriorBase R) positiveExteriorGraphModel :=
  exteriorGraphC2Immersion (R := R) (f := fun _ => (0 : ℝ)) contDiff_const

/-- On a neighbourhood of the chart centre, the fixed-chart representative of the flat immersion is
the affine (indeed linear) map `z ↦ Lce (z, 0)`. -/
theorem flat_immersionInChart_eventuallyEq {R : ℝ} (c : positiveExteriorBase R) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    immersionInChart (flatF R) c =ᶠ[nhds (extChartAt positiveExteriorGraphModel c c)]
      (fun z : Base => Lce (z, 0)) := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : positiveExteriorGraphModel.Boundaryless :=
    inferInstanceAs (modelWithCornersSelf ℝ Base).Boundaryless
  have htarget : (extChartAt positiveExteriorGraphModel c).target ∈
      nhds (extChartAt positiveExteriorGraphModel c c) :=
    extChartAt_target_mem_nhds c
  filter_upwards [htarget] with z hz
  have hval : (((extChartAt positiveExteriorGraphModel c).symm z : positiveExteriorBase R) :
      Base) = z := by
    have hright := (extChartAt positiveExteriorGraphModel c).right_inv hz
    change (((extChartAt positiveExteriorGraphModel c).symm z : positiveExteriorBase R) :
      Base) = z
    simpa [positiveExteriorGraphModel] using hright
  show (flatF R).toFun ((extChartAt positiveExteriorGraphModel c).symm z) = Lce (z, 0)
  change positiveExteriorGraphAmbient3 (fun _ => (0 : ℝ))
      ((extChartAt positiveExteriorGraphModel c).symm z) = Lce (z, 0)
  rw [positiveExteriorGraphAmbient3_eq_Lce]
  rw [hval]

/-- The linear model map `z ↦ Lce (z, 0)` as a continuous linear map. -/
def flatCLM : Base →L[ℝ] Ambient3 :=
  (Lce : (Base × ℝ) →L[ℝ] Ambient3).comp (ContinuousLinearMap.inl ℝ Base ℝ)

@[simp] theorem flatCLM_apply (z : Base) : flatCLM z = Lce (z, 0) := rfl

/-- The range of the (self) model is the whole space. -/
theorem range_positiveExteriorGraphModel :
    Set.range positiveExteriorGraphModel = (Set.univ : Set Base) := by
  simp [positiveExteriorGraphModel]

/-- The Hessian slice of the flat immersion (within the model range) vanishes at the chart
centre. -/
theorem flat_sndFDerivWithin_slice_eq_zero {R : ℝ} (c : positiveExteriorBase R)
    (Y X : Base) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    fderivWithin ℝ
        (fun z => fderivWithin ℝ (immersionInChart (flatF R) c)
          (Set.range positiveExteriorGraphModel) z Y)
        (Set.range positiveExteriorGraphModel)
        (extChartAt positiveExteriorGraphModel c c) X = 0 := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  set y := extChartAt positiveExteriorGraphModel c c with hy
  have hrange : Set.range positiveExteriorGraphModel = (Set.univ : Set Base) :=
    range_positiveExteriorGraphModel
  rw [hrange]
  simp only [fderivWithin_univ]
  have hEq := flat_immersionInChart_eventuallyEq (R := R) c
  -- The first derivative is eventually the constant `flatCLM`.
  have hfderiv : (fun z => fderiv ℝ (immersionInChart (flatF R) c) z) =ᶠ[nhds y]
      (fun _ => flatCLM) := by
    have hEq' : immersionInChart (flatF R) c =ᶠ[nhds y] (fun z : Base => flatCLM z) := by
      filter_upwards [hEq] with z hz using by rw [hz]; rfl
    filter_upwards [hEq'.eventuallyEq_nhds] with z hz
    rw [Filter.EventuallyEq.fderiv_eq hz]
    exact flatCLM.fderiv
  -- Hence the slice `z ↦ fderiv … z Y` is eventually constant, so its derivative is `0`.
  have hslice : (fun z => fderiv ℝ (immersionInChart (flatF R) c) z Y) =ᶠ[nhds y]
      (fun _ => flatCLM Y) := by
    filter_upwards [hfderiv] with z hz using by rw [hz]
  rw [Filter.EventuallyEq.fderiv_eq hslice]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The coerced pointwise second fundamental form of the flat immersion vanishes at every point of
the base, on every pair of tangent vectors.  This uses only the general fixed-chart formula for the
second fundamental form, so it holds for every radius `R`. -/
theorem flat_pointwiseSecondFundamentalForm_coe_eq_zero {R : ℝ}
    (p : positiveExteriorBase R)
    (Y X : letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
      TangentSpace positiveExteriorGraphModel p) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    ((pointwiseSecondFundamentalForm (flatF R) p Y X : Ambient3)) = 0 := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  haveI : IsManifold positiveExteriorGraphModel 2 (positiveExteriorBase R) := by infer_instance
  haveI : IsManifold positiveExteriorGraphModel 1 (positiveExteriorBase R) := by infer_instance
  rw [pointwiseSecondFundamentalForm_apply]
  rw [pointwiseSecondFundamentalFormNormalRaw_coe]
  unfold pointwiseSecondFundamentalFormRaw secondFundamentalForm
  change (normalComponent (flatF R) p)
    (ambientPushforwardDifferential (flatF R) (tangentExtension p Y) p X) = 0
  rw [ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv (flatF R) p Y]
  have hslice : (fderivWithin ℝ
      (fun z => fderivWithin ℝ (immersionInChart (flatF R) p)
        (Set.range positiveExteriorGraphModel) z Y)
      (Set.range positiveExteriorGraphModel)
      (extChartAt positiveExteriorGraphModel p p)) X = 0 :=
    flat_sndFDerivWithin_slice_eq_zero p Y X
  exact (congrArg (normalComponent (flatF R) p) hslice).trans (map_zero _)

/-- **The flat exterior plane immersion is a minimal immersion.**  Its pointwise second fundamental
form vanishes everywhere, so its mean-curvature vector is identically zero. -/
theorem exteriorGraphFlat_isMinimalImmersion {R : ℝ} :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      SteklovLean.RegularEndSmoothParametrization.positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    SteklovLean.ImmersionMinimalCoordinates.IsMinimalImmersion
      (SteklovLean.ExteriorGraphImmersionWitness.exteriorGraphC2Immersion (R := R)
        (f := fun _ => (0 : ℝ)) contDiff_const)
      SteklovLean.ExteriorGraphLiteralEndWitness.finrank_graphBase := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  intro p
  -- `PointwiseMinimalAt` = the mean-curvature vector vanishes.
  show pointwiseMeanCurvature (flatF R) finrank_graphBase p = 0
  let gg := pullbackContMDiffRiemannianMetric (flatF R)
  letI : RiemannianBundle
      (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
    ⟨gg.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Base
      (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
    ⟨gg.inner, gg.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  -- The mean-curvature vector is `(1/2) • ∑ trace of the ambient II, which vanishes term-by-term.
  unfold pointwiseMeanCurvature meanCurvature traceII
  have hterm : ∀ a : Fin 2,
      ambientPointwiseSecondFundamentalForm (flatF R) p
        (SecondOrderPre.pointwiseOrthonormalBasisFin2 positiveExteriorGraphModel
          finrank_graphBase p a)
        (SecondOrderPre.pointwiseOrthonormalBasisFin2 positiveExteriorGraphModel
          finrank_graphBase p a) = 0 := by
    intro a
    rw [ambientPointwiseSecondFundamentalForm_apply]
    exact flat_pointwiseSecondFundamentalForm_coe_eq_zero p _ _
  simp only [hterm, Finset.sum_const_zero, smul_zero]

end SteklovLean.ExteriorGraphFlatMinimal

section AxiomCheck
/-- info: 'SteklovLean.ExteriorGraphFlatMinimal.exteriorGraphFlat_isMinimalImmersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphFlatMinimal.exteriorGraphFlat_isMinimalImmersion
end AxiomCheck
