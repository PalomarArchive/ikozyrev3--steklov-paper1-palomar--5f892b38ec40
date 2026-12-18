module

public import SteklovLean.RegularEndSmoothConformalEnd
public import SteklovLean.FinitePunctureConformalMetricOverlap
public import SteklovLean.ImmersionModelTransport
public import SteklovLean.IndependentEndBoundaryCoordinates

@[expose] public section

/-!
# The intrinsic puncture metric of an article regular end

The regular-end construction records the forward conformal identity
`|d zeta|^2 = lambda g` in a genuine tangent frame.  Since that frame is a
linear equivalence at every point of the chart source, the identity holds for
arbitrary tangent vectors.  Inverting the positive factor gives exactly the
tensor convention used by the finite-puncture compactification,
`g = lambda^-1 |d zeta|^2`.
-/

noncomputable section

set_option autoImplicit false

open Bundle Manifold Metric Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.RegularEndArticlePunctureMetric

open ImmersionCoordinates ImmersionPullbackMetric
open RegularEndArticleCarrier RegularEndCompactCore
open RegularEndClosedTail
open RegularEndPhysicalChart RegularEndSectionMetric
open RegularEndSmoothConformalEnd RegularEndSmoothParametrization
open RegularEndTangentFrame

abbrev GraphBase := WithLp 2 (ℝ × ℝ)
variable {H M J : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- The factor in the convention of the compactification API.  The regular
end construction naturally computes the reciprocal factor. -/
def compactificationFactor
    {G : ArticleRegularGraphEnd F} (A : ArticleSmoothPunctureData G) :
    ℂ → ℝ :=
  fun z ↦ (punctureMetricFactor A.D A.e z)⁻¹

/-- The frame identity stored in `ArticleSmoothPunctureData` extends to all
tangent vectors on the entire puncture source. -/
theorem metric_inner_eq_inverseFactor_mul
    {G : ArticleRegularGraphEnd F} (A : ArticleSmoothPunctureData G)
    (q : M) (hq : q ∈ A.puncture.source)
    (v w : TangentSpace I q) :
    let metric := pullbackContMDiffRiemannianMetric F
    metric.inner q v w = compactificationFactor A (A.puncture q) *
      inner ℝ (mvfderiv I A.puncture q v)
        (mvfderiv I A.puncture q w) := by
  let metric := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨metric.toRiemannianMetric⟩
  obtain ⟨x, hxq⟩ : ∃ x : positiveExteriorBase A.D.R,
      (A.D.chart x : M) = q := by
    let x := A.D.chart.symm ⟨q, A.puncture_source_subset_end hq⟩
    exact ⟨x, by simp [x]⟩
  have hxe : x.1 ∈ A.e.source := by
    have hqc : q ∈ A.c.source := by
      rw [← A.puncture_source]
      exact hq
    rw [A.c_eq, OpenPartialHomeomorph.trans_source] at hqc
    have hbase := hqc.2
    change frameBase A.D q ∈ A.e.source at hbase
    rwa [← hxq, frameBase_chart] at hbase
  subst q
  let a := (tangentFrame A.D x).symm v
  let b := (tangentFrame A.D x).symm w
  have hm := A.metric_conformal x hxe a b
  have hm' :
      inner ℝ (mvfderiv I A.puncture (A.D.chart x : M) v)
          (mvfderiv I A.puncture (A.D.chart x : M) w) =
        punctureMetricFactor A.D A.e (A.puncture (A.D.chart x : M)) *
          inner ℝ v w := by
    simpa only [a, b, ContinuousLinearEquiv.apply_symm_apply] using hm
  have hfactor :
      0 < punctureMetricFactor A.D A.e (A.puncture (A.D.chart x : M)) :=
    A.factor_pos (A.puncture (A.D.chart x : M)) (A.puncture.map_source hq)
  change inner ℝ v w =
    (punctureMetricFactor A.D A.e (A.puncture (A.D.chart x : M)))⁻¹ * _
  rw [hm']
  rw [← mul_assoc, inv_mul_cancel₀ hfactor.ne', one_mul]

/-- The same tensor identity holds for the smooth pullback metric constructed
from a smooth immersion.  The smooth and `C¹` metrics have the same
pointwise inner product by construction. -/
theorem smoothMetric_inner_eq_inverseFactor_mul
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    {G : ArticleRegularGraphEnd F} (A : ArticleSmoothPunctureData G)
    (q : M) (hq : q ∈ A.puncture.source)
    (v w : TangentSpace I q) :
    (smoothPullbackContMDiffRiemannianMetric F hF).inner q v w =
      compactificationFactor A (A.puncture q) *
        inner ℝ (mvfderiv I A.puncture q v)
          (mvfderiv I A.puncture q w) := by
  exact metric_inner_eq_inverseFactor_mul A q hq v w

/-- The inverse factor is smooth on the full punctured target disk. -/
theorem compactificationFactor_smooth
    {G : ArticleRegularGraphEnd F} (A : ArticleSmoothPunctureData G) :
    ContDiffOn ℝ ∞ (compactificationFactor A) A.puncture.target := by
  exact A.factor_smooth.inv fun z hz ↦ (A.factor_pos z hz).ne'

/-- The inverse factor is positive on the full punctured target disk. -/
theorem compactificationFactor_pos
    {G : ArticleRegularGraphEnd F} (A : ArticleSmoothPunctureData G)
    (z : ℂ) (hz : z ∈ A.puncture.target) :
    0 < compactificationFactor A z :=
  inv_pos.mpr (A.factor_pos z hz)

/-- A finite family of article regular ends supplies the conformal tensor
identity simultaneously in the original manifold model. -/
theorem finite_metric_inner_eq_inverseFactor_mul
    (G : J → ArticleRegularGraphEnd F)
    (A : ∀ l, ArticleSmoothPunctureData (G l)) :
    let metric := pullbackContMDiffRiemannianMetric F
    ∀ l q, q ∈ (A l).puncture.source → ∀ v w : TangentSpace I q,
      metric.inner q v w = compactificationFactor (A l) ((A l).puncture q) *
        inner ℝ (mvfderiv I (A l).puncture q v)
          (mvfderiv I (A l).puncture q w) := by
  intro metric l q hq v w
  exact metric_inner_eq_inverseFactor_mul (A l) q hq v w

/-- Smooth article data give the compactification tensor identity for every
end with the genuine smooth induced metric, without any cylindrical
all-derivative asymptotic hypothesis. -/
theorem finite_smoothMetric_inner_eq_inverseFactor_mul
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (G : J → ArticleRegularGraphEnd F)
    (A : ∀ l, ArticleSmoothPunctureData (G l)) :
    let metric := smoothPullbackContMDiffRiemannianMetric F hF
    ∀ l q, q ∈ (A l).puncture.source → ∀ v w : TangentSpace I q,
      metric.inner q v w = compactificationFactor (A l) ((A l).puncture q) *
        inner ℝ (mvfderiv I (A l).puncture q v)
          (mvfderiv I (A l).puncture q w) := by
  intro metric l q hq v w
  exact smoothMetric_inner_eq_inverseFactor_mul hF (A l) q hq v w

end SteklovLean.RegularEndArticlePunctureMetric

namespace SteklovLean.RegularEndArticlePunctureMetric

open ImmersionCoordinates ImmersionModelTransport ImmersionPullbackMetric
open IndependentEndBoundaryCoordinates
open RegularEndArticleCarrier RegularEndSmoothConformalEnd

abbrev Model2 := EuclideanSpace ℝ (Fin 2)
abbrev StandardGraphModel :=
  (𝓡∂ 2).transContinuousLinearEquiv modelEquiv

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The conformal metric identity constructed in the graph-adapted model
also holds for the literal standard model of the article.  Both derivatives
are transported through the same differential of the identity change of
model, so the tensor identity is unchanged. -/
theorem standard_smoothMetric_inner_eq_inverseFactor_mul
    (F : C2Immersion (M := M) (𝓡∂ 2))
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (G : ArticleRegularGraphEnd
      (F.transContinuousLinearEquiv modelEquiv))
    (A : ArticleSmoothPunctureData G)
    (q : M) (hq : q ∈ A.puncture.source)
    (v w : TangentSpace (𝓡∂ 2) q) :
    (smoothPullbackContMDiffRiemannianMetric F hF).inner q v w =
      compactificationFactor A (A.puncture q) *
        inner ℝ (mvfderiv (𝓡∂ 2) A.puncture q v)
          (mvfderiv (𝓡∂ 2) A.puncture q w) := by
  let Fg := F.transContinuousLinearEquiv modelEquiv
  have hFg : ContMDiff StandardGraphModel 𝓘(ℝ, Ambient3) ∞ Fg.toFun := by
    simpa [Fg, StandardGraphModel] using hF
  let T : TangentSpace (𝓡∂ 2) q →L[ℝ]
      TangentSpace StandardGraphModel q :=
    mfderiv (𝓡∂ 2) StandardGraphModel id q
  have hFd := mfderiv_eq_transContinuousLinearEquiv_comp
    (x := q) modelEquiv (hFg.mdifferentiableAt (by simp))
  change mvfderiv (𝓡∂ 2) F.toFun q =
      (mvfderiv StandardGraphModel Fg.toFun q).comp T at hFd
  have hpGraph : MDifferentiableAt StandardGraphModel 𝓘(ℝ, ℂ)
      A.puncture q :=
    (A.puncture_smooth.contMDiffAt
      (A.puncture.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hpd := mfderiv_eq_transContinuousLinearEquiv_comp
    (x := q) modelEquiv hpGraph
  change mvfderiv (𝓡∂ 2) A.puncture q =
      (mvfderiv StandardGraphModel A.puncture q).comp T at hpd
  have hm := smoothMetric_inner_eq_inverseFactor_mul hFg A q hq
    (T v) (T w)
  change inner ℝ (mvfderiv (𝓡∂ 2) F.toFun q v)
      (mvfderiv (𝓡∂ 2) F.toFun q w) = _
  change inner ℝ (mvfderiv StandardGraphModel Fg.toFun q (T v))
      (mvfderiv StandardGraphModel Fg.toFun q (T w)) = _ at hm
  rw [hFd, hpd]
  exact hm

/-- The literal standard-model tensor identity for a finite family of
article regular ends. -/
theorem finite_standard_smoothMetric_inner_eq_inverseFactor_mul
    {J : Type*}
    (F : C2Immersion (M := M) (𝓡∂ 2))
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (G : J → ArticleRegularGraphEnd
      (F.transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l)) :
    let metric := smoothPullbackContMDiffRiemannianMetric F hF
    ∀ l q, q ∈ (A l).puncture.source →
      ∀ v w : TangentSpace (𝓡∂ 2) q,
        metric.inner q v w =
          compactificationFactor (A l) ((A l).puncture q) *
            inner ℝ (mvfderiv (𝓡∂ 2) (A l).puncture q v)
              (mvfderiv (𝓡∂ 2) (A l).puncture q w) := by
  intro metric l q hq v w
  exact standard_smoothMetric_inner_eq_inverseFactor_mul
    F hF (G l) (A l) q hq v w

end SteklovLean.RegularEndArticlePunctureMetric

section AxiomCheck

open SteklovLean.RegularEndArticlePunctureMetric

/-- info: 'SteklovLean.RegularEndArticlePunctureMetric.metric_inner_eq_inverseFactor_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms metric_inner_eq_inverseFactor_mul

/-- info: 'SteklovLean.RegularEndArticlePunctureMetric.smoothMetric_inner_eq_inverseFactor_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothMetric_inner_eq_inverseFactor_mul

/-- info: 'SteklovLean.RegularEndArticlePunctureMetric.finite_metric_inner_eq_inverseFactor_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_metric_inner_eq_inverseFactor_mul

/-- info: 'SteklovLean.RegularEndArticlePunctureMetric.finite_smoothMetric_inner_eq_inverseFactor_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_smoothMetric_inner_eq_inverseFactor_mul

/-- info: 'SteklovLean.RegularEndArticlePunctureMetric.standard_smoothMetric_inner_eq_inverseFactor_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms standard_smoothMetric_inner_eq_inverseFactor_mul

/-- info: 'SteklovLean.RegularEndArticlePunctureMetric.finite_standard_smoothMetric_inner_eq_inverseFactor_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_standard_smoothMetric_inner_eq_inverseFactor_mul

end AxiomCheck
