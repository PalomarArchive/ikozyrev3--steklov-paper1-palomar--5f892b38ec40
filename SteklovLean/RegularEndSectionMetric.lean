module

public import SteklovLean.RegularEndSectionGram

@[expose] public section

/-! # The original section Gram form equals the literal graph metric
The original exterior-only height is differentiated locally. The actual
immersion and its independent affine Euclidean frame determine the metric;
no metric comparison or global extension of that height is assumed.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.RegularEndSectionMetric
open ImmersionCoordinates ImmersionInducedMetric ImmersionPullbackMetric ImmersionEuclideanFrame
open RegularEndCompactCore RegularEndClosedTail RegularEndSmoothParametrization
open RegularEndTangentFrame RegularEndSectionConormal RegularEndSectionCurve RegularEndSectionGram
open RegularEndGraph RegularEndCoordinateGrowth RegularEndFirstDerivativeCompatibility
open RegularEndGraphTransportConstructor

private theorem graph_derivative {R : ℝ} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (x : positiveExteriorBase R) (hf : DifferentiableAt ℝ f x.1) :
    letI := positiveExteriorBaseChartedSpace R
    mvfderiv positiveExteriorGraphModel (positiveExteriorGraphAmbient3 f) x =
      (transportedGraphDifferential (fderiv ℝ f x.1)).comp
        (baseTangentEquiv x).toContinuousLinearMap := by
  let := positiveExteriorBaseChartedSpace R
  let whole : WithLp 2 (ℝ × ℝ) → Ambient3 := fun y ↦ graphAmbientToAmbient3 (graphMap f y)
  have hg : HasFDerivAt whole (transportedGraphDifferential (fderiv ℝ f x.1)) x.1 :=
    graphAmbientToAmbient3CLM.hasFDerivAt.comp x.1 (hasFDerivAt_graphMap hf.hasFDerivAt)
  have hv : MDifferentiableAt positiveExteriorGraphModel positiveExteriorGraphModel
      (Subtype.val : positiveExteriorBase R → WithLp 2 (ℝ × ℝ)) x :=
    (positiveExteriorBaseSubtypePartialDiffeomorph R).mdifferentiableAt
      (by norm_num) (Set.mem_univ x)
  rw [baseTangentEquiv_coe]
  unfold mvfderiv
  change (NormedSpace.fromTangentSpace _).toContinuousLinearMap.comp
    (mfderiv positiveExteriorGraphModel 𝓘(ℝ, Ambient3)
      (whole ∘ (Subtype.val : positiveExteriorBase R → WithLp 2 (ℝ × ℝ))) x) = _
  rw [mfderiv_comp x hg.differentiableAt.mdifferentiableAt hv, mfderiv_eq_fderiv, hg.fderiv]
  rfl

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- Differentiate the actual framed immersion in the actual original Cartesian tangent frame. -/
theorem ambientDifferential_tangentFrame (D : ExteriorRegularGraphEnd F)
    (x : positiveExteriorBase D.R) (v : WithLp 2 (ℝ × ℝ)) :
    ambientDifferential (postcompose F D.frame) (D.chart x : M) (tangentFrame D x v) =
      transportedGraphDifferential (fderiv ℝ D.f x.1) v := by
  let := positiveExteriorBaseChartedSpace D.R
  let P : positiveExteriorBase D.R → M := fun y ↦ (D.chart y : M)
  let G := postcompose F D.frame
  have hf : DifferentiableAt ℝ D.f x.1 :=
    (D.hf.differentiableOn (by norm_num) x.1 x.2.1).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds x.2.1)
  have heq : G.toFun ∘ P = positiveExteriorGraphAmbient3 D.f := funext D.immersion_chart
  have hm := mfderiv_comp x (G.contMDiff_two.mdifferentiableAt (by norm_num))
    ((D.chart_isLocalDiffeomorph x).mdifferentiableAt (by norm_num))
  have hc : mvfderiv positiveExteriorGraphModel (G.toFun ∘ P) x =
      (ambientDifferential G (P x)).comp (mfderiv positiveExteriorGraphModel I P x) := by
    unfold ambientDifferential mvfderiv
    rw [hm]
    rfl
  rw [heq, graph_derivative x hf] at hc
  have hv := congrArg (fun L ↦ L ((baseTangentEquiv x).symm v)) hc
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hv
  exact hv.symm

variable [IsManifold I 2 M]

/-- The induced inner product in the original frame is the literal exterior graph metric. -/
theorem inner_tangentFrame (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R)
    (v w : WithLp 2 (ℝ × ℝ)) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    inner ℝ (tangentFrame D x v) (tangentFrame D x w) =
      graphPullbackMetric (fderiv ℝ D.f x.1) v w := by
  change pullbackInner F (D.chart x : M) (tangentFrame D x v) (tangentFrame D x w) = _
  rw [← pullbackInner_postcompose F D.frame, pullbackInner_apply,
    ambientDifferential_tangentFrame, ambientDifferential_tangentFrame]
  exact graphAmbientAmbient3LinearIsometryEquiv.inner_map_map _ _

private theorem normalized_polarBase {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖polarBase r θ‖⁻¹ • polarBase r θ = polarRadial θ := by
  rw [norm_polarBase r θ hr]
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
  ext <;> simp [polarBase, polarRadial, polarCoord_symm_apply, ne_of_gt hr]

/-- The original polar Gram determinant equals the existing literal graph determinant. -/
theorem sectionGramDet_eq_polarGraphMetricDet (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    sectionGramDet D (circleBase hRr hr θ) =
      polarGraphMetricDet (fderiv ℝ D.f (polarBase r θ)) r θ := by
  unfold sectionGramDet radialTangent angularTangent
  simp only [inner_tangentFrame]
  change graphPullbackMetric _ (‖polarBase r θ‖⁻¹ • polarBase r θ)
      (‖polarBase r θ‖⁻¹ • polarBase r θ) *
    graphPullbackMetric _ (quarterTurn (polarBase r θ)) (quarterTurn (polarBase r θ)) -
      graphPullbackMetric _ (‖polarBase r θ‖⁻¹ • polarBase r θ) (quarterTurn (polarBase r θ)) ^ 2 = _
  rw [normalized_polarBase (zero_lt_one.trans hr), quarterTurn_polarBase]
  rfl

/-- The old literal graph determinant yields the actual original section speed and radius norm. -/
theorem sqrt_polarGraphMetricDet_mul_radiusNorm (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    Real.sqrt (polarGraphMetricDet (fderiv ℝ D.f (polarBase r θ)) r θ) *
      ‖mvfderiv I (frameRadius D) (circlePoint D hRr hr θ)‖ = sectionSpeed D hRr hr θ := by
  rw [← sectionGramDet_eq_polarGraphMetricDet D hRr hr]
  exact sqrt_sectionGramDet_mul_radiusNorm D hRr hr θ

end SteklovLean.RegularEndSectionMetric

/-- info: 'SteklovLean.RegularEndSectionMetric.ambientDifferential_tangentFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionMetric.ambientDifferential_tangentFrame

/-- info: 'SteklovLean.RegularEndSectionMetric.inner_tangentFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionMetric.inner_tangentFrame

/-- info: 'SteklovLean.RegularEndSectionMetric.sectionGramDet_eq_polarGraphMetricDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionMetric.sectionGramDet_eq_polarGraphMetricDet

/-- info: 'SteklovLean.RegularEndSectionMetric.sqrt_polarGraphMetricDet_mul_radiusNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionMetric.sqrt_polarGraphMetricDet_mul_radiusNorm
