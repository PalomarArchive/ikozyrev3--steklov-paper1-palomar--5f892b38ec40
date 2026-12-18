module

public import SteklovLean.RegularEndSectionMetric

@[expose] public section

/-! # Actual Cartesian parametrization into the original surface

The inverse of the open-subtype inclusion extends the original chart to a
map on the Cartesian plane. All regularity and differential assertions are
restricted to the original open base, where it literally equals that chart.
-/
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SteklovLean.RegularEndCartesianParametrization
open ImmersionCoordinates RegularEndCompactCore RegularEndSmoothParametrization
open RegularEndClosedTail RegularEndTangentFrame RegularEndSectionMetric
open RegularEndGraph ImmersionPullbackMetric

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- A total extension of the original end chart in Cartesian source coordinates. -/
def cartesianParam (D : ExteriorRegularGraphEnd F) (x : WithLp 2 (ℝ × ℝ)) : M :=
  letI := positiveExteriorBaseChartedSpace D.R
  (D.chart ((positiveExteriorBaseSubtypePartialDiffeomorph D.R).symm x) : M)

/-- On every original base point the extension is literally the original chart. -/
theorem cartesianParam_chart (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R) :
    cartesianParam D x.1 = (D.chart x : M) := by
  let := positiveExteriorBaseChartedSpace D.R
  have h := (positiveExteriorBaseSubtypePartialDiffeomorph D.R).left_inv (Set.mem_univ x)
  change (positiveExteriorBaseSubtypePartialDiffeomorph D.R).symm x.1 = x at h
  simp only [cartesianParam, h]

/-- The total extension is C2 on the entire original positive Cartesian base. -/
theorem contMDiffOn_cartesianParam (D : ExteriorRegularGraphEnd F) :
    ContMDiffOn 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I 2 (cartesianParam D)
      {x | D.R < ‖x‖ ∧ 1 < ‖x‖} := by
  let := positiveExteriorBaseChartedSpace D.R
  let b := (positiveExteriorBaseSubtypePartialDiffeomorph D.R).symm
  have hb : ContMDiffOn positiveExteriorGraphModel positiveExteriorGraphModel 2 b
      {x | D.R < ‖x‖ ∧ 1 < ‖x‖} := by
    have h := contMDiffOn_isOpenEmbedding_symm (I := positiveExteriorGraphModel) (n := (2 : WithTop ℕ∞))
      (isOpen_positiveExteriorBase_set D.R).isOpenEmbedding_subtypeVal
    exact h.mono (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
  exact D.chart_contMDiff_two.comp_contMDiffOn hb

private theorem frameBase_param (D : ExteriorRegularGraphEnd F)
    {x : WithLp 2 (ℝ × ℝ)} (hx : D.R < ‖x‖ ∧ 1 < ‖x‖) :
    frameBase D (cartesianParam D x) = x := by
  rw [cartesianParam_chart D ⟨x, hx⟩, frameBase_chart]

/-- The genuine manifold differential of any C2 Cartesian lift has exactly
the original graph metric. This identifies actual parametrization derivatives,
including their mixed inner product, rather than just supplying tangent vectors. -/
theorem inner_mfderiv_cartesianParam_comp [IsManifold I 2 M]
    (D : ExteriorRegularGraphEnd F) {g : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)}
    {p : WithLp 2 (ℝ × ℝ)} (hg : ContDiffAt ℝ 2 g p)
    (hp : D.R < ‖g p‖ ∧ 1 < ‖g p‖) (a b : WithLp 2 (ℝ × ℝ)) :
    let metric := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨metric.toRiemannianMetric⟩
    inner ℝ
      (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I (cartesianParam D ∘ g) p a)
      (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I (cartesianParam D ∘ g) p b) =
        graphPullbackMetric (fderiv ℝ D.f (g p)) (fderiv ℝ g p a) (fderiv ℝ g p b) := by
  dsimp only
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨(pullbackContMDiffRiemannianMetric F).toRiemannianMetric⟩
  let P := cartesianParam D ∘ g
  have hP : MDifferentiableAt 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I P p :=
    (((contMDiffOn_cartesianParam D).contMDiffAt
      ((isOpen_positiveExteriorBase_set D.R).mem_nhds hp)).comp p hg.contMDiffAt).mdifferentiableAt
        (by norm_num)
  have heq : (frameBase D ∘ P) =ᶠ[𝓝 p] g := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds
      ((isOpen_positiveExteriorBase_set D.R).mem_nhds hp)] with q hq
    exact frameBase_param D hq
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ, WithLp 2 (ℝ × ℝ)))
    (I' := 𝓘(ℝ, WithLp 2 (ℝ × ℝ)))
  rw [mfderiv_comp p ((contMDiff_frameBase D).mdifferentiable (by norm_num) (P p)) hP,
    mfderiv_eq_fderiv] at hd
  let x : positiveExteriorBase D.R := ⟨g p, hp⟩
  have hx : P p = (D.chart x : M) := cartesianParam_chart D x
  have metric_ident : ∀ v w : TangentSpace I (P p),
      inner ℝ v w = graphPullbackMetric (fderiv ℝ D.f (g p))
        (mvfderiv I (frameBase D) (P p) v) (mvfderiv I (frameBase D) (P p) w) := by
    rw [hx]
    intro v w
    have ht := mvfderiv_frameBase_tangentFrame D x
    have hv := congrArg (fun L ↦ L ((tangentFrame D x).symm v)) ht
    have hw := congrArg (fun L ↦ L ((tangentFrame D x).symm w)) ht
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply] at hv hw
    rw [hv, hw]
    have h := inner_tangentFrame D x ((tangentFrame D x).symm v) ((tangentFrame D x).symm w)
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  rw [metric_ident]
  have hda := congrArg (fun L ↦ L a) hd
  have hdb := congrArg (fun L ↦ L b) hd
  exact congrArg₂ (graphPullbackMetric (fderiv ℝ D.f (g p))) hda hdb

end SteklovLean.RegularEndCartesianParametrization

/-- info: 'SteklovLean.RegularEndCartesianParametrization.cartesianParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianParametrization.cartesianParam

/-- info: 'SteklovLean.RegularEndCartesianParametrization.cartesianParam_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianParametrization.cartesianParam_chart

/-- info: 'SteklovLean.RegularEndCartesianParametrization.contMDiffOn_cartesianParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianParametrization.contMDiffOn_cartesianParam

/-- info: 'SteklovLean.RegularEndCartesianParametrization.inner_mfderiv_cartesianParam_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianParametrization.inner_mfderiv_cartesianParam_comp
