module

public import SteklovLean.RegularEndSectionConormal

@[expose] public section

/-! # Actual radius-section curves of an original regular end
The original end chart parametrizes each sufficiently large radius section.
Its angular derivative is the previously constructed nonzero level tangent.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.RegularEndSectionCurve
open ImmersionCoordinates ImmersionInducedMetric ImmersionPullbackMetric
open RegularEndCompactCore RegularEndClosedTail RegularEndSmoothParametrization
open RegularEndGraph RegularEndTangentFrame RegularEndSectionConormal

/-- A genuine circle in the original open Cartesian chart domain. -/
def circleBase {R r : ℝ} (hRr : R < r) (hr : 1 < r) (θ : ℝ) : positiveExteriorBase R :=
  ⟨polarBase r θ, by
    change R < ‖polarBase r θ‖ ∧ 1 < ‖polarBase r θ‖
    rw [norm_polarBase r θ (zero_lt_one.trans hr)]
    exact ⟨hRr, hr⟩⟩

theorem quarterTurn_polarBase (r θ : ℝ) : quarterTurn (polarBase r θ) = polarAngular r θ := by
  simp [quarterTurn, polarBase, polarAngular, polarCoord_symm_apply, neg_mul]

/-- The actual source circle is C2 for the original open-subtype chart structure. -/
theorem contMDiff_circleBase {R r : ℝ} (hRr : R < r) (hr : 1 < r) :
    letI := positiveExteriorBaseChartedSpace R
    ContMDiff 𝓘(ℝ, ℝ) positiveExteriorGraphModel 2 (circleBase hRr hr) := by
  have : Nonempty (positiveExteriorBase R) := ⟨circleBase hRr hr 0⟩
  have h : ContDiff ℝ 2 (fun θ : ℝ ↦ polarBase r θ) := by
    simp only [polarBase, polarCoord_symm_apply]
    fun_prop
  exact h.contMDiff.of_comp_isOpenEmbedding
    (isOpen_positiveExteriorBase_set R).isOpenEmbedding_subtypeVal

/-- The true manifold derivative of the source circle reads its angular coordinate velocity. -/
theorem baseTangentEquiv_circleBase_derivative {R r : ℝ} (hRr : R < r) (hr : 1 < r)
    (θ : ℝ) :
    letI := positiveExteriorBaseChartedSpace R
    baseTangentEquiv (circleBase hRr hr θ)
      (mfderiv 𝓘(ℝ, ℝ) positiveExteriorGraphModel (circleBase hRr hr) θ 1) =
        quarterTurn (circleBase hRr hr θ).1 := by
  let := positiveExteriorBaseChartedSpace R
  let c := circleBase hRr hr
  let proj : positiveExteriorBase R → WithLp 2 (ℝ × ℝ) := Subtype.val
  have hc := (contMDiff_circleBase hRr hr).mdifferentiable (by norm_num) θ
  have hproj : MDifferentiableAt positiveExteriorGraphModel
      𝓘(ℝ, WithLp 2 (ℝ × ℝ)) proj (c θ) := (PartialDiffeomorph.isLocalDiffeomorphAt
    (I := positiveExteriorGraphModel) (J := positiveExteriorGraphModel)
    (n := (1 : WithTop ℕ∞)) (φ := positiveExteriorBaseSubtypePartialDiffeomorph R)
    (show c θ ∈ (positiveExteriorBaseSubtypePartialDiffeomorph R).source from Set.mem_univ _)).mdifferentiableAt (by norm_num)
  have hm := mfderiv_comp θ hproj hc
  have heq : mvfderiv 𝓘(ℝ, ℝ) (proj ∘ c) θ =
      (mvfderiv positiveExteriorGraphModel proj (c θ)).comp
        (mfderiv 𝓘(ℝ, ℝ) positiveExteriorGraphModel c θ) := by
    unfold mvfderiv
    rw [hm]
    rfl
  have hv := congrArg (fun L ↦ L 1) heq
  rw [← baseTangentEquiv_coe] at hv
  have hd := (hasDerivAt_polarBase_angular r θ).hasFDerivAt.fderiv
  simp only [mvfderiv, mfderiv_eq_fderiv] at hv
  change fderiv ℝ (fun u ↦ polarBase r u) θ 1 = _ at hv
  rw [hd] at hv
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hv
  change polarAngular r θ = baseTangentEquiv (c θ)
    (mfderiv 𝓘(ℝ, ℝ) positiveExteriorGraphModel c θ 1) at hv
  change baseTangentEquiv (c θ)
    (mfderiv 𝓘(ℝ, ℝ) positiveExteriorGraphModel c θ 1) = quarterTurn (polarBase r θ)
  rw [quarterTurn_polarBase]
  exact hv.symm

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The section curve lies on the original surface and uses its given end chart. -/
def circlePoint (D : ExteriorRegularGraphEnd F) {r : ℝ} (hRr : D.R < r) (hr : 1 < r)
    (θ : ℝ) : M := (D.chart (circleBase hRr hr θ) : M)

theorem circlePoint_mem_endSet (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) : circlePoint D hRr hr θ ∈ D.endSet :=
  (D.chart (circleBase hRr hr θ)).2

theorem frameRadius_circlePoint (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) : frameRadius D (circlePoint D hRr hr θ) = r := by
  rw [circlePoint, frameRadius_chart]
  exact norm_polarBase r θ (zero_lt_one.trans hr)

theorem circlePoint_add_two_pi (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    circlePoint D hRr hr (θ + 2 * Real.pi) = circlePoint D hRr hr θ := by
  unfold circlePoint
  congr 2
  exact Subtype.ext (polarBase_add_two_pi r θ)

/-- The original radius-section curve is C2, derived from the given C2 end chart. -/
theorem contMDiff_circlePoint (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : ContMDiff 𝓘(ℝ, ℝ) I 2 (circlePoint D hRr hr) := by
  let := positiveExteriorBaseChartedSpace D.R
  exact D.chart_contMDiff_two.comp (contMDiff_circleBase hRr hr)

/-- The previously constructed level tangent is exactly the derivative of the actual curve. -/
theorem circlePoint_derivative (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (circlePoint D hRr hr) θ 1 =
      angularTangent D (circleBase hRr hr θ) := by
  let := positiveExteriorBaseChartedSpace D.R
  let c := circleBase hRr hr
  let P : positiveExteriorBase D.R → M := fun x ↦ (D.chart x : M)
  have hP := (D.chart_isLocalDiffeomorph (c θ)).mdifferentiableAt (by norm_num)
  have hc := (contMDiff_circleBase hRr hr).mdifferentiable (by norm_num) θ
  have hm := mfderiv_comp θ hP hc
  change mfderiv 𝓘(ℝ, ℝ) I (P ∘ c) θ 1 = _
  rw [hm]
  have hv := baseTangentEquiv_circleBase_derivative hRr hr θ
  have hv' : mfderiv 𝓘(ℝ, ℝ) positiveExteriorGraphModel c θ 1 =
      (baseTangentEquiv (c θ)).symm (quarterTurn (c θ).1) :=
    by
      have h := congrArg (baseTangentEquiv (c θ)).symm hv
      simpa only [c, ContinuousLinearEquiv.symm_apply_apply] using h
  rw [ContinuousLinearMap.comp_apply, hv']
  rfl

/-- The ambient derivative is the image of the actual intrinsic angular tangent. -/
theorem deriv_immersion_circlePoint (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    deriv (F.toFun ∘ circlePoint D hRr hr) θ =
      ambientDifferential F (circlePoint D hRr hr θ)
        (angularTangent D (circleBase hRr hr θ)) := by
  have hF := F.contMDiff_two.mdifferentiable (by norm_num) (circlePoint D hRr hr θ)
  have hc := (contMDiff_circlePoint D hRr hr).mdifferentiable (by norm_num) θ
  have hm := mfderiv_comp θ hF hc
  have heq : mvfderiv 𝓘(ℝ, ℝ) (F.toFun ∘ circlePoint D hRr hr) θ =
      (ambientDifferential F (circlePoint D hRr hr θ)).comp
        (mfderiv 𝓘(ℝ, ℝ) I (circlePoint D hRr hr) θ) := by
    unfold ambientDifferential mvfderiv
    rw [hm]
    rfl
  have hv := congrArg (fun L ↦ L 1) heq
  rw [ContinuousLinearMap.comp_apply, circlePoint_derivative] at hv
  simp only [mvfderiv, mfderiv_eq_fderiv] at hv
  change deriv (F.toFun ∘ circlePoint D hRr hr) θ = _ at hv
  exact hv

variable [IsManifold I 2 M]

/-- Physical speed of the actual section curve in the original induced metric. -/
def sectionSpeed (D : ExteriorRegularGraphEnd F) {r : ℝ} (hRr : D.R < r) (hr : 1 < r)
    (θ : ℝ) : ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  ‖angularTangent D (circleBase hRr hr θ)‖

/-- This speed is exactly the ordinary Euclidean speed of the original immersed curve. -/
theorem sectionSpeed_eq_norm_deriv (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    sectionSpeed D hRr hr θ = ‖deriv (F.toFun ∘ circlePoint D hRr hr) θ‖ := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  rw [deriv_immersion_circlePoint]
  change ‖angularTangent D (circleBase hRr hr θ)‖ = _
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  rfl

/-- The actual section curve has strictly positive physical speed everywhere. -/
theorem sectionSpeed_pos (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) : 0 < sectionSpeed D hRr hr θ := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  exact norm_pos_iff.mpr (angularTangent_ne_zero D (circleBase hRr hr θ))

/-- The constructed outward unit conormal is orthogonal to the true section-curve velocity. -/
theorem outwardConormal_circlePoint_derivative (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    inner ℝ (outwardConormal D (circlePoint D hRr hr θ))
      (mfderiv 𝓘(ℝ, ℝ) I (circlePoint D hRr hr) θ 1) = 0 := by
  rw [circlePoint_derivative]
  exact outwardConormal_angularTangent D (circleBase hRr hr θ)

end SteklovLean.RegularEndSectionCurve

/-- info: 'SteklovLean.RegularEndSectionCurve.circleBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.circleBase

/-- info: 'SteklovLean.RegularEndSectionCurve.quarterTurn_polarBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.quarterTurn_polarBase

/-- info: 'SteklovLean.RegularEndSectionCurve.contMDiff_circleBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.contMDiff_circleBase

/-- info: 'SteklovLean.RegularEndSectionCurve.baseTangentEquiv_circleBase_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.baseTangentEquiv_circleBase_derivative

/-- info: 'SteklovLean.RegularEndSectionCurve.circlePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.circlePoint

/-- info: 'SteklovLean.RegularEndSectionCurve.circlePoint_mem_endSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.circlePoint_mem_endSet

/-- info: 'SteklovLean.RegularEndSectionCurve.frameRadius_circlePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.frameRadius_circlePoint

/-- info: 'SteklovLean.RegularEndSectionCurve.circlePoint_add_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.circlePoint_add_two_pi

/-- info: 'SteklovLean.RegularEndSectionCurve.contMDiff_circlePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.contMDiff_circlePoint

/-- info: 'SteklovLean.RegularEndSectionCurve.circlePoint_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.circlePoint_derivative

/-- info: 'SteklovLean.RegularEndSectionCurve.deriv_immersion_circlePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.deriv_immersion_circlePoint

/-- info: 'SteklovLean.RegularEndSectionCurve.sectionSpeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.sectionSpeed

/-- info: 'SteklovLean.RegularEndSectionCurve.sectionSpeed_eq_norm_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.sectionSpeed_eq_norm_deriv

/-- info: 'SteklovLean.RegularEndSectionCurve.sectionSpeed_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.sectionSpeed_pos

/-- info: 'SteklovLean.RegularEndSectionCurve.outwardConormal_circlePoint_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCurve.outwardConormal_circlePoint_derivative
