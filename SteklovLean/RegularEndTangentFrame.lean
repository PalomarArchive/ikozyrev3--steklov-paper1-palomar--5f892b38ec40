module

public import SteklovLean.RegularEndPhysicalArea
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! # Actual Cartesian tangent frames of an original regular end
The differential of the original end chart, corrected by the differential of
its open-subtype source coordinates, gives a genuine linear equivalence onto
the original tangent space. The actual radius differential is computed in it.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.RegularEndTangentFrame
open ImmersionCoordinates ImmersionEuclideanFrame RegularEndCompactCore
open RegularEndClosedTail RegularEndSmoothParametrization

private theorem norm_derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hc : (1 / (2 * ‖x‖)) + (1 / (2 * ‖x‖)) = ‖x‖⁻¹ := by
    field_simp
    ring
  simpa only [Real.sqrt_sq (norm_nonneg _), two_smul, smul_add, ← add_smul, hc] using h

private theorem radial_normalization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) (hx : x ≠ 0) :
    ‖x‖⁻¹ * inner ℝ x (‖x‖⁻¹ • x) = 1 := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hn := norm_ne_zero_iff.mpr hx
  field_simp

/-- The derivative of the actual open-subtype Cartesian coordinate map. -/
def baseTangentEquiv {R : ℝ} (x : positiveExteriorBase R) :
    letI := positiveExteriorBaseChartedSpace R
    TangentSpace positiveExteriorGraphModel x ≃L[ℝ] WithLp 2 (ℝ × ℝ) := by
  letI := positiveExteriorBaseChartedSpace R
  let Φ := positiveExteriorBaseSubtypePartialDiffeomorph R
  have hx : x ∈ Φ.source := Set.mem_univ x
  exact ((PartialDiffeomorph.isLocalDiffeomorphAt
    (I := positiveExteriorGraphModel) (J := positiveExteriorGraphModel)
    (n := (1 : WithTop ℕ∞)) (φ := Φ) hx).mfderivToContinuousLinearEquiv (by norm_num)).trans
      (NormedSpace.fromTangentSpace (x : WithLp 2 (ℝ × ℝ)))

/-- This is exactly the source coordinate differential, not an assumed identification. -/
theorem baseTangentEquiv_coe {R : ℝ} (x : positiveExteriorBase R) :
    letI := positiveExteriorBaseChartedSpace R
    (baseTangentEquiv x).toContinuousLinearMap =
      mvfderiv positiveExteriorGraphModel
        (Subtype.val : positiveExteriorBase R → WithLp 2 (ℝ × ℝ)) x := by
  rfl

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The original chart constructs the actual tangent frame of this independently framed end. -/
def tangentFrame (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R) :
    WithLp 2 (ℝ × ℝ) ≃L[ℝ] TangentSpace I (D.chart x : M) := by
  letI := positiveExteriorBaseChartedSpace D.R
  exact (baseTangentEquiv x).symm.trans
    ((D.chart_isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by norm_num))

/-- The actual planar projection of the framed immersion is C2 on the original surface. -/
theorem contMDiff_frameBase (D : ExteriorRegularGraphEnd F) :
    ContMDiff I 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2 (frameBase D) := by
  let G := postcompose F D.frame
  have h := (G.immersionCoordinate_contMDiff_two 0).prodMk_space
    (G.immersionCoordinate_contMDiff_two 1)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.contMDiff.comp h

/-- The actual planar projection is inverse to the original tangent frame. -/
theorem mvfderiv_frameBase_tangentFrame (D : ExteriorRegularGraphEnd F)
    (x : positiveExteriorBase D.R) :
    (mvfderiv I (frameBase D) (D.chart x : M)).comp (tangentFrame D x).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
  let := positiveExteriorBaseChartedSpace D.R
  let P : positiveExteriorBase D.R → M := fun y ↦ (D.chart y : M)
  have hP : MDifferentiableAt positiveExteriorGraphModel I P x :=
    (D.chart_isLocalDiffeomorph x).mdifferentiableAt (by norm_num)
  have hB := ((contMDiff_frameBase D).mdifferentiable (by norm_num)) (P x)
  have heq : frameBase D ∘ P = (Subtype.val : positiveExteriorBase D.R → WithLp 2 (ℝ × ℝ)) := by
    funext y
    exact frameBase_chart D y
  have hm := mfderiv_comp x hB hP
  have hc : mvfderiv positiveExteriorGraphModel (frameBase D ∘ P) x =
      (mvfderiv I (frameBase D) (P x)).comp
        (mfderiv positiveExteriorGraphModel I P x) := by
    unfold mvfderiv
    rw [hm]
    rfl
  rw [heq, ← baseTangentEquiv_coe x] at hc
  ext v
  have hv := congrArg (fun L ↦ L ((baseTangentEquiv x).symm v)) hc
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hv
  change v = (mvfderiv I (frameBase D) (D.chart x : M)) (tangentFrame D x v) at hv
  exact hv.symm

/-- The actual radius differential in the constructed tangent frame is the Euclidean
radial covector. The radius is nonzero because the original end chart lies outside the unit disk. -/
theorem mvfderiv_frameRadius_tangentFrame (D : ExteriorRegularGraphEnd F)
    (x : positiveExteriorBase D.R) (v : WithLp 2 (ℝ × ℝ)) :
    mvfderiv I (frameRadius D) (D.chart x : M) (tangentFrame D x v) =
      ‖(x : WithLp 2 (ℝ × ℝ))‖⁻¹ * inner ℝ (x : WithLp 2 (ℝ × ℝ)) v := by
  have hx : (x : WithLp 2 (ℝ × ℝ)) ≠ 0 := by
    exact norm_pos_iff.mp (zero_lt_one.trans x.2.2)
  have hn := norm_derivative (x : WithLp 2 (ℝ × ℝ)) hx
  have hn' := hn.differentiableAt.mdifferentiableAt
  have hb := (contMDiff_frameBase D).mdifferentiable (by norm_num) (D.chart x : M)
  have hr : frameRadius D = (fun y : WithLp 2 (ℝ × ℝ) ↦ ‖y‖) ∘ frameBase D :=
    funext (frameRadius_eq_norm D)
  rw [hr]
  have hc := mvfderiv_comp_apply (D.chart x : M)
    (show MDifferentiableAt 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, ℝ)
      (fun y : WithLp 2 (ℝ × ℝ) ↦ ‖y‖) (frameBase D (D.chart x : M)) by
        simpa only [frameBase_chart] using hn') hb (tangentFrame D x v)
  rw [hc]
  simp only [mvfderiv, mfderiv_eq_fderiv]
  change fderiv ℝ (fun y : WithLp 2 (ℝ × ℝ) ↦ ‖y‖) (frameBase D (D.chart x : M))
    (mvfderiv I (frameBase D) (D.chart x : M) (tangentFrame D x v)) = _
  have hv := congrArg (fun L ↦ L v) (mvfderiv_frameBase_tangentFrame D x)
  change mvfderiv I (frameBase D) (D.chart x : M) (tangentFrame D x v) = v at hv
  rw [frameBase_chart, hn.fderiv, hv]
  rfl

/-- The genuine radial tangent, normalized to have radius derivative one. -/
def radialTangent (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R) :
    TangentSpace I (D.chart x : M) :=
  tangentFrame D x (‖(x : WithLp 2 (ℝ × ℝ))‖⁻¹ • (x : WithLp 2 (ℝ × ℝ)))

/-- The actual end radius increases at unit rate in the constructed radial direction. -/
theorem radius_radialTangent (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R) :
    mvfderiv I (frameRadius D) (D.chart x : M) (radialTangent D x) = 1 := by
  rw [radialTangent, mvfderiv_frameRadius_tangentFrame]
  exact radial_normalization _ (norm_pos_iff.mp (zero_lt_one.trans x.2.2))

/-- Every original end point is a regular point of the actual end-radius function. -/
theorem radius_covector_ne_zero (D : ExteriorRegularGraphEnd F) {p : M} (hp : p ∈ D.endSet) :
    mvfderiv I (frameRadius D) p ≠ 0 := by
  let x := D.chart.symm ⟨p, hp⟩
  have hx : (D.chart x : M) = p := by simp [x]
  rw [← hx]
  intro hz
  have h := radius_radialTangent D x
  rw [hz, zero_apply] at h
  exact zero_ne_one h

/-- The original radius is C2 on the original end, where its planar projection is nonzero. -/
theorem contMDiffOn_frameRadius (D : ExteriorRegularGraphEnd F) :
    ContMDiffOn I 𝓘(ℝ, ℝ) 2 (frameRadius D) D.endSet := by
  intro p hp
  let x := D.chart.symm ⟨p, hp⟩
  have hx : (D.chart x : M) = p := by simp [x]
  have hb : frameBase D p ≠ 0 := by
    rw [← hx, frameBase_chart]
    exact norm_pos_iff.mp (zero_lt_one.trans x.2.2)
  have heq : frameRadius D = (fun y : WithLp 2 (ℝ × ℝ) ↦ ‖y‖) ∘ frameBase D :=
    funext (frameRadius_eq_norm D)
  rw [heq]
  exact ((contDiffAt_norm ℝ hb).contMDiffAt.comp p
    (contMDiff_frameBase D p)).contMDiffWithinAt

end SteklovLean.RegularEndTangentFrame

/-- info: 'SteklovLean.RegularEndTangentFrame.baseTangentEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndTangentFrame.baseTangentEquiv

/-- info: 'SteklovLean.RegularEndTangentFrame.baseTangentEquiv_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndTangentFrame.baseTangentEquiv_coe

/-- info: 'SteklovLean.RegularEndTangentFrame.tangentFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndTangentFrame.tangentFrame

/-- info: 'SteklovLean.RegularEndTangentFrame.contMDiff_frameBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndTangentFrame.contMDiff_frameBase

/-- info: 'SteklovLean.RegularEndTangentFrame.mvfderiv_frameBase_tangentFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndTangentFrame.mvfderiv_frameBase_tangentFrame

/-- info: 'SteklovLean.RegularEndTangentFrame.mvfderiv_frameRadius_tangentFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndTangentFrame.mvfderiv_frameRadius_tangentFrame

/-- info: 'SteklovLean.RegularEndTangentFrame.radialTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndTangentFrame.radialTangent

/-- info: 'SteklovLean.RegularEndTangentFrame.radius_radialTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndTangentFrame.radius_radialTangent

/-- info: 'SteklovLean.RegularEndTangentFrame.radius_covector_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndTangentFrame.radius_covector_ne_zero

/-- info: 'SteklovLean.RegularEndTangentFrame.contMDiffOn_frameRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndTangentFrame.contMDiffOn_frameRadius
