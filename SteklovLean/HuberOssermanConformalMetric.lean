module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
-/

public import SteklovLean.RegularEndGraphMetric
public import SteklovLean.HuberOssermanBridge
public import SteklovLean.HuberOssermanConformal
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
# The explicit continuous conformal metric model

This file packages the coordinate expression `lambda (dt² + dtheta²)` as an actual continuous
Riemannian metric on a trivial finite-dimensional bundle.  It is a coordinate/model bridge only:
it does not construct a metric on the tangent bundle of a geometric end, prove Huber or Osserman,
or identify a paper end with these coordinates.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 100000

open scoped InnerProductSpace ENNReal
open InnerProductSpace
open Bornology
open MeasureTheory

namespace SteklovLean.HuberOssermanConformal

open SteklovLean.RegularEndGraph
open SteklovLean.HuberOssermanBridge

abbrev ConformalCylinderModel := GraphBase

/-- The Euclidean cylinder form used as the reference form for the conformal model.  This is an
explicit bilinear form on the model fiber, not a metric or tangent-bundle structure on a
geometric end. -/
def euclideanCylinderBilinForm : LinearMap.BilinForm ℝ ConformalCylinderModel :=
  LinearMap.mk₂ ℝ (fun v w ↦ ⟪v, w⟫_ℝ)
    (by intro v₁ v₂ w; rw [inner_add_left])
    (by intro c v w; simpa [smul_eq_mul] using real_inner_smul_left v w c)
    (by intro v w₁ w₂; rw [inner_add_right])
    (by intro c v w; simpa [smul_eq_mul] using real_inner_smul_right v w c)

@[simp] theorem euclideanCylinderBilinForm_apply
    (v w : ConformalCylinderModel) :
    euclideanCylinderBilinForm v w = ⟪v, w⟫_ℝ := by
  rfl

/- The scalar multiple used by the conformal model, kept as a `BilinForm` so that determinant
  and density statements can consume the same object as the bundled metric. -/
def conformalBilinForm (c : ℝ) : LinearMap.BilinForm ℝ ConformalCylinderModel :=
  c • euclideanCylinderBilinForm

@[simp] theorem conformalBilinForm_apply (c : ℝ) (v w : ConformalCylinderModel) :
    conformalBilinForm c v w = c * ⟪v, w⟫_ℝ := by
  simp [conformalBilinForm, euclideanCylinderBilinForm_apply]

/-- In the named Cartesian orthonormal basis, the Euclidean cylinder form has determinant one. -/
theorem euclideanCylinderBilinForm_toMatrix_det :
    (LinearMap.BilinForm.toMatrix polarCoordinateOrthonormalBasis.toBasis
      euclideanCylinderBilinForm).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [LinearMap.BilinForm.toMatrix_apply, euclideanCylinderBilinForm_apply]
  have hb (i : Fin 2) : polarCoordinateOrthonormalBasis.toBasis i =
      polarCoordinateOrthonormalBasis i :=
    congrFun polarCoordinateOrthonormalBasis.coe_toBasis i
  simp only [hb]
  rw [polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    polarCoordinateOrthonormalBasis.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]
  norm_num

/-- A supplied positive continuous factor gives the literal conformal metric on a trivial bundle.
The base `X` is arbitrary; using an arbitrary base here is deliberate, since no manifold or end
chart is being smuggled into the construction. -/
def conformalContinuousRiemannianMetric {X : Type*} [TopologicalSpace X]
    (lambda : X → ℝ) (hlambda : ∀ x, 0 < lambda x) (hcont : Continuous lambda) :
    Bundle.ContinuousRiemannianMetric ConformalCylinderModel
      (fun _ : X ↦ ConformalCylinderModel) where
  inner := fun x ↦ lambda x •
    (innerSL ℝ : ConformalCylinderModel →L[ℝ] ConformalCylinderModel →L[ℝ] ℝ)
  symm := fun x v w ↦ by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    change lambda x * (⟪v, w⟫_ℝ) = lambda x * (⟪w, v⟫_ℝ)
    rw [real_inner_comm]
  pos := fun x v hv ↦ by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    change 0 < lambda x * (⟪v, v⟫_ℝ)
    exact mul_pos (hlambda x) (real_inner_self_pos.mpr hv)
  isVonNBounded := fun x ↦ by
    let r : ℝ := Real.sqrt (1 / lambda x)
    have hr : 0 < r := by
      dsimp [r]
      have hpos : 0 < lambda x := hlambda x
      positivity
    have hball : Metric.ball (0 : ConformalCylinderModel) r =
        {v : ConformalCylinderModel | (lambda x • (innerSL ℝ :
          ConformalCylinderModel →L[ℝ] ConformalCylinderModel →L[ℝ] ℝ)) v v < 1} := by
      ext v
      simp only [Metric.mem_ball, dist_zero_right, ContinuousLinearMap.smul_apply,
        smul_eq_mul, norm_eq_sqrt_real_inner, Set.mem_setOf_eq]
      have hpos : 0 < lambda x := hlambda x
      have hnonneg : 0 ≤ 1 / lambda x := (one_div_pos.mpr hpos).le
      rw [Real.sqrt_lt' hr, Real.sq_sqrt hnonneg]
      dsimp [r]
      constructor
      · intro hv
        have hmul := (lt_div_iff₀ hpos).1 hv
        simpa [mul_comm] using hmul
      · intro hv
        apply (lt_div_iff₀ hpos).2
        simpa [mul_comm] using hv
    rw [← hball]
    exact NormedSpace.isVonNBounded_ball ℝ ConformalCylinderModel r
  continuous := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    have hinner : Continuous (fun x ↦ lambda x •
        (innerSL ℝ : ConformalCylinderModel →L[ℝ] ConformalCylinderModel →L[ℝ] ℝ)) :=
      hcont.smul continuous_const
    convert! hinner.continuousAt
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]

/-- The metric's fiberwise bilinear form is exactly `lambda` times the Euclidean inner product. -/
theorem conformalContinuousRiemannianMetric_inner_apply
    {X : Type*} [TopologicalSpace X]
    (lambda : X → ℝ) (hlambda : ∀ x, 0 < lambda x) (hcont : Continuous lambda)
    (x : X) (v w : ConformalCylinderModel) :
    (conformalContinuousRiemannianMetric lambda hlambda hcont).inner x v w =
      lambda x * ⟪v, w⟫_ℝ := by
  rfl

/- The bundled metric and the corresponding bilinear form have the same pointwise scalar form.
  The statement is deliberately pointwise because the bundled inner has a continuous-linear-map
  codomain, whereas `LinearMap.BilinForm` uses an ordinary linear-map codomain. -/
theorem conformalContinuousRiemannianMetric_inner_eq_conformalBilinForm
    {X : Type*} [TopologicalSpace X]
    (lambda : X → ℝ) (hlambda : ∀ x, 0 < lambda x) (hcont : Continuous lambda)
    (x : X) (v w : ConformalCylinderModel) :
    (conformalContinuousRiemannianMetric lambda hlambda hcont).inner x v w =
      conformalBilinForm (lambda x) v w := by
  simp [conformalBilinForm, conformalContinuousRiemannianMetric_inner_apply]

/- The explicit pole-coordinate differential pulls the Euclidean plane metric back to the
   conformal metric on the `WithLp 2` cylinder model.  The `ofLp` maps are written out so that
   this is an actual metric identity on the stated model carrier, rather than an identification
   of the carrier's normed-space structure with a geometric end. -/
theorem cylinderPoleCoordUncurried_pullback_modelConformalMetric
    (p v w : ConformalCylinderModel) :
    ⟪HuberOssermanBridge.cylinderPoleCoordUncurriedFDeriv (WithLp.ofLp p) (WithLp.ofLp v),
      HuberOssermanBridge.cylinderPoleCoordUncurriedFDeriv (WithLp.ofLp p) (WithLp.ofLp w)⟫_ℝ =
      (conformalContinuousRiemannianMetric
        (fun x : ConformalCylinderModel ↦
          modelConformalCoordinateFactor (WithLp.ofLp x))
        (fun x ↦ modelConformalCoordinateFactor_pos (WithLp.ofLp x))
        (continuous_modelConformalCoordinateFactor.comp
          (WithLp.prod_continuous_ofLp 2 ℝ ℝ))).inner p v w := by
  rw [conformalContinuousRiemannianMetric_inner_apply]
  rw [HuberOssermanBridge.real_inner_cylinderPoleCoordUncurriedFDeriv_apply]
  simp only [modelConformalCoordinateFactor, WithLp.prod_inner_apply]
  simp only [Real.inner_apply]

/- The explicit pole map is conformal on the `WithLp` cylinder model.  This is the flat model's
   genuine `ConformalAt` statement; it does not identify the model with a geometric end chart. -/
theorem conformalAt_cylinderPoleCoordUncurried_model (p : ConformalCylinderModel) :
    ConformalAt
      (HuberOssermanBridge.cylinderPoleCoordUncurried ∘ WithLp.ofLp) p := by
  have hderiv : HasFDerivAt
      (HuberOssermanBridge.cylinderPoleCoordUncurried ∘ WithLp.ofLp)
      ((HuberOssermanBridge.cylinderPoleCoordUncurriedFDeriv (WithLp.ofLp p)).comp
        (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toContinuousLinearMap) p := by
    exact
      (HuberOssermanBridge.hasFDerivAt_cylinderPoleCoordUncurried (WithLp.ofLp p)).comp p
        (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toContinuousLinearMap.hasFDerivAt
  rw [conformalAt_iff hderiv]
  refine ⟨Real.exp (2 * (WithLp.ofLp p).1), by positivity, ?_⟩
  intro u v
  change
    ⟪HuberOssermanBridge.cylinderPoleCoordUncurriedFDeriv (WithLp.ofLp p) (WithLp.ofLp u),
      HuberOssermanBridge.cylinderPoleCoordUncurriedFDeriv (WithLp.ofLp p) (WithLp.ofLp v)⟫_ℝ =
      Real.exp (2 * (WithLp.ofLp p).1) * ⟪u, v⟫_ℝ
  rw [HuberOssermanBridge.real_inner_cylinderPoleCoordUncurriedFDeriv_apply]
  simp only [WithLp.prod_inner_apply, Real.inner_apply]

/- The factor selected by Mathlib's conformality witness is the explicit model factor.  The
   equality is on the flat `WithLp` carrier and is not an intrinsic metric asymptotic. -/
theorem conformalFactorAt_cylinderPoleCoordUncurried_model (p : ConformalCylinderModel) :
    conformalFactorAt (conformalAt_cylinderPoleCoordUncurried_model p) =
      modelConformalCoordinateFactor (WithLp.ofLp p) := by
  have hderiv : HasFDerivAt
      (HuberOssermanBridge.cylinderPoleCoordUncurried ∘ WithLp.ofLp)
      ((HuberOssermanBridge.cylinderPoleCoordUncurriedFDeriv (WithLp.ofLp p)).comp
        (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toContinuousLinearMap) p := by
    exact
      (HuberOssermanBridge.hasFDerivAt_cylinderPoleCoordUncurried (WithLp.ofLp p)).comp p
        (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toContinuousLinearMap.hasFDerivAt
  have h := conformalFactorAt_inner_eq_mul_inner'
    (conformalAt_cylinderPoleCoordUncurried_model p)
    (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 0)
  rw [hderiv.fderiv] at h
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [HuberOssermanBridge.real_inner_cylinderPoleCoordUncurriedFDeriv_apply] at h
  simpa [modelConformalCoordinateFactor, polarCoordinateOrthonormalBasis_zero] using h.symm

/- The following determinant identity is the finite-dimensional algebra needed before a genuine
  chart-volume calculation.  It is stated for an arbitrary bilinear form and two-element basis,
  so it does not manufacture a preferred global frame or identify this model with a surface
  tangent bundle. -/
theorem det_toMatrix_smul_bilinForm_fin_two
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (B : LinearMap.BilinForm ℝ E)
    (b : Module.Basis (Fin 2) ℝ E) :
    (LinearMap.BilinForm.toMatrix b (c • B)).det =
      c ^ 2 * (LinearMap.BilinForm.toMatrix b B).det := by
  rw [Matrix.det_fin_two]
  rw [Matrix.det_fin_two]
  simp only [LinearMap.BilinForm.toMatrix_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/- Taking the nonnegative square root gives the corresponding two-dimensional density scaling.
  This is the algebraic precursor to a chart-volume formula; it is not a measure-pullback
  theorem. -/
theorem sqrt_det_toMatrix_smul_bilinForm_fin_two_of_nonneg
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} (hc : 0 ≤ c) (B : LinearMap.BilinForm ℝ E)
    (b : Module.Basis (Fin 2) ℝ E) :
    Real.sqrt ((LinearMap.BilinForm.toMatrix b (c • B)).det) =
      c * Real.sqrt ((LinearMap.BilinForm.toMatrix b B).det) := by
    rw [det_toMatrix_smul_bilinForm_fin_two c B b,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_nonneg hc]

/- This is the exact two-dimensional density scaling for the bundled conformal metric.  It is
  still a model-carrier statement; no chart-volume or Hausdorff-area theorem is inferred. -/
theorem sqrt_det_toMatrix_conformalBilinForm
    {X : Type*} [TopologicalSpace X]
    (lambda : X → ℝ) (hlambda : ∀ x, 0 < lambda x) (hcont : Continuous lambda)
    (x : X) (b : Module.Basis (Fin 2) ℝ ConformalCylinderModel) :
    Real.sqrt ((LinearMap.BilinForm.toMatrix b
      (conformalBilinForm (lambda x))).det) =
      lambda x * Real.sqrt ((LinearMap.BilinForm.toMatrix b euclideanCylinderBilinForm).det) := by
  exact sqrt_det_toMatrix_smul_bilinForm_fin_two_of_nonneg
    (le_of_lt (hlambda x)) euclideanCylinderBilinForm b

/- A future geometric conformal chart can be consumed through Mathlib's intrinsic conformal
  factor: its differential pulls the Euclidean cylinder pairing back to that factor times the
  cylinder pairing.  This is a pointwise differential theorem, not a construction of the chart,
  its metric, or its Laplace--Beltrami operator. -/
theorem conformalAt_fderiv_inner_eq_conformalBilinForm
    {f : ConformalCylinderModel → ℂ} {p : ConformalCylinderModel}
    (h : ConformalAt f p) (v w : ConformalCylinderModel) :
    ⟪(fderiv ℝ f p) v, (fderiv ℝ f p) w⟫_ℝ =
      conformalBilinForm (conformalFactorAt h) v w := by
  rw [conformalFactorAt_inner_eq_mul_inner' h, conformalBilinForm_apply]

/- In the two-dimensional cylinder source, the same pointwise conformality has the exact
  Hausdorff-density consequence for the tangent linear map.  The theorem uses only the standard
  finite-dimensional Gram determinant API; it remains a tangent-level statement and does not
  assert a nonlinear area formula for a conformal chart. -/
theorem conformalAt_fderiv_normDet_eq_conformalFactor
    {f : ConformalCylinderModel → ℂ} {p : ConformalCylinderModel}
    (h : ConformalAt f p) :
    (fderiv ℝ f p).toLinearMap.normDet = conformalFactorAt h := by
  have hsq := LinearMap.normDet_sq_eq_det_gram
    (fderiv ℝ f p).toLinearMap polarCoordinateOrthonormalBasis
  have h00 :
      ⟪(fderiv ℝ f p).toLinearMap (polarCoordinateOrthonormalBasis 0),
        (fderiv ℝ f p).toLinearMap (polarCoordinateOrthonormalBasis 0)⟫_ℝ =
        conformalFactorAt h *
          ⟪polarCoordinateOrthonormalBasis 0, polarCoordinateOrthonormalBasis 0⟫_ℝ := by
    simpa only [ContinuousLinearMap.coe_coe] using conformalFactorAt_inner_eq_mul_inner' h
      (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 0)
  have h11 :
      ⟪(fderiv ℝ f p).toLinearMap (polarCoordinateOrthonormalBasis 1),
        (fderiv ℝ f p).toLinearMap (polarCoordinateOrthonormalBasis 1)⟫_ℝ =
        conformalFactorAt h *
          ⟪polarCoordinateOrthonormalBasis 1, polarCoordinateOrthonormalBasis 1⟫_ℝ := by
    simpa only [ContinuousLinearMap.coe_coe] using conformalFactorAt_inner_eq_mul_inner' h
      (polarCoordinateOrthonormalBasis 1) (polarCoordinateOrthonormalBasis 1)
  have h01 :
      ⟪(fderiv ℝ f p).toLinearMap (polarCoordinateOrthonormalBasis 0),
        (fderiv ℝ f p).toLinearMap (polarCoordinateOrthonormalBasis 1)⟫_ℝ =
        conformalFactorAt h *
          ⟪polarCoordinateOrthonormalBasis 0, polarCoordinateOrthonormalBasis 1⟫_ℝ := by
    simpa only [ContinuousLinearMap.coe_coe] using conformalFactorAt_inner_eq_mul_inner' h
      (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 1)
  have h10 :
      ⟪(fderiv ℝ f p).toLinearMap (polarCoordinateOrthonormalBasis 1),
        (fderiv ℝ f p).toLinearMap (polarCoordinateOrthonormalBasis 0)⟫_ℝ =
        conformalFactorAt h *
          ⟪polarCoordinateOrthonormalBasis 1, polarCoordinateOrthonormalBasis 0⟫_ℝ := by
    simpa only [ContinuousLinearMap.coe_coe] using conformalFactorAt_inner_eq_mul_inner' h
      (polarCoordinateOrthonormalBasis 1) (polarCoordinateOrthonormalBasis 0)
  rw [Matrix.det_fin_two] at hsq
  simp only [Matrix.gram, Matrix.of_apply] at hsq
  rw [h00, h11, h01, h10,
    polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    polarCoordinateOrthonormalBasis.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)] at hsq
  norm_num at hsq
  have hnonneg : 0 ≤ (fderiv ℝ f p).toLinearMap.normDet :=
    LinearMap.normDet_nonneg _
  have hcpos : 0 < conformalFactorAt h := conformalFactorAt_pos h
  nlinarith

/- The corresponding flat Jacobian density is exactly the same growing model factor. -/
theorem cylinderPoleCoordUncurried_model_normDet_eq_exp_two (p : ConformalCylinderModel) :
    (fderiv ℝ (HuberOssermanBridge.cylinderPoleCoordUncurried ∘ WithLp.ofLp) p).toLinearMap.normDet =
      modelConformalCoordinateFactor (WithLp.ofLp p) := by
  rw [conformalAt_fderiv_normDet_eq_conformalFactor
    (conformalAt_cylinderPoleCoordUncurried_model p)]
  exact conformalFactorAt_cylinderPoleCoordUncurried_model p

/- The same normDet identity for a conformal map whose source and target are both the complex
   plane.  This specialization is the exact form consumed by the equal-dimensional change of
   variables theorem below; it is still a theorem about a supplied flat chart, not Huber
   uniformization or an induced area measure on a surface. -/
theorem conformalAt_fderiv_normDet_eq_conformalFactor_complex
    {f : ℂ → ℂ} {p : ℂ} (h : ConformalAt f p) :
    (fderiv ℝ f p).toLinearMap.normDet = conformalFactorAt h := by
  have hsq := LinearMap.normDet_sq_eq_det_gram
    (fderiv ℝ f p).toLinearMap Complex.orthonormalBasisOneI
  have h00 :
      ⟪(fderiv ℝ f p).toLinearMap (Complex.orthonormalBasisOneI 0),
        (fderiv ℝ f p).toLinearMap (Complex.orthonormalBasisOneI 0)⟫_ℝ =
        conformalFactorAt h *
          ⟪Complex.orthonormalBasisOneI 0, Complex.orthonormalBasisOneI 0⟫_ℝ := by
    simpa only [ContinuousLinearMap.coe_coe] using conformalFactorAt_inner_eq_mul_inner' h
      (Complex.orthonormalBasisOneI 0) (Complex.orthonormalBasisOneI 0)
  have h11 :
      ⟪(fderiv ℝ f p).toLinearMap (Complex.orthonormalBasisOneI 1),
        (fderiv ℝ f p).toLinearMap (Complex.orthonormalBasisOneI 1)⟫_ℝ =
        conformalFactorAt h *
          ⟪Complex.orthonormalBasisOneI 1, Complex.orthonormalBasisOneI 1⟫_ℝ := by
    simpa only [ContinuousLinearMap.coe_coe] using conformalFactorAt_inner_eq_mul_inner' h
      (Complex.orthonormalBasisOneI 1) (Complex.orthonormalBasisOneI 1)
  have h01 :
      ⟪(fderiv ℝ f p).toLinearMap (Complex.orthonormalBasisOneI 0),
        (fderiv ℝ f p).toLinearMap (Complex.orthonormalBasisOneI 1)⟫_ℝ =
        conformalFactorAt h *
          ⟪Complex.orthonormalBasisOneI 0, Complex.orthonormalBasisOneI 1⟫_ℝ := by
    simpa only [ContinuousLinearMap.coe_coe] using conformalFactorAt_inner_eq_mul_inner' h
      (Complex.orthonormalBasisOneI 0) (Complex.orthonormalBasisOneI 1)
  have h10 :
      ⟪(fderiv ℝ f p).toLinearMap (Complex.orthonormalBasisOneI 1),
        (fderiv ℝ f p).toLinearMap (Complex.orthonormalBasisOneI 0)⟫_ℝ =
        conformalFactorAt h *
          ⟪Complex.orthonormalBasisOneI 1, Complex.orthonormalBasisOneI 0⟫_ℝ := by
    simpa only [ContinuousLinearMap.coe_coe] using conformalFactorAt_inner_eq_mul_inner' h
      (Complex.orthonormalBasisOneI 1) (Complex.orthonormalBasisOneI 0)
  rw [Matrix.det_fin_two] at hsq
  simp only [Matrix.gram, Matrix.of_apply] at hsq
  rw [h00, h11, h01, h10,
    Complex.orthonormalBasisOneI.inner_eq_one,
    Complex.orthonormalBasisOneI.inner_eq_one,
    Complex.orthonormalBasisOneI.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    Complex.orthonormalBasisOneI.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)] at hsq
  norm_num at hsq
  have hnonneg : 0 ≤ (fderiv ℝ f p).toLinearMap.normDet :=
    LinearMap.normDet_nonneg _
  have hcpos : 0 < conformalFactorAt h := conformalFactorAt_pos h
  nlinarith

/- Complex inversion has the expected squared conformal scale.  This is still a flat chart
   calculation, but it makes the puncture-side density explicit for the tail consumers. -/
theorem conformalFactorAt_reciprocal_eq_inv_norm_four {z : ℂ} (hz : z ≠ 0) :
    conformalFactorAt (HuberOssermanBridge.conformalAt_reciprocal z hz) =
      (‖z‖⁻¹) ^ 4 := by
  have hfd := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have h := conformalFactorAt_inner_eq_mul_inner'
    (HuberOssermanBridge.conformalAt_reciprocal z hz) (1 : ℂ) (1 : ℂ)
  rw [hfd.fderiv] at h
  calc
    conformalFactorAt (HuberOssermanBridge.conformalAt_reciprocal z hz) =
        ‖z‖⁻¹ * ‖z‖⁻¹ * (‖z‖⁻¹ * ‖z‖⁻¹) := by
      simpa [real_inner_self_eq_norm_sq, norm_inv, pow_two] using h.symm
    _ = (‖z‖⁻¹) ^ 4 := by ring

/- Along the explicit puncture coordinate, the puncture Jacobian square and reciprocal-chart
   conformal factor combine to the growing cylinder density. -/
theorem conformalFactorAt_reciprocal_mul_sq_norm_cylinderPunctureCoord (t θ : ℝ) :
    conformalFactorAt
        (HuberOssermanBridge.conformalAt_reciprocal
          (HuberOssermanBridge.cylinderPunctureCoord t θ)
          (HuberOssermanBridge.cylinderPunctureCoord_ne_zero t θ)) *
        ‖HuberOssermanBridge.cylinderPunctureCoord t θ‖ ^ 2 =
      Real.exp (2 * t) := by
  rw [conformalFactorAt_reciprocal_eq_inv_norm_four
      (HuberOssermanBridge.cylinderPunctureCoord_ne_zero t θ),
    HuberOssermanBridge.norm_cylinderPunctureCoord]
  have he : (Real.exp (-t))⁻¹ = Real.exp t := by
    rw [Real.exp_neg]
    simp
  have hpow2 : Real.exp t ^ 2 = Real.exp (2 * t) := by
    calc
      Real.exp t ^ 2 = Real.exp t * Real.exp t := by ring
      _ = Real.exp (t + t) := by rw [← Real.exp_add]
      _ = Real.exp (2 * t) := by congr 1 <;> ring
  have hnegpow2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    calc
      Real.exp (-t) ^ 2 = Real.exp (-t) * Real.exp (-t) := by ring
      _ = Real.exp (-t + -t) := by rw [← Real.exp_add]
      _ = Real.exp (-2 * t) := by congr 1 <;> ring
  have hpow4 : Real.exp t ^ 4 = Real.exp (4 * t) := by
    calc
      Real.exp t ^ 4 = (Real.exp t ^ 2) ^ 2 := by ring
      _ = Real.exp (2 * t) ^ 2 := by rw [hpow2]
      _ = Real.exp (2 * t) * Real.exp (2 * t) := by ring
      _ = Real.exp (2 * t + 2 * t) := by rw [← Real.exp_add]
      _ = Real.exp (4 * t) := by congr 1 <;> ring
  rw [he, hpow4, hnegpow2, ← Real.exp_add]
  congr 1
  ring

/- The same chain-density identity descends to the actual angular quotient. -/
theorem conformalFactorAt_reciprocal_mul_sq_norm_cylinderPunctureCoordCircle
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    conformalFactorAt
        (HuberOssermanBridge.conformalAt_reciprocal
          (HuberOssermanBridge.cylinderPunctureCoordCircle t θ)
          (HuberOssermanBridge.cylinderPunctureCoordCircle_ne_zero t θ)) *
        ‖HuberOssermanBridge.cylinderPunctureCoordCircle t θ‖ ^ 2 =
      modelConformalCoordinateFactorCircle (t, θ) := by
  obtain ⟨φ, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
  change conformalFactorAt
      (HuberOssermanBridge.conformalAt_reciprocal
        (HuberOssermanBridge.cylinderPunctureCoordCircle t (φ : AddCircle (2 * Real.pi)))
        (HuberOssermanBridge.cylinderPunctureCoordCircle_ne_zero t (φ : AddCircle (2 * Real.pi)))) *
      ‖HuberOssermanBridge.cylinderPunctureCoordCircle t (φ : AddCircle (2 * Real.pi))‖ ^ 2 =
    modelConformalCoordinateFactorCircle (t, (φ : AddCircle (2 * Real.pi)))
  simpa only [HuberOssermanBridge.cylinderPunctureCoordCircle_coe,
    modelConformalCoordinateFactorCircle_coe, modelConformalCoordinateFactor] using
    conformalFactorAt_reciprocal_mul_sq_norm_cylinderPunctureCoord t φ

/- The named cylinder density is also the squared radius of the explicit pole carrier. -/
theorem modelConformalCoordinateFactorCircle_eq_norm_sq_cylinderPoleCoordCircle
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    modelConformalCoordinateFactorCircle (t, θ) =
      ‖HuberOssermanBridge.cylinderPoleCoordCircle t θ‖ ^ 2 := by
  rw [HuberOssermanBridge.norm_cylinderPoleCoordCircle]
  unfold modelConformalCoordinateFactorCircle
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/- The same exact density identity can be read on a supplied annular chart after transporting
   the explicit pole carrier.  This remains a model/chart seam: no induced geometric metric is
   being constructed or identified here. -/
theorem modelConformalCoordinateFactorCircle_eq_norm_sq_poleExteriorTailHomeomorph_of_topologicalAnnularChart
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi)) (x : X) :
    modelConformalCoordinateFactorCircle ((hX x).1.1, (hX x).2) =
      ‖(HuberOssermanBridge.poleExteriorTailHomeomorph_of_topologicalAnnularChart t₀ hX x : ℂ)‖ ^ 2 := by
  rw [HuberOssermanBridge.poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply,
    HuberOssermanBridge.cylinderPoleCoordTailHomeomorph_apply]
  exact modelConformalCoordinateFactorCircle_eq_norm_sq_cylinderPoleCoordCircle
    ((hX x).1 : ℝ) (hX x).2

/- For a globally differentiable injective complex conformal map, the preceding density identity
   feeds directly into Mathlib's equal-dimensional change-of-variables theorem.  The map and its
   conformality are supplied; this is a chart-level consumer and makes no claim that a geometric
   end has such a chart. -/
theorem map_withDensity_conformalFactor_fderiv_eq_volume_restrict_complex
    {f : ℂ → ℂ} (hconf : ∀ p, ConformalAt f p) (hdf : Differentiable ℝ f)
    (hinj : Function.Injective f) :
    Measure.map f (volume.withDensity fun p ↦
      ENNReal.ofReal (conformalFactorAt (hconf p))) =
      volume.restrict (Set.range f) := by
  have hmap := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
    (E := ℂ) (s := (Set.univ : Set ℂ)) (f := f)
    (f' := fun p ↦ fderiv ℝ f p) volume MeasurableSet.univ.nullMeasurableSet
    (fun p hp ↦ (hdf p).hasFDerivAt.hasFDerivWithinAt) hinj.injOn
  have hdensity :
      (fun p : ℂ ↦ ENNReal.ofReal |(fderiv ℝ f p).toLinearMap.det|) =
        (fun p : ℂ ↦ ENNReal.ofReal (conformalFactorAt (hconf p))) := by
    funext p
    rw [← LinearMap.normDet_eq_abs_det,
      conformalAt_fderiv_normDet_eq_conformalFactor_complex (hconf p)]
  rw [← hdensity]
  simpa only [Measure.restrict_univ, Set.image_univ] using hmap

/- The tail-local form is the one needed for a chart whose domain is only an annular or
   punctured-disk region.  Equality of the two densities is used only almost everywhere for the
   restricted source measure; no extension across the omitted boundary is introduced. -/
open scoped Classical in
theorem map_restrict_withDensity_conformalFactor_fderiv_eq_volume_restrict_complex
    {f : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hconf : ∀ p ∈ s, ConformalAt f p)
    (hdf : ∀ p ∈ s, HasFDerivWithinAt f (fderiv ℝ f p) s p)
    (hinj : Set.InjOn f s) :
    Measure.map f ((volume.restrict s).withDensity fun p ↦
      ENNReal.ofReal (if hp : p ∈ s then conformalFactorAt (hconf p hp) else 0)) =
      volume.restrict (f '' s) := by
  classical
  have hmap := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
    (E := ℂ) (s := s) (f := f) (f' := fun p ↦ fderiv ℝ f p) volume hs.nullMeasurableSet hdf hinj
  have hdensity :
      (fun p : ℂ ↦ ENNReal.ofReal |(fderiv ℝ f p).toLinearMap.det|) =ᵐ[volume.restrict s]
        (fun p : ℂ ↦ ENNReal.ofReal
          (if hps : p ∈ s then conformalFactorAt (hconf p hps) else 0)) := by
    filter_upwards [ae_restrict_mem hs] with p hp
    simp only [dif_pos hp]
    rw [← LinearMap.normDet_eq_abs_det,
      conformalAt_fderiv_normDet_eq_conformalFactor_complex (hconf p hp)]
  rw [withDensity_congr_ae hdensity] at hmap
  exact hmap

/- The reciprocal pole chart now has a concrete tail-level measure consumer.  The source and
   target are the explicit flat punctured-disk and exterior carriers; this is not an induced-area
   statement for a surface end. -/
open scoped Classical in
theorem map_reciprocal_restrict_withDensity_conformalFactor_eq_volume_restrict_poleExteriorTail
    (t₀ : ℝ) :
    Measure.map (fun z : ℂ ↦ z⁻¹)
        ((volume.restrict {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}).withDensity
          (fun p : ℂ ↦ ENNReal.ofReal
            (@dite ℝ (p ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)})
              (Classical.propDecidable _) (fun hp ↦
                conformalFactorAt (conformalAt_reciprocal p hp.1)) (fun _ ↦ 0)))) =
      volume.restrict {z : ℂ | Real.exp t₀ < ‖z‖} := by
  have hs : MeasurableSet {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    exact (isOpen_compl_singleton.inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hconf : ∀ p ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)},
      ConformalAt (fun z : ℂ ↦ z⁻¹) p := by
    intro p hp
    exact conformalAt_reciprocal p hp.1
  have hdf : ∀ p ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)},
      HasFDerivWithinAt (fun z : ℂ ↦ z⁻¹) (fderiv ℝ (fun z : ℂ ↦ z⁻¹) p)
        {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} p := by
    intro p hp
    have hfd := (hasDerivAt_inv hp.1).hasFDerivAt.restrictScalars ℝ
    rw [hfd.fderiv]
    exact hfd.hasFDerivWithinAt
  have hinj : Set.InjOn (fun z : ℂ ↦ z⁻¹)
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    intro p hp q hq hpq
    have hinv := congrArg (fun z : ℂ ↦ z⁻¹) hpq
    simpa [hp.1, hq.1] using hinv
  have hmap := map_restrict_withDensity_conformalFactor_fderiv_eq_volume_restrict_complex
    hs hconf hdf hinj
  have himage : (fun z : ℂ ↦ z⁻¹) ''
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} =
      {z : ℂ | Real.exp t₀ < ‖z‖} := by
    change reciprocalOpenPartialHomeomorph ''
        {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} = _
    exact reciprocalOpenPartialHomeomorph_image_puncturedDiskTail t₀
  rw [himage] at hmap
  exact hmap

/- The corresponding nonnegative test-function form is the exact integral consumer for a
   measurable chart-tail.  It is still an equal-dimensional supplied-chart statement: no surface
   measure or intrinsic end geometry is introduced by this rewrite. -/
open scoped Classical in
theorem lintegral_image_eq_lintegral_restrict_conformalFactor_mul_complex
    {f : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hconf : ∀ p ∈ s, ConformalAt f p)
    (hdf : ∀ p ∈ s, HasFDerivWithinAt f (fderiv ℝ f p) s p)
    (hinj : Set.InjOn f s) (g : ℂ → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂volume =
      ∫⁻ x in s,
        ENNReal.ofReal (if hp : x ∈ s then conformalFactorAt (hconf x hp) else 0) * g (f x)
          ∂volume := by
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hdf hinj g]
  apply setLIntegral_congr_fun hs
  intro x hx
  simp only [dif_pos hx]
  rw [← LinearMap.normDet_eq_abs_det,
    conformalAt_fderiv_normDet_eq_conformalFactor_complex (hconf x hx)]

/- The reciprocal tail has the matching integral consumer.  Its source and target are still
   explicit flat carriers, so this is not an intrinsic area or end-volume statement. -/
open scoped Classical in
theorem lintegral_poleExteriorTail_eq_lintegral_puncturedDiskTail_conformalFactor_mul
    (t₀ : ℝ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ y in {z : ℂ | Real.exp t₀ < ‖z‖}, g y ∂volume =
      ∫⁻ x in {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)},
        ENNReal.ofReal
            (@dite ℝ (x ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)})
              (Classical.propDecidable _) (fun hp ↦
                conformalFactorAt (conformalAt_reciprocal x hp.1)) (fun _ ↦ 0)) *
          g (x⁻¹) ∂volume := by
  have hs : MeasurableSet {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    exact (isOpen_compl_singleton.inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hconf : ∀ p ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)},
      ConformalAt (fun z : ℂ ↦ z⁻¹) p := by
    intro p hp
    exact conformalAt_reciprocal p hp.1
  have hdf : ∀ p ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)},
      HasFDerivWithinAt (fun z : ℂ ↦ z⁻¹) (fderiv ℝ (fun z : ℂ ↦ z⁻¹) p)
        {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} p := by
    intro p hp
    have hfd := (hasDerivAt_inv hp.1).hasFDerivAt.restrictScalars ℝ
    rw [hfd.fderiv]
    exact hfd.hasFDerivWithinAt
  have hinj : Set.InjOn (fun z : ℂ ↦ z⁻¹)
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    intro p hp q hq hpq
    have hinv := congrArg (fun z : ℂ ↦ z⁻¹) hpq
    simpa [hp.1, hq.1] using hinv
  have hlin := lintegral_image_eq_lintegral_restrict_conformalFactor_mul_complex
    hs hconf hdf hinj g
  have himage : (fun z : ℂ ↦ z⁻¹) ''
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} =
      {z : ℂ | Real.exp t₀ < ‖z‖} := by
    change reciprocalOpenPartialHomeomorph ''
        {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} = _
    exact reciprocalOpenPartialHomeomorph_image_puncturedDiskTail t₀
  rw [himage] at hlin
  exact hlin

/- The equal-dimensional Jacobian theorem can be stated directly with Mathlib's intrinsic
   `normDet` density.  This is the precise measure bridge available for a supplied conformal
   carrier; it is not the missing codimension-one graph area formula and does not construct a
   geometric end. -/
theorem map_withDensity_normDet_fderiv_eq_volume_restrict
    {f : ConformalCylinderModel → ConformalCylinderModel}
    {f' : ConformalCylinderModel → ConformalCylinderModel →L[ℝ] ConformalCylinderModel}
    {s : Set ConformalCylinderModel} (hs : NullMeasurableSet s volume)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : Set.InjOn f s) :
    Measure.map f ((volume.restrict s).withDensity fun x ↦
      ENNReal.ofReal (f' x).toLinearMap.normDet) = volume.restrict (f '' s) := by
  simpa only [LinearMap.normDet_eq_abs_det] using
    (MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar volume hs hf' hf)

/- The same equal-dimensional bridge in integral form exposes a supplied conformal factor directly.
   The determinant-to-`normDet` rewrite is the only geometric input here; all hypotheses remain
   explicit, so this theorem is a consumer for a future chart rather than a chart construction. -/
theorem lintegral_image_eq_lintegral_conformalFactor_mul
    {f : ConformalCylinderModel → ConformalCylinderModel}
    {f' : ConformalCylinderModel → ConformalCylinderModel →L[ℝ] ConformalCylinderModel}
    {s : Set ConformalCylinderModel} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : Set.InjOn f s)
    {lambda : ConformalCylinderModel → ℝ}
    (hlambda : ∀ x ∈ s, (f' x).toLinearMap.normDet = lambda x)
    (g : ConformalCylinderModel → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂volume =
      ∫⁻ x in s, ENNReal.ofReal (lambda x) * g (f x) ∂volume := by
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf' hf g]
  apply setLIntegral_congr_fun hs
  intro x hx
  change ENNReal.ofReal |(f' x).det| * g (f x) =
    ENNReal.ofReal (lambda x) * g (f x)
  rw [← hlambda x hx, LinearMap.normDet_eq_abs_det]

/- The factor selected by Mathlib's existential definition is uniquely recovered from the
  squared norm of the derivative on one unit cylinder direction.  This makes the factor's
  continuity available when a separately supplied conformal chart has a continuous derivative;
  it still does not construct such a chart from a geometric end. -/
theorem conformalFactorAt_eq_norm_sq_fderiv_polar_basis_zero
    {f : ConformalCylinderModel → ℂ} {p : ConformalCylinderModel}
    (h : ConformalAt f p) :
    conformalFactorAt h =
      ‖(fderiv ℝ f p) (polarCoordinateOrthonormalBasis 0)‖ ^ 2 := by
  have h00 := conformalFactorAt_inner_eq_mul_inner' h
    (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 0)
  calc
    conformalFactorAt h =
        ⟪(fderiv ℝ f p) (polarCoordinateOrthonormalBasis 0),
          (fderiv ℝ f p) (polarCoordinateOrthonormalBasis 0)⟫_ℝ := by
      rw [h00, polarCoordinateOrthonormalBasis.inner_eq_one, mul_one]
    _ = ‖(fderiv ℝ f p) (polarCoordinateOrthonormalBasis 0)‖ ^ 2 :=
      real_inner_self_eq_norm_sq _

theorem continuous_conformalFactorAt_of_continuous_fderiv_polar_basis_zero
    {f : ConformalCylinderModel → ℂ}
    (h : ∀ p, ConformalAt f p)
    (hcont : Continuous
      (fun p => (fderiv ℝ f p) (polarCoordinateOrthonormalBasis 0))) :
    Continuous (fun p => conformalFactorAt (h p)) := by
  have heq : (fun p => conformalFactorAt (h p)) =
      (fun p => ‖(fderiv ℝ f p) (polarCoordinateOrthonormalBasis 0)‖ ^ 2) := by
    funext p
    exact conformalFactorAt_eq_norm_sq_fderiv_polar_basis_zero (h p)
  rw [heq]
  exact (continuous_norm.comp hcont).pow 2

theorem continuous_conformalFactorAt_of_contDiff_two
    {f : ConformalCylinderModel → ℂ}
    (h : ∀ p, ConformalAt f p)
    (hf : ContDiff ℝ 2 f) :
    Continuous (fun p => conformalFactorAt (h p)) := by
  apply continuous_conformalFactorAt_of_continuous_fderiv_polar_basis_zero h
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

/- This is the exact bundled consumer for a future supplied conformal chart: once its conformality
  and one continuous derivative direction are available, the explicit continuous model metric has
  the chart's pullback inner product.  The chart and its geometric identification remain inputs. -/
theorem conformalAt_continuousRiemannianMetric_inner_eq_fderiv_inner
    {f : ConformalCylinderModel → ℂ}
    (h : ∀ p, ConformalAt f p)
    (hcont : Continuous
      (fun p => (fderiv ℝ f p) (polarCoordinateOrthonormalBasis 0)))
    (p v w : ConformalCylinderModel) :
    (conformalContinuousRiemannianMetric
      (fun p => conformalFactorAt (h p))
      (fun p => conformalFactorAt_pos (h p))
      (continuous_conformalFactorAt_of_continuous_fderiv_polar_basis_zero h hcont)).inner p v w =
      ⟪(fderiv ℝ f p) v, (fderiv ℝ f p) w⟫_ℝ := by
  rw [conformalContinuousRiemannianMetric_inner_eq_conformalBilinForm]
  exact (conformalAt_fderiv_inner_eq_conformalBilinForm (h p) v w).symm

/- The inverse metric scaling needed when a covector is raised with the conformal form.  This is
an algebraic model theorem: the scalar `c` and the covector are supplied independently, so it does
not construct a geometric gradient or a Laplace--Beltrami operator. -/
def conformalMetricDual (c : ℝ) (ξ : ConformalCylinderModel →L[ℝ] ℝ) :
    ConformalCylinderModel :=
  c⁻¹ • (InnerProductSpace.toDual ℝ ConformalCylinderModel).symm ξ

theorem conformalBilinForm_conformalMetricDual_apply
    {c : ℝ} (hc : 0 < c) (ξ : ConformalCylinderModel →L[ℝ] ℝ)
    (v : ConformalCylinderModel) :
    conformalBilinForm c (conformalMetricDual c ξ) v = ξ v := by
  rw [conformalBilinForm_apply, conformalMetricDual, real_inner_smul_left,
    InnerProductSpace.toDual_symm_apply]
  field_simp

theorem conformalMetricDual_unique
    {c : ℝ} (hc : 0 < c) (ξ : ConformalCylinderModel →L[ℝ] ℝ)
    {v : ConformalCylinderModel}
    (hv : ∀ w, conformalBilinForm c v w = ξ w) :
    v = conformalMetricDual c ξ := by
  apply ext_inner_right ℝ
  intro w
  have hEq : c * ⟪v, w⟫_ℝ = c * ⟪conformalMetricDual c ξ, w⟫_ℝ := by
    calc
      c * ⟪v, w⟫_ℝ = conformalBilinForm c v w :=
        (conformalBilinForm_apply c v w).symm
      _ = ξ w := hv w
      _ = conformalBilinForm c (conformalMetricDual c ξ) w :=
        (conformalBilinForm_conformalMetricDual_apply hc ξ w).symm
      _ = c * ⟪conformalMetricDual c ξ, w⟫_ℝ :=
        conformalBilinForm_apply c (conformalMetricDual c ξ) w
  exact mul_left_cancel₀ (ne_of_gt hc) hEq

/- The metric dual has the inverse conformal length scaling.  This is the norm-level consumer
   needed before a genuine chart gradient can be compared with a flat coordinate gradient; the
   covector and the positive scale are still supplied on the explicit model carrier. -/
theorem norm_conformalMetricDual
    {c : ℝ} (hc : 0 < c) (ξ : ConformalCylinderModel →L[ℝ] ℝ) :
    ‖conformalMetricDual c ξ‖ = c⁻¹ * ‖ξ‖ := by
  rw [conformalMetricDual, norm_smul]
  simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hc]
  rw [(InnerProductSpace.toDual ℝ ConformalCylinderModel).symm.norm_map]

/- Squaring the preceding identity and multiplying by the conformal scale gives the exact
   inverse-weight energy factor.  It is still a finite-dimensional algebraic statement, not an
   intrinsic Sobolev or Laplace--Beltrami theorem. -/
theorem conformalMetricDual_energy_scaling
    {c : ℝ} (hc : 0 < c) (ξ : ConformalCylinderModel →L[ℝ] ℝ) :
    c * ‖conformalMetricDual c ξ‖ ^ 2 = c⁻¹ * ‖ξ‖ ^ 2 := by
  rw [norm_conformalMetricDual hc ξ]
  field_simp

/- Applying the energy identity to an actual scalar differential is the first function-level
   consumer of the model dual.  It still uses only a supplied finite-dimensional derivative and
   does not identify this representative with a geometric gradient on a surface. -/
theorem conformalMetricDual_fderiv_energy_scaling
    {c : ℝ} (hc : 0 < c) {u : ConformalCylinderModel → ℝ}
    (p : ConformalCylinderModel) :
    c * ‖conformalMetricDual c (fderiv ℝ u p)‖ ^ 2 = c⁻¹ * ‖fderiv ℝ u p‖ ^ 2 :=
  conformalMetricDual_energy_scaling hc (fderiv ℝ u p)

/- In the named flat pole model, the inverse conformal energy factor is exactly `exp (-2t)`.
   This is the explicit weighted-to-flat formula, still before any geometric-end identification. -/
theorem modelConformalMetricDual_fderiv_energy_scaling
    {u : ConformalCylinderModel → ℝ} (p : ConformalCylinderModel) :
    modelConformalCoordinateFactor (WithLp.ofLp p) *
        ‖conformalMetricDual (modelConformalCoordinateFactor (WithLp.ofLp p))
          (fderiv ℝ u p)‖ ^ 2 =
      Real.exp (-2 * (WithLp.ofLp p).1) * ‖fderiv ℝ u p‖ ^ 2 := by
  rw [conformalMetricDual_fderiv_energy_scaling
    (modelConformalCoordinateFactor_pos (WithLp.ofLp p)) p]
  simp [modelConformalCoordinateFactor, ← Real.exp_neg]

/- The named flat pole-coordinate model has exactly the expected `exp (2t)` square-root
  determinant in the named Cartesian orthonormal basis. -/
theorem sqrt_det_toMatrix_modelConformalBilinForm
    (p : ConformalCylinderModel) :
    Real.sqrt ((LinearMap.BilinForm.toMatrix polarCoordinateOrthonormalBasis.toBasis
      (conformalBilinForm
        (modelConformalCoordinateFactor (WithLp.ofLp p)))).det) =
      modelConformalCoordinateFactor (WithLp.ofLp p) := by
  have h := sqrt_det_toMatrix_conformalBilinForm
    (lambda := fun x : ConformalCylinderModel ↦
      modelConformalCoordinateFactor (WithLp.ofLp x))
    (hlambda := fun x ↦ modelConformalCoordinateFactor_pos (WithLp.ofLp x))
    (hcont := continuous_modelConformalCoordinateFactor.comp
      (WithLp.prod_continuous_ofLp 2 ℝ ℝ)) p polarCoordinateOrthonormalBasis.toBasis
  rw [euclideanCylinderBilinForm_toMatrix_det, Real.sqrt_one, mul_one] at h
  exact h

/-- A nonnegative conformal scale of the Euclidean cylinder form has square-root determinant equal
to that scale.  This consumes the model determinant calculation and remains a coordinate theorem;
it does not infer a conformal chart or an induced area measure. -/
theorem sqrt_det_toMatrix_smul_euclideanCylinderBilinForm_fin_two_of_nonneg
    {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt ((LinearMap.BilinForm.toMatrix polarCoordinateOrthonormalBasis.toBasis
      (c • euclideanCylinderBilinForm)).det) = c := by
  rw [sqrt_det_toMatrix_smul_bilinForm_fin_two_of_nonneg hc
    euclideanCylinderBilinForm polarCoordinateOrthonormalBasis.toBasis,
    euclideanCylinderBilinForm_toMatrix_det, Real.sqrt_one, mul_one]

end SteklovLean.HuberOssermanConformal

section AxiomCheck

/-- info: 'SteklovLean.HuberOssermanConformal.conformalContinuousRiemannianMetric' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalContinuousRiemannianMetric

/-- info: 'SteklovLean.HuberOssermanConformal.euclideanCylinderBilinForm' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.euclideanCylinderBilinForm

/-- info: 'SteklovLean.HuberOssermanConformal.euclideanCylinderBilinForm_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.euclideanCylinderBilinForm_apply

/-- info: 'SteklovLean.HuberOssermanConformal.euclideanCylinderBilinForm_toMatrix_det' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.euclideanCylinderBilinForm_toMatrix_det

/-- info: 'SteklovLean.HuberOssermanConformal.conformalContinuousRiemannianMetric_inner_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalContinuousRiemannianMetric_inner_apply

/-- info: 'SteklovLean.HuberOssermanConformal.conformalBilinForm' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalBilinForm

/-- info: 'SteklovLean.HuberOssermanConformal.conformalBilinForm_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalBilinForm_apply

/-- info: 'SteklovLean.HuberOssermanConformal.conformalContinuousRiemannianMetric_inner_eq_conformalBilinForm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalContinuousRiemannianMetric_inner_eq_conformalBilinForm

/-- info: 'SteklovLean.HuberOssermanConformal.sqrt_det_toMatrix_conformalBilinForm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.sqrt_det_toMatrix_conformalBilinForm

/-- info: 'SteklovLean.HuberOssermanConformal.conformalAt_fderiv_inner_eq_conformalBilinForm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalAt_fderiv_inner_eq_conformalBilinForm

/-- info: 'SteklovLean.HuberOssermanConformal.conformalAt_cylinderPoleCoordUncurried_model'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalAt_cylinderPoleCoordUncurried_model

/-- info: 'SteklovLean.HuberOssermanConformal.conformalFactorAt_cylinderPoleCoordUncurried_model'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalFactorAt_cylinderPoleCoordUncurried_model

/-- info: 'SteklovLean.HuberOssermanConformal.cylinderPoleCoordUncurried_model_normDet_eq_exp_two'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.cylinderPoleCoordUncurried_model_normDet_eq_exp_two

/-- info: 'SteklovLean.HuberOssermanConformal.conformalAt_fderiv_normDet_eq_conformalFactor'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalAt_fderiv_normDet_eq_conformalFactor

/-- info: 'SteklovLean.HuberOssermanConformal.conformalAt_fderiv_normDet_eq_conformalFactor_complex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalAt_fderiv_normDet_eq_conformalFactor_complex

/-- info: 'SteklovLean.HuberOssermanConformal.conformalFactorAt_reciprocal_eq_inv_norm_four'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalFactorAt_reciprocal_eq_inv_norm_four

/-- info: 'SteklovLean.HuberOssermanConformal.conformalFactorAt_reciprocal_mul_sq_norm_cylinderPunctureCoord'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalFactorAt_reciprocal_mul_sq_norm_cylinderPunctureCoord

/-- info: 'SteklovLean.HuberOssermanConformal.conformalFactorAt_reciprocal_mul_sq_norm_cylinderPunctureCoordCircle'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalFactorAt_reciprocal_mul_sq_norm_cylinderPunctureCoordCircle

/-- info: 'SteklovLean.HuberOssermanConformal.modelConformalCoordinateFactorCircle_eq_norm_sq_cylinderPoleCoordCircle'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.modelConformalCoordinateFactorCircle_eq_norm_sq_cylinderPoleCoordCircle

/-- info: 'SteklovLean.HuberOssermanConformal.map_withDensity_conformalFactor_fderiv_eq_volume_restrict_complex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.map_withDensity_conformalFactor_fderiv_eq_volume_restrict_complex

/-- info: 'SteklovLean.HuberOssermanConformal.map_restrict_withDensity_conformalFactor_fderiv_eq_volume_restrict_complex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.map_restrict_withDensity_conformalFactor_fderiv_eq_volume_restrict_complex

/-- info: 'SteklovLean.HuberOssermanConformal.map_reciprocal_restrict_withDensity_conformalFactor_eq_volume_restrict_poleExteriorTail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.map_reciprocal_restrict_withDensity_conformalFactor_eq_volume_restrict_poleExteriorTail

/-- info: 'SteklovLean.HuberOssermanConformal.lintegral_poleExteriorTail_eq_lintegral_puncturedDiskTail_conformalFactor_mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.lintegral_poleExteriorTail_eq_lintegral_puncturedDiskTail_conformalFactor_mul

/-- info: 'SteklovLean.HuberOssermanConformal.lintegral_image_eq_lintegral_restrict_conformalFactor_mul_complex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.lintegral_image_eq_lintegral_restrict_conformalFactor_mul_complex

/-- info: 'SteklovLean.HuberOssermanConformal.map_withDensity_normDet_fderiv_eq_volume_restrict'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.map_withDensity_normDet_fderiv_eq_volume_restrict

/-- info: 'SteklovLean.HuberOssermanConformal.lintegral_image_eq_lintegral_conformalFactor_mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.lintegral_image_eq_lintegral_conformalFactor_mul

/-- info: 'SteklovLean.HuberOssermanConformal.conformalFactorAt_eq_norm_sq_fderiv_polar_basis_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalFactorAt_eq_norm_sq_fderiv_polar_basis_zero

/-- info: 'SteklovLean.HuberOssermanConformal.continuous_conformalFactorAt_of_contDiff_two'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.continuous_conformalFactorAt_of_contDiff_two

/-- info: 'SteklovLean.HuberOssermanConformal.continuous_conformalFactorAt_of_continuous_fderiv_polar_basis_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.continuous_conformalFactorAt_of_continuous_fderiv_polar_basis_zero

/-- info: 'SteklovLean.HuberOssermanConformal.conformalAt_continuousRiemannianMetric_inner_eq_fderiv_inner'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalAt_continuousRiemannianMetric_inner_eq_fderiv_inner

/-- info: 'SteklovLean.HuberOssermanConformal.conformalMetricDual' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalMetricDual

/-- info: 'SteklovLean.HuberOssermanConformal.conformalBilinForm_conformalMetricDual_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalBilinForm_conformalMetricDual_apply

/-- info: 'SteklovLean.HuberOssermanConformal.conformalMetricDual_unique' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalMetricDual_unique

/-- info: 'SteklovLean.HuberOssermanConformal.norm_conformalMetricDual' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.norm_conformalMetricDual

/-- info: 'SteklovLean.HuberOssermanConformal.conformalMetricDual_energy_scaling'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalMetricDual_energy_scaling

/-- info: 'SteklovLean.HuberOssermanConformal.conformalMetricDual_fderiv_energy_scaling'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalMetricDual_fderiv_energy_scaling

/-- info: 'SteklovLean.HuberOssermanConformal.modelConformalMetricDual_fderiv_energy_scaling'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.modelConformalMetricDual_fderiv_energy_scaling

/-- info: 'SteklovLean.HuberOssermanConformal.sqrt_det_toMatrix_modelConformalBilinForm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.sqrt_det_toMatrix_modelConformalBilinForm

/-- info: 'SteklovLean.HuberOssermanConformal.cylinderPoleCoordUncurried_pullback_modelConformalMetric'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.cylinderPoleCoordUncurried_pullback_modelConformalMetric

/-- info: 'SteklovLean.HuberOssermanConformal.det_toMatrix_smul_bilinForm_fin_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.det_toMatrix_smul_bilinForm_fin_two

/-- info: 'SteklovLean.HuberOssermanConformal.sqrt_det_toMatrix_smul_bilinForm_fin_two_of_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.sqrt_det_toMatrix_smul_bilinForm_fin_two_of_nonneg

/-- info: 'SteklovLean.HuberOssermanConformal.sqrt_det_toMatrix_smul_euclideanCylinderBilinForm_fin_two_of_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.sqrt_det_toMatrix_smul_euclideanCylinderBilinForm_fin_two_of_nonneg

/-- info: 'SteklovLean.HuberOssermanConformal.modelConformalCoordinateFactorCircle_eq_norm_sq_poleExteriorTailHomeomorph_of_topologicalAnnularChart'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.modelConformalCoordinateFactorCircle_eq_norm_sq_poleExteriorTailHomeomorph_of_topologicalAnnularChart

end AxiomCheck
