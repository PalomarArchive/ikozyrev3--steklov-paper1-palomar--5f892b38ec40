module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndCoordinateGradientNorm
public import SteklovLean.RegularEndGraphMetric

@[expose] public section

/-!
# Intrinsic coordinate-Hessian norms on the literal regular graph cylinder

For the explicit Euclidean graph, this file constructs a continuous orthonormal tangent frame by
Gram--Schmidt from the two Cartesian graph directions.  In that frame the Hessian of the `i`-th
ambient coordinate is the scalar form `<e_i,n> II`.  Its four-coefficient Hilbert--Schmidt norm
is therefore an actual norm for the graph pullback metric, rather than a norm in the arbitrary
parameter-space metric.

The source hypothesis is the differentiated regular-end residual estimate
`|D² R_f(X)(v,w)| ≤ A |v| |w| / |X|⁴`.  The already proved differentiation of the logarithmic and
dipole leading terms gives the explicit constant
`2 (A + 3 |a| + 14 |C|)` and the cylinder rate `exp (-2t)`.  No final Hessian bound is assumed.

This is still the literal graph model.  It is not identified here with an abstract `C2Immersion`,
the intrinsic paper end, or `Paper1AnalyticInput.xco`.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace SteklovLean.RegularEndCoordinateHessianNorm

open HuberOssermanGraphCarrier
open RegularEndGraph
open RegularEndCoordinateGrowth
open RegularEndCoordinateGradientNorm

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

/-- First Cartesian tangent vector of the explicit graph differential. -/
def graphFirstTangent (f' : GraphBase →L[ℝ] ℝ) : GraphAmbient :=
  graphDifferential f' (polarCoordinateOrthonormalBasis 0)

theorem graphFirstTangent_ne_zero (f' : GraphBase →L[ℝ] ℝ) :
    graphFirstTangent f' ≠ 0 := by
  intro h
  have hbase := graphBaseProjection_graphDifferential f'
    (polarCoordinateOrthonormalBasis 0)
  rw [← graphFirstTangent, h] at hbase
  have hzero : graphBaseProjection 0 = (0 : GraphBase) := by
    change graphBaseProjectionCLM 0 = 0
    exact map_zero graphBaseProjectionCLM
  rw [hzero] at hbase
  have hbzero : polarCoordinateOrthonormalBasis 0 = 0 := hbase.symm
  have hnorm := polarCoordinateOrthonormalBasis.norm_eq_one 0
  rw [hbzero, norm_zero] at hnorm
  norm_num at hnorm

/-- Unit first tangent vector. -/
def graphFirstUnit (f' : GraphBase →L[ℝ] ℝ) : GraphAmbient :=
  ‖graphFirstTangent f'‖⁻¹ • graphFirstTangent f'

@[simp] theorem norm_graphFirstUnit (f' : GraphBase →L[ℝ] ℝ) :
    ‖graphFirstUnit f'‖ = 1 := by
  rw [graphFirstUnit, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (graphFirstTangent_ne_zero f'))

/-- The second Cartesian tangent with its component along the first unit tangent removed. -/
def graphSecondRaw (f' : GraphBase →L[ℝ] ℝ) : GraphAmbient :=
  graphDifferential f' (polarCoordinateOrthonormalBasis 1) -
    (inner ℝ (graphFirstUnit f')
      (graphDifferential f' (polarCoordinateOrthonormalBasis 1)) : ℝ) • graphFirstUnit f'

theorem graphSecondRaw_ne_zero (f' : GraphBase →L[ℝ] ℝ) :
    graphSecondRaw f' ≠ 0 := by
  intro hzero
  let c : ℝ := inner ℝ (graphFirstUnit f')
    (graphDifferential f' (polarCoordinateOrthonormalBasis 1))
  have heq : graphDifferential f' (polarCoordinateOrthonormalBasis 1) =
      c • graphFirstUnit f' := by
    change graphDifferential f' (polarCoordinateOrthonormalBasis 1) -
      c • graphFirstUnit f' = 0 at hzero
    exact sub_eq_zero.mp hzero
  have hbase := congrArg graphBaseProjection heq
  have hfirst : graphBaseProjection (graphFirstUnit f') =
      ‖graphFirstTangent f'‖⁻¹ • polarCoordinateOrthonormalBasis 0 := by
    rw [graphFirstUnit, ← graphBaseProjectionCLM_apply, map_smul,
      graphBaseProjectionCLM_apply, graphFirstTangent,
      graphBaseProjection_graphDifferential]
  rw [graphBaseProjection_graphDifferential] at hbase
  change polarCoordinateOrthonormalBasis 1 = graphBaseProjectionCLM
    (c • graphFirstUnit f') at hbase
  rw [map_smul, graphBaseProjectionCLM_apply, hfirst] at hbase
  have hinner := congrArg (fun v : GraphBase ↦
      (inner ℝ (polarCoordinateOrthonormalBasis 1) v : ℝ)) hbase
  rw [real_inner_smul_right, real_inner_smul_right,
    polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_zero
      (by decide : (1 : Fin 2) ≠ 0)] at hinner
  norm_num at hinner

/-- Unit second tangent vector produced by Gram--Schmidt. -/
def graphSecondUnit (f' : GraphBase →L[ℝ] ℝ) : GraphAmbient :=
  ‖graphSecondRaw f'‖⁻¹ • graphSecondRaw f'

@[simp] theorem norm_graphSecondUnit (f' : GraphBase →L[ℝ] ℝ) :
    ‖graphSecondUnit f'‖ = 1 := by
  rw [graphSecondUnit, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (graphSecondRaw_ne_zero f'))

theorem inner_graphFirstUnit_graphSecondRaw (f' : GraphBase →L[ℝ] ℝ) :
    (inner ℝ (graphFirstUnit f') (graphSecondRaw f') : ℝ) = 0 := by
  rw [graphSecondRaw, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_graphFirstUnit]
  ring

@[simp] theorem inner_graphFirstUnit_graphSecondUnit (f' : GraphBase →L[ℝ] ℝ) :
    (inner ℝ (graphFirstUnit f') (graphSecondUnit f') : ℝ) = 0 := by
  rw [graphSecondUnit, real_inner_smul_right,
    inner_graphFirstUnit_graphSecondRaw]
  ring

/-- The actual parameter-space frame whose graph differentials are the two ambient unit tangent
vectors. -/
def graphIntrinsicFrame (f' : GraphBase →L[ℝ] ℝ) : Fin 2 → GraphBase
  | 0 => graphBaseProjection (graphFirstUnit f')
  | 1 => graphBaseProjection (graphSecondUnit f')

theorem ambient_graphIntrinsicFrame_zero (f' : GraphBase →L[ℝ] ℝ) :
    graphDifferential f' (graphIntrinsicFrame f' 0) = graphFirstUnit f' := by
  rw [graphIntrinsicFrame]
  have hmem : graphFirstUnit f' ∈ (graphDifferential f').range := by
    refine ⟨‖graphFirstTangent f'‖⁻¹ • polarCoordinateOrthonormalBasis 0, ?_⟩
    simp [graphFirstUnit, graphFirstTangent]
  obtain ⟨v, hv⟩ := hmem
  change graphDifferential f' v = graphFirstUnit f' at hv
  calc
    graphDifferential f' (graphBaseProjection (graphFirstUnit f')) =
        graphDifferential f' (graphBaseProjection (graphDifferential f' v)) := by rw [hv]
    _ = graphDifferential f' v := by rw [graphBaseProjection_graphDifferential]
    _ = graphFirstUnit f' := hv

theorem ambient_graphIntrinsicFrame_one (f' : GraphBase →L[ℝ] ℝ) :
    graphDifferential f' (graphIntrinsicFrame f' 1) = graphSecondUnit f' := by
  rw [graphIntrinsicFrame]
  have hmem : graphSecondUnit f' ∈ (graphDifferential f').range := by
    rw [graphSecondUnit, graphSecondRaw]
    apply Submodule.smul_mem
    apply Submodule.sub_mem
    · exact LinearMap.mem_range_self (graphDifferential f').toLinearMap _
    · apply Submodule.smul_mem
      refine ⟨‖graphFirstTangent f'‖⁻¹ • polarCoordinateOrthonormalBasis 0, ?_⟩
      simp [graphFirstUnit, graphFirstTangent]
  obtain ⟨v, hv⟩ := hmem
  change graphDifferential f' v = graphSecondUnit f' at hv
  calc
    graphDifferential f' (graphBaseProjection (graphSecondUnit f')) =
        graphDifferential f' (graphBaseProjection (graphDifferential f' v)) := by rw [hv]
    _ = graphDifferential f' v := by rw [graphBaseProjection_graphDifferential]
    _ = graphSecondUnit f' := hv

/-- The Gram--Schmidt frame is orthonormal for the actual graph pullback metric. -/
theorem graphPullbackMetric_graphIntrinsicFrame
    (f' : GraphBase →L[ℝ] ℝ) (j k : Fin 2) :
    graphPullbackMetric f' (graphIntrinsicFrame f' j) (graphIntrinsicFrame f' k) =
      if j = k then 1 else 0 := by
  by_cases hj : j = 0
  · subst j
    by_cases hk : k = 0
    · subst k
      rw [graphPullbackMetric, ambient_graphIntrinsicFrame_zero,
        real_inner_self_eq_norm_sq, norm_graphFirstUnit]
      simp
    · have hk1 := Fin.eq_one_of_ne_zero k hk
      subst k
      rw [graphPullbackMetric, ambient_graphIntrinsicFrame_zero,
        ambient_graphIntrinsicFrame_one, inner_graphFirstUnit_graphSecondUnit]
      simp
  · have hj1 := Fin.eq_one_of_ne_zero j hj
    subst j
    by_cases hk : k = 0
    · subst k
      rw [graphPullbackMetric, ambient_graphIntrinsicFrame_one,
        ambient_graphIntrinsicFrame_zero, real_inner_comm,
        inner_graphFirstUnit_graphSecondUnit]
      simp
    · have hk1 := Fin.eq_one_of_ne_zero k hk
      subst k
      rw [graphPullbackMetric, ambient_graphIntrinsicFrame_one,
        real_inner_self_eq_norm_sq, norm_graphSecondUnit]
      simp

/-- Euclidean norms of the induced-orthonormal parameter vectors are at most one. -/
theorem norm_graphIntrinsicFrame_le_one (f' : GraphBase →L[ℝ] ℝ) (j : Fin 2) :
    ‖graphIntrinsicFrame f' j‖ ≤ 1 := by
  have h := norm_graphBaseProjection_le
    (if j = 0 then graphFirstUnit f' else graphSecondUnit f')
  fin_cases j
  · simpa [graphIntrinsicFrame, norm_graphFirstUnit] using h
  · simpa [graphIntrinsicFrame, norm_graphSecondUnit] using h

/-- The graph-coordinate Hessian coefficient in the actual induced orthonormal frame. -/
def graphCoordinateHessianCoefficient (i : Fin 3) (f : GraphBase → ℝ) (x : GraphBase)
    (hf : ContDiffAt ℝ 2 f x) (j k : Fin 2) : ℝ :=
  (inner ℝ (graphAmbientStandardVector i) (graphUnitNormal (fderiv ℝ f x)) : ℝ) *
    graphParametricSecondFundamentalForm f x hf
      ![graphIntrinsicFrame (fderiv ℝ f x) j, graphIntrinsicFrame (fderiv ℝ f x) k]

/-- Actual Hilbert--Schmidt norm of the coordinate Hessian in the induced graph metric. -/
def graphCoordinateHessianNorm (i : Fin 3) (f : GraphBase → ℝ) (x : GraphBase)
    (hf : ContDiffAt ℝ 2 f x) : ℝ :=
  Real.sqrt (∑ j : Fin 2, ∑ k : Fin 2,
    graphCoordinateHessianCoefficient i f x hf j k ^ 2)

/-- The actual coordinate-Hessian norm field on the same positive exterior cylinder as the value
and gradient fields. -/
def exteriorCoordinateHessianNorm {R : ℝ} (hR : 0 < R)
    (f : GraphBase → ℝ) (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    positiveExteriorCylinderDomain R → ℂ :=
  fun p ↦ (graphCoordinateHessianNorm i f
    (exteriorBaseCylinderMap hR p.1 : GraphBase) hf.contDiffAt : ℝ)

/-! ## Continuity of the intrinsic frame and Hessian norm -/

theorem continuous_graphFirstTangent :
    Continuous (fun f' : GraphBase →L[ℝ] ℝ ↦ graphFirstTangent f') := by
  exact (continuous_graphDifferential_of_continuous continuous_id).clm_apply continuous_const

theorem continuous_graphFirstUnit :
    Continuous (fun f' : GraphBase →L[ℝ] ℝ ↦ graphFirstUnit f') := by
  have ht := continuous_graphFirstTangent
  have hinv : Continuous (fun f' : GraphBase →L[ℝ] ℝ ↦ ‖graphFirstTangent f'‖⁻¹) :=
    (continuous_norm.comp ht).inv₀ fun f' ↦
      norm_ne_zero_iff.mpr (graphFirstTangent_ne_zero f')
  exact hinv.smul ht

theorem continuous_graphSecondRaw :
    Continuous (fun f' : GraphBase →L[ℝ] ℝ ↦ graphSecondRaw f') := by
  have hdiff := continuous_graphDifferential_of_continuous
    (continuous_id : Continuous fun f' : GraphBase →L[ℝ] ℝ ↦ f')
  have hd1 := hdiff.clm_apply
    (continuous_const : Continuous fun _ : GraphBase →L[ℝ] ℝ ↦
      polarCoordinateOrthonormalBasis 1)
  have hu := continuous_graphFirstUnit
  have hc : Continuous (fun f' : GraphBase →L[ℝ] ℝ ↦
      (inner ℝ (graphFirstUnit f')
        (graphDifferential f' (polarCoordinateOrthonormalBasis 1)) : ℝ)) :=
    hu.inner hd1
  exact hd1.sub (hc.smul hu)

theorem continuous_graphSecondUnit :
    Continuous (fun f' : GraphBase →L[ℝ] ℝ ↦ graphSecondUnit f') := by
  have ht := continuous_graphSecondRaw
  have hinv : Continuous (fun f' : GraphBase →L[ℝ] ℝ ↦ ‖graphSecondRaw f'‖⁻¹) :=
    (continuous_norm.comp ht).inv₀ fun f' ↦
      norm_ne_zero_iff.mpr (graphSecondRaw_ne_zero f')
  exact hinv.smul ht

theorem continuous_graphIntrinsicFrame (j : Fin 2) :
    Continuous (fun f' : GraphBase →L[ℝ] ℝ ↦ graphIntrinsicFrame f' j) := by
  by_cases hj : j = 0
  · subst j
    exact graphBaseProjectionCLM.continuous.comp continuous_graphFirstUnit
  · have hj1 := Fin.eq_one_of_ne_zero j hj
    subst j
    exact graphBaseProjectionCLM.continuous.comp continuous_graphSecondUnit

/-- Continuity of a varying actual second derivative evaluated on two varying directions. -/
theorem continuous_iteratedFDeriv_two_apply
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 2 f)
    {v w : GraphBase → GraphBase} (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x ↦ iteratedFDeriv ℝ 2 f x ![v x, w x]) := by
  have hsecond : Continuous (fun x ↦ iteratedFDeriv ℝ 2 f x) :=
    hf.continuous_iteratedFDeriv'
  let curry₂ := continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin 2 ↦ GraphBase) ℝ
  have hfirst : Continuous (fun x ↦ curry₂ (iteratedFDeriv ℝ 2 f x)) :=
    curry₂.continuous.comp hsecond
  have hone : Continuous (fun x ↦
      (curry₂ (iteratedFDeriv ℝ 2 f x)) (v x)) := hfirst.clm_apply hv
  let curry₁ := continuousMultilinearCurryFin1 ℝ GraphBase ℝ
  have hlinear : Continuous (fun x ↦ curry₁
      ((curry₂ (iteratedFDeriv ℝ 2 f x)) (v x))) :=
    curry₁.continuous.comp hone
  have hfinal := hlinear.clm_apply hw
  simpa [curry₁, curry₂, continuousMultilinearCurryLeftEquiv_apply,
    continuousMultilinearCurryFin1_apply] using hfinal

theorem continuous_graphCoordinateHessianCoefficient
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) (j k : Fin 2) :
    Continuous (fun x ↦ graphCoordinateHessianCoefficient i f x hf.contDiffAt j k) := by
  have hderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hn : Continuous (fun x ↦ graphUnitNormal (fderiv ℝ f x)) :=
    continuous_graphUnitNormal.comp hderiv
  have hcoord : Continuous (fun x ↦
      (inner ℝ (graphAmbientStandardVector i) (graphUnitNormal (fderiv ℝ f x)) : ℝ)) :=
    continuous_const.inner hn
  have hv : Continuous (fun x ↦ graphIntrinsicFrame (fderiv ℝ f x) j) :=
    (continuous_graphIntrinsicFrame j).comp hderiv
  have hw : Continuous (fun x ↦ graphIntrinsicFrame (fderiv ℝ f x) k) :=
    (continuous_graphIntrinsicFrame k).comp hderiv
  have hsecond := continuous_iteratedFDeriv_two_apply hf hv hw
  have hcandidate : Continuous (fun x ↦ graphNormalCandidate (fderiv ℝ f x)) :=
    continuous_graphNormalCandidate.comp hderiv
  have hinv : Continuous (fun x ↦ ‖graphNormalCandidate (fderiv ℝ f x)‖⁻¹) :=
    (continuous_norm.comp hcandidate).inv₀ fun x ↦
      ne_of_gt (norm_pos_graphNormalCandidate (fderiv ℝ f x))
  have hII : Continuous (fun x ↦ graphParametricSecondFundamentalForm f x hf.contDiffAt
      ![graphIntrinsicFrame (fderiv ℝ f x) j,
        graphIntrinsicFrame (fderiv ℝ f x) k]) := by
    refine (hinv.mul hsecond).congr ?_
    intro x
    simp only [Pi.mul_apply]
    rw [graphParametricSecondFundamentalForm_apply,
      inner_graphUnitNormal_iteratedFDeriv_two_graphMap hf.contDiffAt]
  exact hcoord.mul hII

theorem continuous_graphCoordinateHessianNorm
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    Continuous (fun x ↦ graphCoordinateHessianNorm i f x hf.contDiffAt) := by
  have h00 := (continuous_graphCoordinateHessianCoefficient hf i 0 0).pow 2
  have h01 := (continuous_graphCoordinateHessianCoefficient hf i 0 1).pow 2
  have h10 := (continuous_graphCoordinateHessianCoefficient hf i 1 0).pow 2
  have h11 := (continuous_graphCoordinateHessianCoefficient hf i 1 1).pow 2
  unfold graphCoordinateHessianNorm
  simp only [Fin.sum_univ_two]
  exact Real.continuous_sqrt.comp ((h00.add h01).add (h10.add h11))

theorem continuous_exteriorCoordinateHessianNorm {R : ℝ} (hR : 0 < R)
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    Continuous (exteriorCoordinateHessianNorm hR f hf i) := by
  have hval : Continuous (fun x : exteriorBase R ↦ (x : GraphBase)) :=
    continuous_subtype_val
  have hbase : Continuous (fun p : positiveExteriorCylinderDomain R ↦
      (exteriorBaseCylinderMap hR p.1 : GraphBase)) :=
    hval.comp ((continuous_exteriorBaseCylinderMap hR).comp continuous_subtype_val)
  exact Complex.continuous_ofReal.comp
    ((continuous_graphCoordinateHessianNorm hf i).comp hbase)

/-! ## The differentiated regular-end bound -/

/-- Absolute coordinate of a unit normal against a standard ambient vector is at most one. -/
theorem abs_inner_graphAmbientStandardVector_graphUnitNormal_le_one
    (i : Fin 3) (f' : GraphBase →L[ℝ] ℝ) :
    |(inner ℝ (graphAmbientStandardVector i) (graphUnitNormal f') : ℝ)| ≤ 1 := by
  calc
    |(inner ℝ (graphAmbientStandardVector i) (graphUnitNormal f') : ℝ)| ≤
        ‖graphAmbientStandardVector i‖ * ‖graphUnitNormal f'‖ :=
      abs_real_inner_le_norm _ _
    _ = 1 := by rw [norm_graphAmbientStandardVector, norm_graphUnitNormal, one_mul]

/-- One exact induced-frame coordinate-Hessian coefficient has the inverse-square bound furnished
by the differentiated regular-end expansion. -/
theorem abs_graphCoordinateHessianCoefficient_le_inverse_square
    {f : GraphBase → ℝ} {a b A : ℝ} {C : ℝ × ℝ} {x : GraphBase}
    (hr : 1 ≤ ‖x‖) (hA : 0 ≤ A) (hf : ContDiffAt ℝ 2 f x)
    (hresidual : ∀ m : Fin 2 → GraphBase,
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) x m| ≤
        A * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 4)
    (i : Fin 3) (j k : Fin 2) :
    |graphCoordinateHessianCoefficient i f x hf j k| ≤
      (A + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / ‖x‖ ^ 2 := by
  let K := (A + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / ‖x‖ ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let m : Fin 2 → GraphBase :=
    ![graphIntrinsicFrame (fderiv ℝ f x) j, graphIntrinsicFrame (fderiv ℝ f x) k]
  have hII : |graphParametricSecondFundamentalForm f x hf m| ≤
      K * ‖m 0‖ * ‖m 1‖ := by
    rw [graphParametricSecondFundamentalForm_apply]
    exact abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le_inverse_square_of_cartesianRegularResidual_hessian_bound
      hr hA hf hresidual m
  have hm0 : ‖m 0‖ ≤ 1 := norm_graphIntrinsicFrame_le_one _ j
  have hm1 : ‖m 1‖ ≤ 1 := norm_graphIntrinsicFrame_le_one _ k
  have hIIone : |graphParametricSecondFundamentalForm f x hf m| ≤ K := by
    calc
      |graphParametricSecondFundamentalForm f x hf m| ≤ K * ‖m 0‖ * ‖m 1‖ := hII
      _ ≤ K * 1 * 1 := by gcongr
      _ = K := by ring
  rw [graphCoordinateHessianCoefficient, abs_mul]
  calc
    |(inner ℝ (graphAmbientStandardVector i) (graphUnitNormal (fderiv ℝ f x)) : ℝ)| *
        |graphParametricSecondFundamentalForm f x hf m| ≤ 1 * K := by
      exact mul_le_mul
        (abs_inner_graphAmbientStandardVector_graphUnitNormal_le_one i _)
        hIIone (abs_nonneg _) zero_le_one
    _ = K := one_mul K

/-- The actual graph-metric Hilbert--Schmidt norm has the explicit inverse-square bound.  The
factor two is `sqrt(4)` for the four coefficients in the induced orthonormal two-frame. -/
theorem graphCoordinateHessianNorm_le_inverse_square
    {f : GraphBase → ℝ} {a b A : ℝ} {C : ℝ × ℝ} {x : GraphBase}
    (hr : 1 ≤ ‖x‖) (hA : 0 ≤ A) (hf : ContDiffAt ℝ 2 f x)
    (hresidual : ∀ m : Fin 2 → GraphBase,
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) x m| ≤
        A * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 4)
    (i : Fin 3) :
    graphCoordinateHessianNorm i f x hf ≤
      2 * ((A + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / ‖x‖ ^ 2) := by
  let K := (A + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / ‖x‖ ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcoeff (j k : Fin 2) :
      graphCoordinateHessianCoefficient i f x hf j k ^ 2 ≤ K ^ 2 := by
    have h := abs_graphCoordinateHessianCoefficient_le_inverse_square
      hr hA hf hresidual i j k
    have habs : |graphCoordinateHessianCoefficient i f x hf j k| ≤ K := by
      simpa [K] using h
    exact (sq_le_sq).2 (by simpa [abs_of_nonneg hK] using habs)
  have hsum :
      ∑ j : Fin 2, ∑ k : Fin 2,
        graphCoordinateHessianCoefficient i f x hf j k ^ 2 ≤ 4 * K ^ 2 := by
    calc
      ∑ j : Fin 2, ∑ k : Fin 2,
          graphCoordinateHessianCoefficient i f x hf j k ^ 2 ≤
          ∑ _j : Fin 2, ∑ _k : Fin 2, K ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact Finset.sum_le_sum fun k _ ↦ hcoeff j k
      _ = 4 * K ^ 2 := by simp only [Fin.sum_univ_two]; ring
  have hsnonneg : 0 ≤ ∑ j : Fin 2, ∑ k : Fin 2,
      graphCoordinateHessianCoefficient i f x hf j k ^ 2 := by positivity
  unfold graphCoordinateHessianNorm
  nlinarith [Real.sq_sqrt hsnonneg, Real.sqrt_nonneg
    (∑ j : Fin 2, ∑ k : Fin 2,
      graphCoordinateHessianCoefficient i f x hf j k ^ 2)]

/-- Explicit nonnegative constant for the coordinate-Hessian decay slot. -/
def coordinateHessianDecayConstant (a A : ℝ) (C : ℝ × ℝ) : ℝ :=
  2 * (A + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖)

theorem coordinateHessianDecayConstant_nonneg {a A : ℝ} {C : ℝ × ℝ} (hA : 0 ≤ A) :
    0 ≤ coordinateHessianDecayConstant a A C := by
  unfold coordinateHessianDecayConstant
  positivity

/-- The source-shaped Cartesian residual-Hessian estimate gives the exact cylindrical
`C exp(-2t)` bound for the actual intrinsic coordinate-Hessian norm field. -/
theorem norm_exteriorCoordinateHessianNorm_le_exp_neg_two
    {R a b A : ℝ} {C : ℝ × ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 2 f)
    (hresidual : ∀ x : exteriorBase R, ∀ m : Fin 2 → GraphBase,
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) x.1 m| ≤
        A * ‖m 0‖ * ‖m 1‖ / ‖(x : GraphBase)‖ ^ 4)
    (i : Fin 3) (p : positiveExteriorCylinderDomain R) :
    ‖exteriorCoordinateHessianNorm hR f hf i p‖ ≤
      coordinateHessianDecayConstant a A C * Real.exp (-2 * (p.1.1 : ℝ)) := by
  let x : exteriorBase R := exteriorBaseCylinderMap hR p.1
  let t : ℝ := p.1.1
  have hxnorm : ‖(x : GraphBase)‖ = Real.exp t := by
    exact norm_exteriorBaseCylinderMap hR p.1
  have hr : 1 ≤ ‖(x : GraphBase)‖ := by
    rw [hxnorm]
    exact Real.one_le_exp (le_of_lt p.2)
  have hbound := graphCoordinateHessianNorm_le_inverse_square
    (x := (x : GraphBase)) hr hA hf.contDiffAt (hresidual x) i
  have hnonneg : 0 ≤ graphCoordinateHessianNorm i f (x : GraphBase) hf.contDiffAt := by
    unfold graphCoordinateHessianNorm
    exact Real.sqrt_nonneg _
  change ‖((graphCoordinateHessianNorm i f (x : GraphBase) hf.contDiffAt : ℝ) : ℂ)‖ ≤
    coordinateHessianDecayConstant a A C * Real.exp (-2 * t)
  rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
  calc
    graphCoordinateHessianNorm i f (x : GraphBase) hf.contDiffAt ≤
        2 * ((A + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) /
          ‖(x : GraphBase)‖ ^ 2) := hbound
    _ = coordinateHessianDecayConstant a A C * Real.exp (-2 * t) := by
      rw [hxnorm]
      unfold coordinateHessianDecayConstant
      rw [show -2 * t = -(t + t) by ring, Real.exp_neg, Real.exp_add]
      field_simp [Real.exp_ne_zero]

/-- Direct future `EndPointwiseBounds.hessian`-shaped endpoint on the typed positive graph tail. -/
theorem exteriorCoordinateHessianNorm_pointwiseBounds
    {R a b A : ℝ} {C : ℝ × ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 2 f)
    (hresidual : ∀ x : exteriorBase R, ∀ m : Fin 2 → GraphBase,
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) x.1 m| ≤
        A * ‖m 0‖ * ‖m 1‖ / ‖(x : GraphBase)‖ ^ 4)
    (i : Fin 3) :
    Continuous (exteriorCoordinateHessianNorm hR f hf i) ∧
      0 ≤ coordinateHessianDecayConstant a A C ∧
      ∀ p, ‖exteriorCoordinateHessianNorm hR f hf i p‖ ≤
        coordinateHessianDecayConstant a A C * Real.exp (-2 * (p.1.1 : ℝ)) :=
  ⟨continuous_exteriorCoordinateHessianNorm hR hf i,
    coordinateHessianDecayConstant_nonneg hA,
    norm_exteriorCoordinateHessianNorm_le_exp_neg_two hR hA hf hresidual i⟩

end SteklovLean.RegularEndCoordinateHessianNorm

section AxiomCheck

/-- info: 'SteklovLean.RegularEndCoordinateHessianNorm.graphPullbackMetric_graphIntrinsicFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateHessianNorm.graphPullbackMetric_graphIntrinsicFrame

/-- info: 'SteklovLean.RegularEndCoordinateHessianNorm.continuous_exteriorCoordinateHessianNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateHessianNorm.continuous_exteriorCoordinateHessianNorm

/-- info: 'SteklovLean.RegularEndCoordinateHessianNorm.graphCoordinateHessianNorm_le_inverse_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateHessianNorm.graphCoordinateHessianNorm_le_inverse_square

/-- info: 'SteklovLean.RegularEndCoordinateHessianNorm.norm_exteriorCoordinateHessianNorm_le_exp_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateHessianNorm.norm_exteriorCoordinateHessianNorm_le_exp_neg_two

/-- info: 'SteklovLean.RegularEndCoordinateHessianNorm.exteriorCoordinateHessianNorm_pointwiseBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateHessianNorm.exteriorCoordinateHessianNorm_pointwiseBounds

end AxiomCheck
