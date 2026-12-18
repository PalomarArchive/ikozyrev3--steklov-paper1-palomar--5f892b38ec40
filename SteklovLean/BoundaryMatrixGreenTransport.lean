module

public import SteklovLean.ConjugateMetricMatrix
public import SteklovLean.WholePlaneWeakW22LinearTransport
public import SteklovLean.AffineRestrictedIntegration

@[expose] public section

/-! # Green data under a positive triangular boundary coordinate change
This is the geometry-free content of the existing frozen-normalizer proof.
Only the constant matrix and positivity of its normal entry are required;
no manifold, immersion, or metric extension is an input. Both Green traces
and all ordered second derivatives are transported with the exact Haar and
boundary dilation factors.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Module Matrix MeasureTheory Function
open scoped ContDiff Topology BigOperators Matrix ENNReal
namespace SteklovLean.BoundaryMatrixGreenTransport
open AffineHaarWeakTransport HalfSpaceW22Extension HalfSpaceW22SeamClosure
open WholePlaneWeakW22LinearTransport
variable (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (h₀ : 0 < A₀ 0 0)

/-- The same triangular matrix used by the geometric frozen normalizer. -/
def boundaryNormalizerEquiv : CoordinatePlane ≃L[ℝ] CoordinatePlane :=
  (ConjugateMetricMatrix.boundaryNormalizerLinearEquiv A₀ h₀.ne').toContinuousLinearEquiv

@[simp] theorem boundaryNormalizerEquiv_apply_zero
    (x : CoordinatePlane) :
    boundaryNormalizerEquiv A₀ h₀ x 0 = x 0 := by
  exact ConjugateMetricMatrix.boundaryNormalizerLinearEquiv_apply_zero _
    (h₀).ne' x

/-- Hence the normalized coordinates preserve the closed upper half-plane
exactly, so zero-trace odd reflection can be performed after this change. -/
theorem boundaryNormalizerEquiv_image_upperHalfPlane
    :
    boundaryNormalizerEquiv A₀ h₀ '' upperHalfPlane = upperHalfPlane := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [upperHalfPlane, Set.mem_ofPred_eq,
      boundaryNormalizerEquiv_apply_zero] using hx
  · intro hy
    let L := boundaryNormalizerEquiv A₀ h₀
    refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
    have hzero : L (L.symm y) 0 = y 0 := congrArg (fun z ↦ z 0) (L.apply_symm_apply y)
    have hpre : L.symm y 0 = y 0 := by
      rw [← hzero]
      exact (boundaryNormalizerEquiv_apply_zero A₀ h₀ (L.symm y)).symm
    simpa only [upperHalfPlane, Set.mem_ofPred_eq, hpre] using hy

/-- On the boundary line the triangular normalizer is exactly positive
tangential scaling by the frozen normal-normal flux entry. -/
@[simp] theorem boundaryNormalizerEquiv_apply_boundaryPoint
    (t : ℝ) :
    boundaryNormalizerEquiv A₀ h₀ (boundaryPoint t) =
      boundaryPoint (A₀ 0 0 * t) := by
  ext i
  fin_cases i <;>
    simp [boundaryNormalizerEquiv, ConjugateMetricMatrix.boundaryNormalizerLinearEquiv,
      ConjugateMetricMatrix.boundaryNormalizer, ConjugateMetricMatrix.conjugateRows,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, boundaryPoint]

/-- The inverse normalizer therefore restricts to reciprocal tangential
scaling on the boundary line. -/
@[simp] theorem boundaryNormalizerEquiv_symm_boundaryPoint
    (t : ℝ) :
    (boundaryNormalizerEquiv A₀ h₀).symm (boundaryPoint t) =
      boundaryPoint (t / A₀ 0 0) := by
  apply (boundaryNormalizerEquiv A₀ h₀).injective
  rw [(boundaryNormalizerEquiv A₀ h₀).apply_symm_apply,
    boundaryNormalizerEquiv_apply_boundaryPoint]
  congr 1
  field_simp [ne_of_gt (h₀)]

/-- The inverse image of the target normal axis under the triangular
normalizer.  This is the first row of the inverse-coordinate chain rule. -/
@[simp] theorem boundaryNormalizerEquiv_symm_coordinateAxis_zero
    :
    (boundaryNormalizerEquiv A₀ h₀).symm (coordinateAxis 0) =
      coordinateAxis 0 +
        (A₀ 1 0 /
          A₀ 0 0) • coordinateAxis 1 := by
  ext i
  fin_cases i <;>
    simp [boundaryNormalizerEquiv, ConjugateMetricMatrix.boundaryNormalizerLinearEquiv,
      coordinateAxis]

/-- The inverse image of the target tangential axis under the triangular
normalizer.  It has no normal component, which is what preserves the zero
tangential trace condition before odd reflection. -/
@[simp] theorem boundaryNormalizerEquiv_symm_coordinateAxis_one
    :
    (boundaryNormalizerEquiv A₀ h₀).symm (coordinateAxis 1) =
      (A₀ 0 0)⁻¹ • coordinateAxis 1 := by
  ext i
  fin_cases i <;>
    simp [boundaryNormalizerEquiv, ConjugateMetricMatrix.boundaryNormalizerLinearEquiv,
      coordinateAxis]

@[simp] theorem inverseCoeff_zero_zero :
    inverseCoeff (boundaryNormalizerEquiv A₀ h₀) 0 0 = 1 := by
  change (boundaryNormalizerEquiv A₀ h₀).symm (coordinateAxis 0) 0 = 1
  rw [boundaryNormalizerEquiv_symm_coordinateAxis_zero]
  simp [coordinateAxis]

@[simp] theorem inverseCoeff_zero_one :
    inverseCoeff (boundaryNormalizerEquiv A₀ h₀) 0 1 =
      A₀ 1 0 /
        A₀ 0 0 := by
  change (boundaryNormalizerEquiv A₀ h₀).symm (coordinateAxis 0) 1 = _
  rw [boundaryNormalizerEquiv_symm_coordinateAxis_zero]
  simp [coordinateAxis]

@[simp] theorem inverseCoeff_one_zero :
    inverseCoeff (boundaryNormalizerEquiv A₀ h₀) 1 0 = 0 := by
  change (boundaryNormalizerEquiv A₀ h₀).symm (coordinateAxis 1) 0 = 0
  rw [boundaryNormalizerEquiv_symm_coordinateAxis_one]
  simp [coordinateAxis]

@[simp] theorem inverseCoeff_one_one :
    inverseCoeff (boundaryNormalizerEquiv A₀ h₀) 1 1 =
      (A₀ 0 0)⁻¹ := by
  change (boundaryNormalizerEquiv A₀ h₀).symm (coordinateAxis 1) 1 = _
  rw [boundaryNormalizerEquiv_symm_coordinateAxis_one]
  simp [coordinateAxis]

/-- Common boundary factor: the inverse bulk Haar factor followed by the
inverse positive tangential dilation along the boundary line. -/
def normalizedTraceScale : ℝ :=
  ((haarFactor (volume : Measure CoordinatePlane) volume
      (boundaryNormalizerEquiv A₀ h₀)).toReal *
    A₀ 0 0)⁻¹

def normalizedValueTrace {f : CoordinatePlane → ℝ}
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) : ℝ → ℝ :=
  fun t ↦ normalizedTraceScale A₀ h₀ *
    G.valueTrace (t / A₀ 0 0)

def normalizedFirstTrace {f : CoordinatePlane → ℝ}
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) (i : Fin 2) : ℝ → ℝ :=
  fun t ↦ normalizedTraceScale A₀ h₀ *
    (inverseCoeff (boundaryNormalizerEquiv A₀ h₀) i 0 *
        G.firstTrace 0 (t / A₀ 0 0) +
      inverseCoeff (boundaryNormalizerEquiv A₀ h₀) i 1 *
        G.firstTrace 1 (t / A₀ 0 0))

/-- Upper-half-plane value after applying the frozen normalizer, before any
reflection across the boundary. -/
def normalizedUpperValue (f : CoordinatePlane → ℝ) :
    CoordinatePlane → ℝ :=
  f ∘ (affine (boundaryNormalizerEquiv A₀ h₀) 0).symm

/-- First target-coordinate slots obtained by the inverse-coordinate chain
rule on the still one-sided Green jet. -/
def normalizedUpperFirst
    (g : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2) : CoordinatePlane → ℝ :=
  fun y ↦
    inverseCoeff (boundaryNormalizerEquiv A₀ h₀) i 0 *
        g 0 ((affine (boundaryNormalizerEquiv A₀ h₀) 0).symm y) +
      inverseCoeff (boundaryNormalizerEquiv A₀ h₀) i 1 *
        g 1 ((affine (boundaryNormalizerEquiv A₀ h₀) 0).symm y)

/-- Ordered second target-coordinate slots.  No Hessian symmetry is used. -/
def normalizedUpperSecond
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (i j : Fin 2) :
    CoordinatePlane → ℝ :=
  fun y ↦ transformedSecondValue
    (boundaryNormalizerEquiv A₀ h₀)
    (fun k l ↦ h k l
      ((affine (boundaryNormalizerEquiv A₀ h₀) 0).symm y)) i j

/-- Recombining a normalized one-sided Hessian with the inverse normalizer
recovers every original ordered component at the corresponding point. -/
theorem transformedSecondValue_symm_normalizedUpperSecond
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (x : CoordinatePlane) (k l : Fin 2) :
    transformedSecondValue (boundaryNormalizerEquiv A₀ h₀).symm
      (fun i j ↦ normalizedUpperSecond A₀ h₀ h i j
        (boundaryNormalizerEquiv A₀ h₀ x)) k l = h k l x := by
  unfold normalizedUpperSecond
  simp only [AffineHaarWeakTransport.affine_symm_apply, sub_zero,
    (boundaryNormalizerEquiv A₀ h₀).symm_apply_apply]
  exact transformedSecondValue_symm_transformedSecondValue _ _ _ _

theorem normalized_image_upper :
    affine (boundaryNormalizerEquiv A₀ h₀) 0 '' upperHalfPlane =
      upperHalfPlane := by
  calc
    affine (boundaryNormalizerEquiv A₀ h₀) 0 '' upperHalfPlane =
        boundaryNormalizerEquiv A₀ h₀ '' upperHalfPlane := by
      apply Set.image_congr
      intro x hx
      simp [affine_apply]
    _ = upperHalfPlane :=
      boundaryNormalizerEquiv_image_upperHalfPlane A₀ h₀

theorem normalizedUpperValue_memLp
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) :
    MemLp (normalizedUpperValue A₀ h₀ f) 2
      (volume.restrict upperHalfPlane) := by
  have H := (AffineRestrictedIntegration.memLp volume volume
    (boundaryNormalizerEquiv A₀ h₀) 0 upperHalfPlane f 2).mp G.value_memLp
  rw [normalized_image_upper A₀ h₀] at H
  exact H

theorem normalizedUpperFirst_memLp
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) (i : Fin 2) :
    MemLp (normalizedUpperFirst A₀ h₀ g i) 2
      (volume.restrict upperHalfPlane) := by
  have H (k : Fin 2) := (AffineRestrictedIntegration.memLp volume volume
    (boundaryNormalizerEquiv A₀ h₀) 0 upperHalfPlane (g k) 2).mp
      (G.first_memLp k)
  rw [normalized_image_upper A₀ h₀] at H
  exact ((H 0).const_mul _).add ((H 1).const_mul _)

theorem normalizedUpperSecond_memLp
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) (i j : Fin 2) :
    MemLp (normalizedUpperSecond A₀ h₀ h i j) 2
      (volume.restrict upperHalfPlane) := by
  have H (k l : Fin 2) := (AffineRestrictedIntegration.memLp volume volume
    (boundaryNormalizerEquiv A₀ h₀) 0 upperHalfPlane (h k l) 2).mp
      (G.second_memLp k l)
  rw [normalized_image_upper A₀ h₀] at H
  exact (((H 0 0).const_mul _).add ((H 1 0).const_mul _)).const_mul _ |>.add
    ((((H 0 1).const_mul _).add ((H 1 1).const_mul _)).const_mul _)

include h₀ in
theorem div_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving
      (fun t : ℝ ↦ t / A₀ 0 0)
      volume volume := by
  have ha : A₀ 0 0 ≠ 0 := ne_of_gt
    (h₀)
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun t : ℝ ↦ t / A₀ 0 0) =
      ((A₀ 0 0)⁻¹ • ·) by
    funext t; simp [div_eq_mul_inv, mul_comm]]
  rw [Measure.map_addHaar_smul volume (inv_ne_zero ha)]
  exact Measure.smul_absolutelyContinuous

include h₀ in
theorem memLp_comp_div
    {q : ℝ → ℝ} (hq : MemLp q 2 volume) :
    MemLp (fun t ↦ q (t / A₀ 0 0))
      2 volume := by
  have ha : A₀ 0 0 ≠ 0 := ne_of_gt
    (h₀)
  let c : ℝ≥0∞ := ENNReal.ofReal
    (abs (((A₀ 0 0)⁻¹) ^
      finrank ℝ ℝ)⁻¹)
  have hmap : Measure.map
      (fun t : ℝ ↦ t / A₀ 0 0) volume =
        c • volume := by
    rw [show (fun t : ℝ ↦ t / A₀ 0 0) =
        ((A₀ 0 0)⁻¹ • ·) by
      funext t; simp [div_eq_mul_inv, mul_comm]]
    exact Measure.map_addHaar_smul volume (inv_ne_zero ha)
  have hqmap : MemLp q 2 (Measure.map
      (fun t : ℝ ↦ t / A₀ 0 0) volume) := by
    rw [hmap]
    exact hq.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff hqmap.aestronglyMeasurable (by fun_prop)).mp hqmap

theorem normalizedValueTrace_memLp
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) :
    MemLp (normalizedValueTrace A₀ h₀ G) 2 volume := by
  exact (memLp_comp_div A₀ h₀ G.valueTrace_memLp).const_mul _

theorem normalizedFirstTrace_memLp
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) (i : Fin 2) :
    MemLp (normalizedFirstTrace A₀ h₀ G i) 2 volume := by
  have H (k : Fin 2) := memLp_comp_div A₀ h₀ (G.firstTrace_memLp k)
  exact (((H 0).const_mul _).add ((H 1).const_mul _)).const_mul _

def normalizerPullbackTest (φ : CoordinatePlane → ℝ) :
    CoordinatePlane → ℝ :=
  φ ∘ affine (boundaryNormalizerEquiv A₀ h₀) 0

/-- Exact boundary change of variables.  The normalized trace contains the
inverse bulk Haar factor and the reciprocal boundary dilation; after
integration, the latter is canceled by the positive tangential Jacobian. -/
theorem boundaryPairing_rescaled_normalizer
    (trace : ℝ → ℝ) (φ : CoordinatePlane → ℝ) :
    boundaryPairing
        (fun t ↦ normalizedTraceScale A₀ h₀ *
          trace (t / A₀ 0 0)) φ =
      normalizedTraceScale A₀ h₀ *
        A₀ 0 0 *
          boundaryPairing trace
            (fun x ↦ φ (boundaryNormalizerEquiv A₀ h₀ x)) := by
  let a := A₀ 0 0
  have ha : 0 < a := h₀
  rw [boundaryPairing]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  congr 1
  have H := Measure.integral_comp_div
    (g := fun s : ℝ ↦ trace s * φ (boundaryPoint (a * s))) a
  rw [abs_of_pos ha] at H
  calc
    ∫ t, trace (t / a) * φ (boundaryPoint t) =
        ∫ t, (fun s : ℝ ↦ trace s * φ (boundaryPoint (a * s))) (t / a) := by
      apply integral_congr_ae
      exact .of_forall fun t ↦ by
        simp only
        congr 3
        field_simp [ha.ne']
    _ = a * ∫ s, trace s * φ (boundaryPoint (a * s)) := by
      simpa only [smul_eq_mul] using H
    _ = a * boundaryPairing trace
          (fun x ↦ φ (boundaryNormalizerEquiv A₀ h₀ x)) := by
      congr 1
      apply integral_congr_ae
      exact .of_forall fun s ↦ by
        change trace s * φ (boundaryPoint (a * s)) =
          trace s * φ (boundaryNormalizerEquiv A₀ h₀ (boundaryPoint s))
        rw [boundaryNormalizerEquiv_apply_boundaryPoint]
    _ = _ := by
      ring

/-- After multiplying by the bulk Haar factor, the normalized boundary
pairing is exactly the old pairing against the pulled-back test. -/
theorem haarFactor_mul_boundaryPairing_rescaled_normalizer
    (trace : ℝ → ℝ) (φ : CoordinatePlane → ℝ) :
    (haarFactor (volume : Measure CoordinatePlane) volume
        (boundaryNormalizerEquiv A₀ h₀)).toReal *
      boundaryPairing
        (fun t ↦ normalizedTraceScale A₀ h₀ *
          trace (t / A₀ 0 0)) φ =
      boundaryPairing trace
        (normalizerPullbackTest A₀ h₀ φ) := by
  let J := (haarFactor (volume : Measure CoordinatePlane) volume
    (boundaryNormalizerEquiv A₀ h₀)).toReal
  let a := A₀ 0 0
  have hJ : J ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨(haarFactor_pos (volume : Measure CoordinatePlane) volume
      (boundaryNormalizerEquiv A₀ h₀)).ne',
     haarFactor_ne_top (volume : Measure CoordinatePlane) volume
      (boundaryNormalizerEquiv A₀ h₀)⟩
  have ha : a ≠ 0 := ne_of_gt
    (h₀)
  rw [boundaryPairing_rescaled_normalizer A₀ h₀]
  change J * ((J * a)⁻¹ * a * _) = _
  have hpull : (fun x ↦ φ (boundaryNormalizerEquiv A₀ h₀ x)) =
      normalizerPullbackTest A₀ h₀ φ := by
    funext x
    simp [normalizerPullbackTest, affine_apply]
  rw [← hpull]
  field_simp

/-- Restricted bulk integrals acquire exactly the Haar factor under the
boundary normalizer, whose affine image of the upper half-plane is itself. -/
theorem integral_mul_comp_normalizer
    (q r : CoordinatePlane → ℝ) :
    (∫ x, q x * r
        (affine (boundaryNormalizerEquiv A₀ h₀) 0 x)
        ∂(volume.restrict upperHalfPlane)) =
      (haarFactor (volume : Measure CoordinatePlane) volume
        (boundaryNormalizerEquiv A₀ h₀)).toReal *
      ∫ y, q ((affine (boundaryNormalizerEquiv A₀ h₀) 0).symm y) *
        r y ∂(volume.restrict upperHalfPlane) := by
  have H := (AffineRestrictedIntegration.integrable_integral volume volume
    (boundaryNormalizerEquiv A₀ h₀) 0 upperHalfPlane
    (fun x ↦ q x * r
      (affine (boundaryNormalizerEquiv A₀ h₀) 0 x))).2
  rw [normalized_image_upper A₀ h₀] at H
  simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using H

/-- The two coordinate Green identities combine into the identity for an
arbitrary constant coordinate direction. -/
theorem UpperGreenW22Data.firstGreen_linear
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) (c₀ c₁ : ℝ)
    (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x, f x * (c₀ * fderiv ℝ φ x (coordinateAxis 0) +
        c₁ * fderiv ℝ φ x (coordinateAxis 1))
        ∂(volume.restrict upperHalfPlane)) =
      -c₀ * boundaryPairing G.valueTrace φ -
        ∫ x, (c₀ * g 0 x + c₁ * g 1 x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
  have hd (k : Fin 2) : MemLp (fun x ↦ fderiv ℝ φ x (coordinateAxis k)) 2
      (volume.restrict upperHalfPlane) :=
    ((EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis k)).continuous
      |>.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis k))).restrict _
  have hp : MemLp φ 2 (volume.restrict upperHalfPlane) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
  have hL (k : Fin 2) : Integrable
      (fun x ↦ f x * fderiv ℝ φ x (coordinateAxis k))
      (volume.restrict upperHalfPlane) := G.value_memLp.integrable_mul (hd k)
  have hR (k : Fin 2) : Integrable (fun x ↦ g k x * φ x)
      (volume.restrict upperHalfPlane) := (G.first_memLp k).integrable_mul hp
  calc
    (∫ x, f x * (c₀ * fderiv ℝ φ x (coordinateAxis 0) +
        c₁ * fderiv ℝ φ x (coordinateAxis 1))
        ∂(volume.restrict upperHalfPlane)) =
        c₀ * ∫ x, f x * fderiv ℝ φ x (coordinateAxis 0)
            ∂(volume.restrict upperHalfPlane) +
          c₁ * ∫ x, f x * fderiv ℝ φ x (coordinateAxis 1)
            ∂(volume.restrict upperHalfPlane) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        ((hL 0).const_mul c₀) ((hL 1).const_mul c₁)]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by ring
    _ = c₀ * (-boundaryPairing G.valueTrace φ -
          ∫ x, g 0 x * φ x ∂(volume.restrict upperHalfPlane)) +
        c₁ * (-0 - ∫ x, g 1 x * φ x ∂(volume.restrict upperHalfPlane)) := by
      rw [G.firstGreen 0 φ hφ hφc, G.firstGreen 1 φ hφ hφc]
      norm_num
    _ = -c₀ * boundaryPairing G.valueTrace φ -
        ∫ x, (c₀ * g 0 x + c₁ * g 1 x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
      rw [show (∫ x, (c₀ * g 0 x + c₁ * g 1 x) * φ x
          ∂(volume.restrict upperHalfPlane)) =
          c₀ * ∫ x, g 0 x * φ x ∂(volume.restrict upperHalfPlane) +
          c₁ * ∫ x, g 1 x * φ x ∂(volume.restrict upperHalfPlane) by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add
          ((hR 0).const_mul c₀) ((hR 1).const_mul c₁)]
        apply integral_congr_ae
        exact .of_forall fun x ↦ by ring]
      ring

theorem boundaryPairing_linear
    (b₀ b₁ : ℝ → ℝ) (hb₀ : MemLp b₀ 2 volume) (hb₁ : MemLp b₁ 2 volume)
    (c₀ c₁ : ℝ) (φ : CoordinatePlane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    boundaryPairing (fun t ↦ c₀ * b₀ t + c₁ * b₁ t) φ =
      c₀ * boundaryPairing b₀ φ + c₁ * boundaryPairing b₁ φ := by
  have hp := SteklovLean.HalfSpaceSmoothGreenWitness.memLp_boundaryComp
    hφ.continuous hφc
  have h₀ : Integrable (fun t ↦ b₀ t * φ (boundaryPoint t)) volume := hb₀.integrable_mul hp
  have h₁ : Integrable (fun t ↦ b₁ t * φ (boundaryPoint t)) volume := hb₁.integrable_mul hp
  simp only [boundaryPairing]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h₀.const_mul c₀) (h₁.const_mul c₁)]
  apply integral_congr_ae
  exact .of_forall fun t ↦ by ring

/-- Second Green in a constant combination of the two derivative
directions, with the first slot held fixed. -/
theorem UpperGreenW22Data.secondGreen_linear
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) (k : Fin 2) (d₀ d₁ : ℝ)
    (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x, g k x * (d₀ * fderiv ℝ φ x (coordinateAxis 0) +
        d₁ * fderiv ℝ φ x (coordinateAxis 1))
        ∂(volume.restrict upperHalfPlane)) =
      -d₀ * boundaryPairing (G.firstTrace k) φ -
        ∫ x, (d₀ * h k 0 x + d₁ * h k 1 x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
  have hd (l : Fin 2) : MemLp (fun x ↦ fderiv ℝ φ x (coordinateAxis l)) 2
      (volume.restrict upperHalfPlane) :=
    ((EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis l)).continuous
      |>.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis l))).restrict _
  have hp : MemLp φ 2 (volume.restrict upperHalfPlane) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
  have hL (l : Fin 2) : Integrable
      (fun x ↦ g k x * fderiv ℝ φ x (coordinateAxis l))
      (volume.restrict upperHalfPlane) := (G.first_memLp k).integrable_mul (hd l)
  have hR (l : Fin 2) : Integrable (fun x ↦ h k l x * φ x)
      (volume.restrict upperHalfPlane) := (G.second_memLp k l).integrable_mul hp
  calc
    (∫ x, g k x * (d₀ * fderiv ℝ φ x (coordinateAxis 0) +
        d₁ * fderiv ℝ φ x (coordinateAxis 1))
        ∂(volume.restrict upperHalfPlane)) =
        d₀ * ∫ x, g k x * fderiv ℝ φ x (coordinateAxis 0)
            ∂(volume.restrict upperHalfPlane) +
          d₁ * ∫ x, g k x * fderiv ℝ φ x (coordinateAxis 1)
            ∂(volume.restrict upperHalfPlane) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        ((hL 0).const_mul d₀) ((hL 1).const_mul d₁)]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by ring
    _ = d₀ * (-boundaryPairing (G.firstTrace k) φ -
          ∫ x, h k 0 x * φ x ∂(volume.restrict upperHalfPlane)) +
        d₁ * (-0 - ∫ x, h k 1 x * φ x ∂(volume.restrict upperHalfPlane)) := by
      rw [G.secondGreen k 0 φ hφ hφc, G.secondGreen k 1 φ hφ hφc]
      norm_num
    _ = -d₀ * boundaryPairing (G.firstTrace k) φ -
        ∫ x, (d₀ * h k 0 x + d₁ * h k 1 x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
      rw [show (∫ x, (d₀ * h k 0 x + d₁ * h k 1 x) * φ x
          ∂(volume.restrict upperHalfPlane)) =
          d₀ * ∫ x, h k 0 x * φ x ∂(volume.restrict upperHalfPlane) +
          d₁ * ∫ x, h k 1 x * φ x ∂(volume.restrict upperHalfPlane) by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add
          ((hR 0).const_mul d₀) ((hR 1).const_mul d₁)]
        apply integral_congr_ae
        exact .of_forall fun x ↦ by ring]
      ring

/-- Bilinear inverse-coordinate recombination of the second Green identity.
The first coefficients recombine the differentiated slot and the second
coefficients recombine the test direction. -/
theorem UpperGreenW22Data.secondGreen_bilinear
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) (c₀ c₁ d₀ d₁ : ℝ)
    (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x, (c₀ * g 0 x + c₁ * g 1 x) *
        (d₀ * fderiv ℝ φ x (coordinateAxis 0) +
          d₁ * fderiv ℝ φ x (coordinateAxis 1))
        ∂(volume.restrict upperHalfPlane)) =
      -d₀ * boundaryPairing
          (fun t ↦ c₀ * G.firstTrace 0 t + c₁ * G.firstTrace 1 t) φ -
        ∫ x, (d₀ * (c₀ * h 0 0 x + c₁ * h 1 0 x) +
          d₁ * (c₀ * h 0 1 x + c₁ * h 1 1 x)) * φ x
          ∂(volume.restrict upperHalfPlane) := by
  have hd (l : Fin 2) : MemLp (fun x ↦ fderiv ℝ φ x (coordinateAxis l)) 2
      (volume.restrict upperHalfPlane) :=
    ((EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis l)).continuous
      |>.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis l))).restrict _
  have hdir : MemLp (fun x ↦ d₀ * fderiv ℝ φ x (coordinateAxis 0) +
      d₁ * fderiv ℝ φ x (coordinateAxis 1)) 2
      (volume.restrict upperHalfPlane) :=
    ((hd 0).const_mul _).add ((hd 1).const_mul _)
  have hp : MemLp φ 2 (volume.restrict upperHalfPlane) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
  have hL (k : Fin 2) : Integrable (fun x ↦ g k x *
      (d₀ * fderiv ℝ φ x (coordinateAxis 0) +
        d₁ * fderiv ℝ φ x (coordinateAxis 1)))
      (volume.restrict upperHalfPlane) := (G.first_memLp k).integrable_mul hdir
  have hhdir (k : Fin 2) : MemLp
      (fun x ↦ d₀ * h k 0 x + d₁ * h k 1 x) 2
      (volume.restrict upperHalfPlane) :=
    ((G.second_memLp k 0).const_mul _).add ((G.second_memLp k 1).const_mul _)
  have hR (k : Fin 2) : Integrable
      (fun x ↦ (d₀ * h k 0 x + d₁ * h k 1 x) * φ x)
      (volume.restrict upperHalfPlane) := (hhdir k).integrable_mul hp
  have hb := boundaryPairing_linear (G.firstTrace 0) (G.firstTrace 1)
    (G.firstTrace_memLp 0) (G.firstTrace_memLp 1) c₀ c₁ φ hφ hφc
  have H₀ :=
    SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.secondGreen_linear
      G 0 d₀ d₁ φ hφ hφc
  have H₁ :=
    SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.secondGreen_linear
      G 1 d₀ d₁ φ hφ hφc
  calc
    (∫ x, (c₀ * g 0 x + c₁ * g 1 x) *
        (d₀ * fderiv ℝ φ x (coordinateAxis 0) +
          d₁ * fderiv ℝ φ x (coordinateAxis 1))
        ∂(volume.restrict upperHalfPlane)) =
        c₀ * ∫ x, g 0 x * (d₀ * fderiv ℝ φ x (coordinateAxis 0) +
            d₁ * fderiv ℝ φ x (coordinateAxis 1))
            ∂(volume.restrict upperHalfPlane) +
          c₁ * ∫ x, g 1 x * (d₀ * fderiv ℝ φ x (coordinateAxis 0) +
            d₁ * fderiv ℝ φ x (coordinateAxis 1))
            ∂(volume.restrict upperHalfPlane) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        ((hL 0).const_mul c₀) ((hL 1).const_mul c₁)]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by ring
    _ = c₀ * (-d₀ * boundaryPairing (G.firstTrace 0) φ -
          ∫ x, (d₀ * h 0 0 x + d₁ * h 0 1 x) * φ x
            ∂(volume.restrict upperHalfPlane)) +
        c₁ * (-d₀ * boundaryPairing (G.firstTrace 1) φ -
          ∫ x, (d₀ * h 1 0 x + d₁ * h 1 1 x) * φ x
            ∂(volume.restrict upperHalfPlane)) := by rw [H₀, H₁]
    _ = -d₀ * boundaryPairing
          (fun t ↦ c₀ * G.firstTrace 0 t + c₁ * G.firstTrace 1 t) φ -
        ∫ x, (d₀ * (c₀ * h 0 0 x + c₁ * h 1 0 x) +
          d₁ * (c₀ * h 0 1 x + c₁ * h 1 1 x)) * φ x
          ∂(volume.restrict upperHalfPlane) := by
      rw [hb]
      rw [show (∫ x, (d₀ * (c₀ * h 0 0 x + c₁ * h 1 0 x) +
          d₁ * (c₀ * h 0 1 x + c₁ * h 1 1 x)) * φ x
          ∂(volume.restrict upperHalfPlane)) =
          c₀ * ∫ x, (d₀ * h 0 0 x + d₁ * h 0 1 x) * φ x
            ∂(volume.restrict upperHalfPlane) +
          c₁ * ∫ x, (d₀ * h 1 0 x + d₁ * h 1 1 x) * φ x
            ∂(volume.restrict upperHalfPlane) by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add
          ((hR 0).const_mul c₀) ((hR 1).const_mul c₁)]
        apply integral_congr_ae
        exact .of_forall fun x ↦ by ring]
      ring

theorem contDiff_normalizerPullbackTest
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (normalizerPullbackTest A₀ h₀ φ) := by
  exact hφ.comp ((boundaryNormalizerEquiv A₀ h₀).contDiff.add contDiff_const)

theorem hasCompactSupport_normalizerPullbackTest
    {φ : CoordinatePlane → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (normalizerPullbackTest A₀ h₀ φ) := by
  exact hφ.comp_isClosedEmbedding
    (affine (boundaryNormalizerEquiv A₀ h₀) 0).isClosedEmbedding

theorem fderiv_normalizerPullbackTest_axis
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : CoordinatePlane) (k : Fin 2) :
    fderiv ℝ (normalizerPullbackTest A₀ h₀ φ) x (coordinateAxis k) =
      fderiv ℝ φ
        (affine (boundaryNormalizerEquiv A₀ h₀) 0 x)
        (boundaryNormalizerEquiv A₀ h₀ (coordinateAxis k)) := by
  let L := boundaryNormalizerEquiv A₀ h₀
  let T := affine L 0
  have hT : HasFDerivAt (T : CoordinatePlane → CoordinatePlane)
      L.toContinuousLinearMap x := L.hasFDerivAt.add_const 0
  change fderiv ℝ (φ ∘ T) x (coordinateAxis k) =
    fderiv ℝ φ (T x) (L (coordinateAxis k))
  rw [fderiv_comp x (hφ.differentiable (by simp) (T x)) hT.differentiableAt,
    hT.fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-- The inverse-coordinate coefficients turn the two old directional
derivatives of the pulled-back test into the target coordinate derivative. -/
theorem recombine_pullbackTest_fderiv
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : CoordinatePlane) (i : Fin 2) :
    inverseCoeff (boundaryNormalizerEquiv A₀ h₀) i 0 *
        fderiv ℝ (normalizerPullbackTest A₀ h₀ φ) x (coordinateAxis 0) +
      inverseCoeff (boundaryNormalizerEquiv A₀ h₀) i 1 *
        fderiv ℝ (normalizerPullbackTest A₀ h₀ φ) x (coordinateAxis 1) =
      fderiv ℝ φ
        (affine (boundaryNormalizerEquiv A₀ h₀) 0 x)
        (coordinateAxis i) := by
  let L := boundaryNormalizerEquiv A₀ h₀
  let D := fderiv ℝ φ (affine L 0 x)
  rw [fderiv_normalizerPullbackTest_axis A₀ h₀ hφ x 0,
    fderiv_normalizerPullbackTest_axis A₀ h₀ hφ x 1]
  change inverseCoeff L i 0 * D (L (coordinateAxis 0)) +
      inverseCoeff L i 1 * D (L (coordinateAxis 1)) = D (coordinateAxis i)
  have H := congrArg (fun v ↦ D v) (recombine_axes L i)
  simpa only [map_add, map_smul, smul_eq_mul] using H

/-- The first Green identity survives the frozen normalization with the
rescaled value trace and inverse-coordinate first slots. -/
theorem normalized_firstGreen
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h)
    (i : Fin 2) (φ : CoordinatePlane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ y, normalizedUpperValue A₀ h₀ f y *
        fderiv ℝ φ y (coordinateAxis i) ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then
          boundaryPairing (normalizedValueTrace A₀ h₀ G) φ else 0) -
        ∫ y, normalizedUpperFirst A₀ h₀ g i y * φ y
          ∂(volume.restrict upperHalfPlane) := by
  let L := boundaryNormalizerEquiv A₀ h₀
  let T := affine L 0
  let J := (haarFactor (volume : Measure CoordinatePlane) volume L).toReal
  let c₀ := inverseCoeff L i 0
  let c₁ := inverseCoeff L i 1
  let ψ := normalizerPullbackTest A₀ h₀ φ
  have hJ : J ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨(haarFactor_pos (volume : Measure CoordinatePlane) volume L).ne',
      haarFactor_ne_top (volume : Measure CoordinatePlane) volume L⟩
  have hψ : ContDiff ℝ ∞ ψ := contDiff_normalizerPullbackTest A₀ h₀ hφ
  have hψc : HasCompactSupport ψ :=
    hasCompactSupport_normalizerPullbackTest A₀ h₀ hφc
  have hleft : J *
      (∫ y, normalizedUpperValue A₀ h₀ f y *
        fderiv ℝ φ y (coordinateAxis i) ∂(volume.restrict upperHalfPlane)) =
      ∫ x, f x * (c₀ * fderiv ℝ ψ x (coordinateAxis 0) +
        c₁ * fderiv ℝ ψ x (coordinateAxis 1))
        ∂(volume.restrict upperHalfPlane) := by
    calc
      J * (∫ y, normalizedUpperValue A₀ h₀ f y *
          fderiv ℝ φ y (coordinateAxis i) ∂(volume.restrict upperHalfPlane)) =
          ∫ x, f x * fderiv ℝ φ (T x) (coordinateAxis i)
            ∂(volume.restrict upperHalfPlane) := by
        symm
        simpa [J, L, T, normalizedUpperValue] using
          integral_mul_comp_normalizer A₀ h₀ f
            (fun y ↦ fderiv ℝ φ y (coordinateAxis i))
      _ = ∫ x, f x * (c₀ * fderiv ℝ ψ x (coordinateAxis 0) +
          c₁ * fderiv ℝ ψ x (coordinateAxis 1))
          ∂(volume.restrict upperHalfPlane) := by
        apply integral_congr_ae
        exact .of_forall fun x ↦ by
          apply congrArg (fun z ↦ f x * z)
          simpa [T, c₀, c₁, ψ, L] using
            (recombine_pullbackTest_fderiv A₀ h₀ hφ x i).symm
  have hright : J *
      (∫ y, normalizedUpperFirst A₀ h₀ g i y * φ y
        ∂(volume.restrict upperHalfPlane)) =
      ∫ x, (c₀ * g 0 x + c₁ * g 1 x) * ψ x
        ∂(volume.restrict upperHalfPlane) := by
    symm
    simpa [J, L, T, c₀, c₁, ψ, normalizedUpperFirst,
      normalizerPullbackTest] using
      integral_mul_comp_normalizer A₀ h₀
        (fun x ↦ c₀ * g 0 x + c₁ * g 1 x) φ
  have hboundary : J *
      boundaryPairing (normalizedValueTrace A₀ h₀ G) φ =
      boundaryPairing G.valueTrace ψ := by
    change J * boundaryPairing
      (fun t ↦ normalizedTraceScale A₀ h₀ *
        G.valueTrace (t / A₀ 0 0)) φ =
      boundaryPairing G.valueTrace ψ
    simpa [J, L, ψ] using
      haarFactor_mul_boundaryPairing_rescaled_normalizer
        A₀ h₀ G.valueTrace φ
  have hgreen :=
    SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.firstGreen_linear
      G c₀ c₁ ψ hψ hψc
  have hc₀ : c₀ = if i = 0 then 1 else 0 := by
    fin_cases i <;> simp [c₀, L]
  apply mul_left_cancel₀ hJ
  rw [mul_sub, hright]
  calc
    J * (∫ y, normalizedUpperValue A₀ h₀ f y *
        fderiv ℝ φ y (coordinateAxis i) ∂(volume.restrict upperHalfPlane)) =
        ∫ x, f x * (c₀ * fderiv ℝ ψ x (coordinateAxis 0) +
          c₁ * fderiv ℝ ψ x (coordinateAxis 1))
          ∂(volume.restrict upperHalfPlane) := hleft
    _ = -c₀ * boundaryPairing G.valueTrace ψ -
        ∫ x, (c₀ * g 0 x + c₁ * g 1 x) * ψ x
          ∂(volume.restrict upperHalfPlane) := hgreen
    _ = J * -(if i = 0 then
          boundaryPairing (normalizedValueTrace A₀ h₀ G) φ else 0) -
        ∫ x, (c₀ * g 0 x + c₁ * g 1 x) * ψ x
          ∂(volume.restrict upperHalfPlane) := by
      rw [hc₀]
      by_cases hi : i = 0
      · simp only [if_pos hi, one_mul]
        rw [← hboundary]
        ring
      · simp [hi]

/-- The second Green identity survives the frozen normalization, with both
ordered derivative indices recombined and the corresponding first trace. -/
theorem normalized_secondGreen
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h)
    (i j : Fin 2) (φ : CoordinatePlane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ y, normalizedUpperFirst A₀ h₀ g i y *
        fderiv ℝ φ y (coordinateAxis j) ∂(volume.restrict upperHalfPlane)) =
      -(if j = 0 then
          boundaryPairing (normalizedFirstTrace A₀ h₀ G i) φ else 0) -
        ∫ y, normalizedUpperSecond A₀ h₀ h i j y * φ y
          ∂(volume.restrict upperHalfPlane) := by
  let L := boundaryNormalizerEquiv A₀ h₀
  let T := affine L 0
  let J := (haarFactor (volume : Measure CoordinatePlane) volume L).toReal
  let c₀ := inverseCoeff L i 0
  let c₁ := inverseCoeff L i 1
  let d₀ := inverseCoeff L j 0
  let d₁ := inverseCoeff L j 1
  let ψ := normalizerPullbackTest A₀ h₀ φ
  have hJ : J ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨(haarFactor_pos (volume : Measure CoordinatePlane) volume L).ne',
      haarFactor_ne_top (volume : Measure CoordinatePlane) volume L⟩
  have hψ : ContDiff ℝ ∞ ψ := contDiff_normalizerPullbackTest A₀ h₀ hφ
  have hψc : HasCompactSupport ψ :=
    hasCompactSupport_normalizerPullbackTest A₀ h₀ hφc
  have hleft : J *
      (∫ y, normalizedUpperFirst A₀ h₀ g i y *
        fderiv ℝ φ y (coordinateAxis j) ∂(volume.restrict upperHalfPlane)) =
      ∫ x, (c₀ * g 0 x + c₁ * g 1 x) *
        (d₀ * fderiv ℝ ψ x (coordinateAxis 0) +
          d₁ * fderiv ℝ ψ x (coordinateAxis 1))
        ∂(volume.restrict upperHalfPlane) := by
    calc
      J * (∫ y, normalizedUpperFirst A₀ h₀ g i y *
          fderiv ℝ φ y (coordinateAxis j) ∂(volume.restrict upperHalfPlane)) =
          ∫ x, (c₀ * g 0 x + c₁ * g 1 x) *
            fderiv ℝ φ (T x) (coordinateAxis j)
            ∂(volume.restrict upperHalfPlane) := by
        symm
        simpa [J, L, T, c₀, c₁, normalizedUpperFirst] using
          integral_mul_comp_normalizer A₀ h₀
            (fun x ↦ c₀ * g 0 x + c₁ * g 1 x)
            (fun y ↦ fderiv ℝ φ y (coordinateAxis j))
      _ = ∫ x, (c₀ * g 0 x + c₁ * g 1 x) *
          (d₀ * fderiv ℝ ψ x (coordinateAxis 0) +
            d₁ * fderiv ℝ ψ x (coordinateAxis 1))
          ∂(volume.restrict upperHalfPlane) := by
        apply integral_congr_ae
        exact .of_forall fun x ↦ by
          apply congrArg (fun z ↦ (c₀ * g 0 x + c₁ * g 1 x) * z)
          simpa [T, d₀, d₁, ψ, L] using
            (recombine_pullbackTest_fderiv A₀ h₀ hφ x j).symm
  have hright : J *
      (∫ y, normalizedUpperSecond A₀ h₀ h i j y * φ y
        ∂(volume.restrict upperHalfPlane)) =
      ∫ x, (d₀ * (c₀ * h 0 0 x + c₁ * h 1 0 x) +
        d₁ * (c₀ * h 0 1 x + c₁ * h 1 1 x)) * ψ x
        ∂(volume.restrict upperHalfPlane) := by
    symm
    simpa [J, L, T, c₀, c₁, d₀, d₁, ψ, normalizedUpperSecond,
      transformedSecondValue, normalizerPullbackTest] using
      integral_mul_comp_normalizer A₀ h₀
        (fun x ↦ d₀ * (c₀ * h 0 0 x + c₁ * h 1 0 x) +
          d₁ * (c₀ * h 0 1 x + c₁ * h 1 1 x)) φ
  have hboundary : J *
      boundaryPairing (normalizedFirstTrace A₀ h₀ G i) φ =
      boundaryPairing
        (fun t ↦ c₀ * G.firstTrace 0 t + c₁ * G.firstTrace 1 t) ψ := by
    change J * boundaryPairing
      (fun t ↦ normalizedTraceScale A₀ h₀ *
        (c₀ * G.firstTrace 0
            (t / A₀ 0 0) +
          c₁ * G.firstTrace 1
            (t / A₀ 0 0))) φ = _
    simpa [J, L, ψ, c₀, c₁] using
      haarFactor_mul_boundaryPairing_rescaled_normalizer A₀ h₀
        (fun t ↦ c₀ * G.firstTrace 0 t + c₁ * G.firstTrace 1 t) φ
  have hgreen :=
    SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.secondGreen_bilinear
      G c₀ c₁ d₀ d₁ ψ hψ hψc
  have hd₀ : d₀ = if j = 0 then 1 else 0 := by
    fin_cases j <;> simp [d₀, L]
  apply mul_left_cancel₀ hJ
  rw [mul_sub, hright]
  calc
    J * (∫ y, normalizedUpperFirst A₀ h₀ g i y *
        fderiv ℝ φ y (coordinateAxis j) ∂(volume.restrict upperHalfPlane)) =
      ∫ x, (c₀ * g 0 x + c₁ * g 1 x) *
        (d₀ * fderiv ℝ ψ x (coordinateAxis 0) +
          d₁ * fderiv ℝ ψ x (coordinateAxis 1))
        ∂(volume.restrict upperHalfPlane) := hleft
    _ = -d₀ * boundaryPairing
          (fun t ↦ c₀ * G.firstTrace 0 t + c₁ * G.firstTrace 1 t) ψ -
        ∫ x, (d₀ * (c₀ * h 0 0 x + c₁ * h 1 0 x) +
          d₁ * (c₀ * h 0 1 x + c₁ * h 1 1 x)) * ψ x
          ∂(volume.restrict upperHalfPlane) := hgreen
    _ = J * -(if j = 0 then
          boundaryPairing (normalizedFirstTrace A₀ h₀ G i) φ else 0) -
        ∫ x, (d₀ * (c₀ * h 0 0 x + c₁ * h 1 0 x) +
          d₁ * (c₀ * h 0 1 x + c₁ * h 1 1 x)) * ψ x
          ∂(volume.restrict upperHalfPlane) := by
      rw [hd₀]
      by_cases hj : j = 0
      · simp only [if_pos hj, one_mul]
        rw [← hboundary]
        ring
      · simp [hj]

/-- The complete upper-half-plane Green carrier after frozen normalization.
This is the carrier to which odd continuation must be applied. -/
noncomputable def normalizedUpperGreen
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) :
    UpperGreenW22Data
      (normalizedUpperValue A₀ h₀ f)
      (normalizedUpperFirst A₀ h₀ g)
      (normalizedUpperSecond A₀ h₀ h) where
  valueTrace := normalizedValueTrace A₀ h₀ G
  firstTrace := normalizedFirstTrace A₀ h₀ G
  value_memLp := normalizedUpperValue_memLp A₀ h₀ G
  first_memLp := normalizedUpperFirst_memLp A₀ h₀ G
  second_memLp := normalizedUpperSecond_memLp A₀ h₀ G
  valueTrace_memLp := normalizedValueTrace_memLp A₀ h₀ G
  firstTrace_memLp := normalizedFirstTrace_memLp A₀ h₀ G
  firstGreen := normalized_firstGreen A₀ h₀ G
  secondGreen := normalized_secondGreen A₀ h₀ G

/-- A zero Dirichlet trace remains zero after normalization. -/
theorem normalizedValueTrace_zero
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

    (G : UpperGreenW22Data f g h)
    (hz : G.valueTrace =ᵐ[volume] (0 : ℝ → ℝ)) :
    normalizedValueTrace A₀ h₀ G =ᵐ[volume] (0 : ℝ → ℝ) := by
  have hp := QuasiMeasurePreserving.ae (div_quasiMeasurePreserving A₀ h₀) hz
  filter_upwards [hp] with t ht
  simp [normalizedValueTrace, ht]

/-- Because the inverse normalizer sends the target tangential axis to a
multiple of the old tangential axis, a zero tangential first trace remains
zero. -/
theorem normalizedFirstTrace_one_zero
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

    (G : UpperGreenW22Data f g h)
    (hz : G.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ)) :
    normalizedFirstTrace A₀ h₀ G 1 =ᵐ[volume] (0 : ℝ → ℝ) := by
  have hp := QuasiMeasurePreserving.ae (div_quasiMeasurePreserving A₀ h₀) hz
  filter_upwards [hp] with t ht
  simp [normalizedFirstTrace, ht]

/-- The two seam hypotheses needed for odd continuation are inherited from
the original upper Green carrier. -/
theorem normalizedUpperGreen_zero_traces
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h)
    (hv : G.valueTrace =ᵐ[volume] (0 : ℝ → ℝ))
    (ht : G.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ)) :
    (normalizedUpperGreen A₀ h₀ G).valueTrace =ᵐ[volume]
        (0 : ℝ → ℝ) ∧
      (normalizedUpperGreen A₀ h₀ G).firstTrace 1 =ᵐ[volume]
        (0 : ℝ → ℝ) := by
  exact ⟨normalizedValueTrace_zero A₀ h₀ G hv,
    normalizedFirstTrace_one_zero A₀ h₀ G ht⟩

theorem affineNormalizerSymm_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving
      (affine (boundaryNormalizerEquiv A₀ h₀) 0).symm
      (volume : Measure CoordinatePlane) volume := by
  let L := boundaryNormalizerEquiv A₀ h₀
  have heq : (affine L 0).symm = affine L.symm 0 := by
    ext x k
    rw [affine_symm_apply, affine_apply]
    simp
  rw [heq]
  refine ⟨(affine L.symm 0).continuous.measurable, ?_⟩
  rw [map_affine volume volume L.symm 0]
  exact Measure.smul_absolutelyContinuous

/-- A common support of all seven upper Green slots is carried to its exact
affine image by frozen normalization, before reflection. -/
theorem normalizedUpperGreen_zero_ae_outside_image
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) {S : Set CoordinatePlane}
    (hz : ∀ᵐ x ∂volume, x ∉ S →
      f x = 0 ∧ (∀ k, g k x = 0) ∧ ∀ k l, h k l x = 0) :
    let T := affine (boundaryNormalizerEquiv A₀ h₀) 0
    ∀ᵐ y ∂volume, y ∉ T '' S →
      normalizedUpperValue A₀ h₀ f y = 0 ∧
        (∀ i, normalizedUpperFirst A₀ h₀ g i y = 0) ∧
          ∀ i j, normalizedUpperSecond A₀ h₀ h i j y = 0 := by
  let T := affine (boundaryNormalizerEquiv A₀ h₀) 0
  have hp := QuasiMeasurePreserving.ae (affineNormalizerSymm_quasiMeasurePreserving A₀ h₀) hz
  filter_upwards [hp] with y hy hnot
  have hpre : T.symm y ∉ S := by
    intro hs
    exact hnot ⟨T.symm y, hs, T.apply_symm_apply y⟩
  obtain ⟨hf, hg, hh⟩ := hy hpre
  refine ⟨?_, ?_, ?_⟩
  · exact hf
  · intro i
    simp [normalizedUpperFirst, hg]
  · intro i j
    simp [normalizedUpperSecond, transformedSecondValue, hh]

/-- Exact normal-row flux transport for any coefficient matrix. The
original Haar trace factor and tangential dilation are both retained. -/
theorem normalized_boundary_flux
    (A : CoordinatePlane → Matrix (Fin 2) (Fin 2) ℝ)
    {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) (t : ℝ) :
    (∑ j, ConjugateMetricMatrix.boundaryNormalizedMatrix A₀
        (A ((boundaryNormalizerEquiv A₀ h₀).symm (boundaryPoint t))) 0 j *
      normalizedFirstTrace A₀ h₀ G j t) =
      (normalizedTraceScale A₀ h₀ / A₀ 0 0) *
        ∑ j, A (boundaryPoint (t / A₀ 0 0)) 0 j * G.firstTrace j (t / A₀ 0 0) := by
  simp only [boundaryNormalizerEquiv_symm_boundaryPoint, normalizedFirstTrace,
    Fin.sum_univ_two, inverseCoeff_zero_zero, inverseCoeff_zero_one,
    inverseCoeff_one_zero, inverseCoeff_one_one, one_mul, zero_mul, zero_add]
  simp only [ConjugateMetricMatrix.boundaryNormalizedMatrix,
    ConjugateMetricMatrix.boundaryNormalizer, ConjugateMetricMatrix.conjugateRows,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
  field_simp
  <;> ring

end SteklovLean.BoundaryMatrixGreenTransport

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.normalized_boundary_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.normalized_boundary_flux

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.inverseCoeff_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.inverseCoeff_zero_zero

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.normalizedValueTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.normalizedValueTrace_zero

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.normalizedFirstTrace_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.normalizedFirstTrace_one_zero

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperValue_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperValue_memLp

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperFirst_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperFirst_memLp

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperSecond_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperSecond_memLp

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.normalizedValueTrace_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.normalizedValueTrace_memLp

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.normalizedFirstTrace_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.normalizedFirstTrace_memLp

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.boundaryPairing_rescaled_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.boundaryPairing_rescaled_normalizer

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.recombine_pullbackTest_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.recombine_pullbackTest_fderiv

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.haarFactor_mul_boundaryPairing_rescaled_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.haarFactor_mul_boundaryPairing_rescaled_normalizer

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.integral_mul_comp_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.integral_mul_comp_normalizer

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.firstGreen_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.firstGreen_linear

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.normalized_firstGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.normalized_firstGreen

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.boundaryPairing_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.boundaryPairing_linear

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.secondGreen_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.secondGreen_linear

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.secondGreen_bilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.secondGreen_bilinear

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.normalized_secondGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.normalized_secondGreen

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperGreen_zero_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperGreen_zero_traces

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.transformedSecondValue_symm_normalizedUpperSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.transformedSecondValue_symm_normalizedUpperSecond

/-- info: 'SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperGreen_zero_ae_outside_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperGreen_zero_ae_outside_image
