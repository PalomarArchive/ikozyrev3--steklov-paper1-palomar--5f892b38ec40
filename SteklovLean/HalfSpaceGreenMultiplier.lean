module

public import SteklovLean.HalfSpaceC1FluxGreen
public import SteklovLean.WeakLocalMultiplier
public import SteklovLean.L2CoefficientFreezing

@[expose] public section

/-!
# Smooth multipliers in the half-plane Green carrier

This file begins the exact cutoff-product interface needed by the
zero-Dirichlet odd reflection.  The first-order formula below retains the
true multiplied boundary value rather than introducing a new trace premise.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceGreenMultiplier

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWeakGreenTests HalfSpaceC1FluxGreen

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
  (G : UpperGreenW22Data f g h)
  {a φ : CoordinatePlane → ℝ}

/-- All terms in the value-level cutoff Green formula are integrable from
the existing `L²` carrier and compact support of the test. -/
theorem value_row_pairings (ha : ContDiffOn ℝ 1 a upperHalfPlane)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ) (i : Fin 2) :
    Integrable (fun x ↦ a x * f x * withinPartial φ i x)
        (volume.restrict upperHalfPlane) ∧
      Integrable (fun x ↦ a x * g i x * φ x)
        (volume.restrict upperHalfPlane) ∧
      Integrable (fun x ↦ withinPartial a i x * f x * φ x)
        (volume.restrict upperHalfPlane) ∧
      Integrable (fun t ↦ a (boundaryPoint t) * G.valueTrace t * φ (boundaryPoint t))
        volume := by
  have hL := G.value_memLp.integrable_mul
    (memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
      (ha.continuousOn.mul (continuousOn_withinPartial hφ i))
      (hasCompactSupport_withinPartial hφc i).mul_left 2)
  have hR := (G.first_memLp i).integrable_mul
    (memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
      (ha.continuousOn.mul hφ.continuousOn) hφc.mul_left 2)
  have hD := G.value_memLp.integrable_mul
    (memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
      ((continuousOn_withinPartial ha i).mul hφ.continuousOn) hφc.mul_left 2)
  have hB := G.valueTrace_memLp.integrable_mul
    (memLp_boundary (ha.continuousOn.mul hφ.continuousOn) hφc.mul_left 2)
  refine ⟨hL.congr (.of_forall fun x ↦ ?_), hR.congr (.of_forall fun x ↦ ?_),
    hD.congr (.of_forall fun x ↦ ?_), hB.congr (.of_forall fun t ↦ ?_)⟩ <;>
    simp only [Pi.mul_apply] <;> ring

/-- Green's formula for a smooth scalar times the value slot.  Its boundary
term is exactly the scalar boundary reading times the original value trace. -/
theorem value_row_green (ha : ContDiffOn ℝ 1 a upperHalfPlane)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ) (i : Fin 2) :
    (∫ x, a x * f x * withinPartial φ i x ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then
          ∫ t, a (boundaryPoint t) * G.valueTrace t * φ (boundaryPoint t)
        else 0) -
        ∫ x, (a x * g i x + withinPartial a i x * f x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
  have H := upperFirstGreen_within G i (ha.mul hφ) hφc.mul_left
  have hi := value_row_pairings G ha hφ hφc i
  have hL : (∫ x, f x * withinPartial (fun y ↦ a y * φ y) i x
      ∂(volume.restrict upperHalfPlane)) =
      (∫ x, a x * f x * withinPartial φ i x ∂(volume.restrict upperHalfPlane)) +
        ∫ x, withinPartial a i x * f x * φ x ∂(volume.restrict upperHalfPlane) := by
    rw [← integral_add hi.1 hi.2.2.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [withinPartial_mul ha hφ i hx]
    ring
  have hR : (∫ x, g i x * (a x * φ x) ∂(volume.restrict upperHalfPlane)) =
      ∫ x, a x * g i x * φ x ∂(volume.restrict upperHalfPlane) := by
    apply integral_congr_ae
    exact .of_forall fun x ↦ by ring
  have hB : boundaryPairing G.valueTrace (fun x ↦ a x * φ x) =
      ∫ t, a (boundaryPoint t) * G.valueTrace t * φ (boundaryPoint t) := by
    apply integral_congr_ae
    exact .of_forall fun t ↦ by ring
  have hsum : (∫ x, (a x * g i x + withinPartial a i x * f x) * φ x
      ∂(volume.restrict upperHalfPlane)) =
      (∫ x, a x * g i x * φ x ∂(volume.restrict upperHalfPlane)) +
        ∫ x, withinPartial a i x * f x * φ x
          ∂(volume.restrict upperHalfPlane) := by
    simp only [add_mul]
    exact integral_add hi.2.1 hi.2.2.1
  rw [hL, hR, hB] at H
  rw [hsum]
  linarith only [H]

/-- For a globally smooth test, the preceding one-sided formula is exactly
the ordinary-derivative Green identity required by `UpperGreenW22Data`. -/
theorem value_row_green_smooth (ha : ContDiff ℝ 1 a)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (i : Fin 2) :
    (∫ x, a x * f x * fderiv ℝ φ x (coordinateAxis i)
      ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then
          ∫ t, a (boundaryPoint t) * G.valueTrace t * φ (boundaryPoint t)
        else 0) -
        ∫ x, (a x * g i x + fderiv ℝ a x (coordinateAxis i) * f x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
  have H := value_row_green G ha.contDiffOn (hφ.of_le (by norm_num)).contDiffOn hφc i
  have hdφ : (fun x ↦ withinPartial φ i x) =ᵐ[volume.restrict upperHalfPlane]
      fun x ↦ fderiv ℝ φ x (coordinateAxis i) := by
    apply ae_restrict_of_forall_mem measurableSet_upperHalfPlane
    intro x hx
    exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis i))
      ((hφ.differentiable (by simp)).differentiableAt.fderivWithin
        (uniqueDiffOn_upper x hx))
  have hda : (fun x ↦ withinPartial a i x) =ᵐ[volume.restrict upperHalfPlane]
      fun x ↦ fderiv ℝ a x (coordinateAxis i) := by
    apply ae_restrict_of_forall_mem measurableSet_upperHalfPlane
    intro x hx
    exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis i))
      ((ha.differentiable (by simp)).differentiableAt.fderivWithin
        (uniqueDiffOn_upper x hx))
  have hleft : (∫ x, a x * f x * withinPartial φ i x
      ∂(volume.restrict upperHalfPlane)) =
      ∫ x, a x * f x * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane) := by
    apply integral_congr_ae
    filter_upwards [hdφ] with x hx
    rw [hx]
  have hright : (∫ x, (a x * g i x + withinPartial a i x * f x) * φ x
      ∂(volume.restrict upperHalfPlane)) =
      ∫ x, (a x * g i x + fderiv ℝ a x (coordinateAxis i) * f x) * φ x
        ∂(volume.restrict upperHalfPlane) := by
    apply integral_congr_ae
    filter_upwards [hda] with x hx
    rw [hx]
  rw [hleft, hright] at H
  exact H

/-- The derivative-level coefficient Green formula in the ordinary
derivative notation used by the weak carrier. -/
theorem first_row_green_smooth (ha : ContDiff ℝ 1 a)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (j i : Fin 2) :
    (∫ x, a x * g j x * fderiv ℝ φ x (coordinateAxis i)
      ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then
          ∫ t, a (boundaryPoint t) * G.firstTrace j t * φ (boundaryPoint t)
        else 0) -
        ∫ x, (a x * h j i x + fderiv ℝ a x (coordinateAxis i) * g j x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
  have H := row_green G ha.contDiffOn (hφ.of_le (by norm_num)).contDiffOn hφc j i
  have hdφ : (fun x ↦ withinPartial φ i x) =ᵐ[volume.restrict upperHalfPlane]
      fun x ↦ fderiv ℝ φ x (coordinateAxis i) := by
    apply ae_restrict_of_forall_mem measurableSet_upperHalfPlane
    intro x hx
    exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis i))
      ((hφ.differentiable (by simp)).differentiableAt.fderivWithin
        (uniqueDiffOn_upper x hx))
  have hda : (fun x ↦ withinPartial a i x) =ᵐ[volume.restrict upperHalfPlane]
      fun x ↦ fderiv ℝ a x (coordinateAxis i) := by
    apply ae_restrict_of_forall_mem measurableSet_upperHalfPlane
    intro x hx
    exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis i))
      ((ha.differentiable (by simp)).differentiableAt.fderivWithin
        (uniqueDiffOn_upper x hx))
  have hleft : (∫ x, a x * g j x * withinPartial φ i x
      ∂(volume.restrict upperHalfPlane)) =
      ∫ x, a x * g j x * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane) := by
    apply integral_congr_ae
    filter_upwards [hdφ] with x hx
    rw [hx]
  have hright : (∫ x, (a x * h j i x + withinPartial a i x * g j x) * φ x
      ∂(volume.restrict upperHalfPlane)) =
      ∫ x, (a x * h j i x + fderiv ℝ a x (coordinateAxis i) * g j x) * φ x
        ∂(volume.restrict upperHalfPlane) := by
    apply integral_congr_ae
    filter_upwards [hda] with x hx
    rw [hx]
  rw [hleft, hright] at H
  exact H

/-- Value slot of the exact second-order Leibniz jet. -/
def mulValue (a f : CoordinatePlane → ℝ) : CoordinatePlane → ℝ :=
  fun x ↦ a x * f x

/-- First slots of the exact second-order Leibniz jet. -/
def mulFirst (a f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ) :
    Fin 2 → CoordinatePlane → ℝ :=
  fun i x ↦ a x * g i x + fderiv ℝ a x (coordinateAxis i) * f x

/-- Ordered second slots of the exact second-order Leibniz jet. -/
def mulSecond (a f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :
    Fin 2 → Fin 2 → CoordinatePlane → ℝ :=
  fun i j x ↦ a x * h i j x + fderiv ℝ a x (coordinateAxis j) * g i x +
    fderiv ℝ a x (coordinateAxis i) * g j x +
      fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x (coordinateAxis j) * f x

/-- Multiplication by a fixed scalar function commutes with subtraction in
the value slot. -/
theorem mulValue_sub (a f₁ f₂ : CoordinatePlane → ℝ) :
    mulValue a f₁ - mulValue a f₂ = mulValue a (f₁ - f₂) := by
  funext x
  simp only [Pi.sub_apply, mulValue]
  ring

/-- The exact first-order Leibniz jet is linear in the value and first
slots when the multiplier is fixed. -/
theorem mulFirst_sub (a f₁ f₂ : CoordinatePlane → ℝ)
    (g₁ g₂ : Fin 2 → CoordinatePlane → ℝ) :
    mulFirst a f₁ g₁ - mulFirst a f₂ g₂ =
      mulFirst a (f₁ - f₂) (g₁ - g₂) := by
  funext i x
  simp only [Pi.sub_apply, mulFirst]
  ring

/-- The exact second-order Leibniz jet is linear in all three jet levels
when the multiplier is fixed. -/
theorem mulSecond_sub (a f₁ f₂ : CoordinatePlane → ℝ)
    (g₁ g₂ : Fin 2 → CoordinatePlane → ℝ)
    (h₁ h₂ : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :
    mulSecond a f₁ g₁ h₁ - mulSecond a f₂ g₂ h₂ =
      mulSecond a (f₁ - f₂) (g₁ - g₂) (h₁ - h₂) := by
  funext i j x
  simp only [Pi.sub_apply, mulSecond]
  ring

/-- Where the multiplier is nonzero, its value slot recovers the original
value exactly.  This is the zeroth-order inverse Leibniz formula. -/
theorem value_eq_mulValue_div (a f : CoordinatePlane → ℝ) (x : CoordinatePlane)
    (ha : a x ≠ 0) :
    f x = mulValue a f x / a x := by
  simp only [mulValue]
  field_simp

/-- Where the multiplier is nonzero, a localized first slot recovers the
original first slot after subtracting the lower Leibniz term. -/
theorem first_eq_mulFirst_sub_div (a f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2) (x : CoordinatePlane)
    (ha : a x ≠ 0) :
    g i x =
      (mulFirst a f g i x - fderiv ℝ a x (coordinateAxis i) * f x) / a x := by
  simp only [mulFirst]
  field_simp
  ring

/-- Where the multiplier is nonzero, a localized ordered second slot
recovers the original second slot after subtracting all lower Leibniz
terms. -/
theorem second_eq_mulSecond_sub_div (a f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (i j : Fin 2) (x : CoordinatePlane) (ha : a x ≠ 0) :
    h i j x =
      (mulSecond a f g h i j x -
          (fderiv ℝ a x (coordinateAxis j) * g i x +
            fderiv ℝ a x (coordinateAxis i) * g j x +
            fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x
              (coordinateAxis j) * f x)) / a x := by
  simp only [mulSecond]
  field_simp
  ring

/-- A pointwise inverse bound for the value slot.  The parameter `B` is a
local bound for the reciprocal multiplier. -/
theorem abs_value_le_mulValue (a f : CoordinatePlane → ℝ) (x : CoordinatePlane)
    (ha : a x ≠ 0) {B : ℝ} (hB : |(a x)⁻¹| ≤ B) :
    |f x| ≤ B * |mulValue a f x| := by
  rw [value_eq_mulValue_div a f x ha, div_eq_mul_inv, abs_mul]
  calc
    |mulValue a f x| * |(a x)⁻¹| ≤ |mulValue a f x| * B :=
      mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    _ = B * |mulValue a f x| := mul_comm _ _

/-- A pointwise inverse bound for one first slot, retaining only the
zeroth-order original term on the right. -/
theorem abs_first_le_mulFirst (a f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2) (x : CoordinatePlane)
    (ha : a x ≠ 0) {B : ℝ} (hB : |(a x)⁻¹| ≤ B) :
    |g i x| ≤ B *
      (|mulFirst a f g i x| + |fderiv ℝ a x (coordinateAxis i)| * |f x|) := by
  rw [first_eq_mulFirst_sub_div a f g i x ha, div_eq_mul_inv, abs_mul]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  calc
    |mulFirst a f g i x - fderiv ℝ a x (coordinateAxis i) * f x| * |(a x)⁻¹| ≤
        (|mulFirst a f g i x| + |fderiv ℝ a x (coordinateAxis i) * f x|) *
          |(a x)⁻¹| :=
      mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)
    _ ≤ (|mulFirst a f g i x| + |fderiv ℝ a x (coordinateAxis i) * f x|) * B :=
      mul_le_mul_of_nonneg_left hB (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = B * (|mulFirst a f g i x| +
        |fderiv ℝ a x (coordinateAxis i)| * |f x|) := by
      rw [abs_mul]
      ring

/-- A pointwise inverse bound for one ordered second slot.  Together with
`abs_value_le_mulValue` and `abs_first_le_mulFirst`, this is the triangular
estimate used to remove a partition multiplier from the complete jet. -/
theorem abs_second_le_mulSecond (a f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (i j : Fin 2) (x : CoordinatePlane) (ha : a x ≠ 0)
    {B : ℝ} (hB : |(a x)⁻¹| ≤ B) :
    |h i j x| ≤ B *
      (|mulSecond a f g h i j x| +
        |fderiv ℝ a x (coordinateAxis j)| * |g i x| +
        |fderiv ℝ a x (coordinateAxis i)| * |g j x| +
        |fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x
          (coordinateAxis j)| * |f x|) := by
  rw [second_eq_mulSecond_sub_div a f g h i j x ha, div_eq_mul_inv, abs_mul]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  let q := fderiv ℝ a x (coordinateAxis j) * g i x +
    fderiv ℝ a x (coordinateAxis i) * g j x +
    fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x (coordinateAxis j) * f x
  let u := fderiv ℝ a x (coordinateAxis j) * g i x
  let v := fderiv ℝ a x (coordinateAxis i) * g j x
  let w := fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x
    (coordinateAxis j) * f x
  have hq : |q| ≤
      |fderiv ℝ a x (coordinateAxis j)| * |g i x| +
      |fderiv ℝ a x (coordinateAxis i)| * |g j x| +
      |fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x
        (coordinateAxis j)| * |f x| := by
    change |u + v + w| ≤ _
    calc
      |u + v + w| ≤ |u + v| + |w| := abs_add_le _ _
      _ ≤ (|u| + |v|) + |w| := add_le_add (abs_add_le u v) (le_refl |w|)
      _ = _ := by simp only [u, v, w, abs_mul]
  calc
    |mulSecond a f g h i j x - q| * |(a x)⁻¹| ≤
        (|mulSecond a f g h i j x| + |q|) * |(a x)⁻¹| :=
      mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)
    _ ≤ (|mulSecond a f g h i j x| +
          (|fderiv ℝ a x (coordinateAxis j)| * |g i x| +
            |fderiv ℝ a x (coordinateAxis i)| * |g j x| +
            |fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x
              (coordinateAxis j)| * |f x|)) * |(a x)⁻¹| :=
      mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hq) (abs_nonneg _)
    _ ≤ (|mulSecond a f g h i j x| +
          (|fderiv ℝ a x (coordinateAxis j)| * |g i x| +
            |fderiv ℝ a x (coordinateAxis i)| * |g j x| +
            |fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x
              (coordinateAxis j)| * |f x|)) * B :=
      mul_le_mul_of_nonneg_left hB (add_nonneg (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- Lower-order terms produced when a matrix contracts the Hessian of a
smoothly multiplied Green jet. -/
def principalCommutator
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (a f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (x : CoordinatePlane) : ℝ :=
  ∑ ij : Fin 2 × Fin 2, A ij.1 ij.2 x *
    (fderiv ℝ a x (coordinateAxis ij.2) * g ij.1 x +
      fderiv ℝ a x (coordinateAxis ij.1) * g ij.2 x +
        fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis ij.1)) x
          (coordinateAxis ij.2) * f x)

/-- Exact principal-part Leibniz identity for all four ordered Hessian
slots. -/
theorem sum_mulSecond_eq_mul_sum_add_principalCommutator
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (a f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (x : CoordinatePlane) :
    (∑ ij : Fin 2 × Fin 2,
      A ij.1 ij.2 x * mulSecond a f g h ij.1 ij.2 x) =
      a x * (∑ ij : Fin 2 × Fin 2,
        A ij.1 ij.2 x * h ij.1 ij.2 x) +
      principalCommutator A a f g x := by
  simp only [mulSecond, principalCommutator, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  ring

/-- On a compact coordinate region, the principal commutator is `L²` as
soon as the matrix and the first two multiplier derivatives are continuous
there.  Thus this term uses only the value and first slots of the weak jet. -/
theorem principalCommutator_memLp_restrict_compact
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {a f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hA : ∀ i j, ContinuousOn (A i j) K)
    (ha1 : ∀ i, ContinuousOn
      (fun x ↦ fderiv ℝ a x (coordinateAxis i)) K)
    (ha2 : ∀ i j, ContinuousOn
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x
        (coordinateAxis j)) K)
    (hf : MemLp f 2 (volume.restrict K))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict K)) :
    MemLp (principalCommutator A a f g) 2 (volume.restrict K) := by
  let term (i j : Fin 2) : CoordinatePlane → ℝ := fun x ↦
    (A i j x * fderiv ℝ a x (coordinateAxis j)) * g i x +
      (A i j x * fderiv ℝ a x (coordinateAxis i)) * g j x +
        (A i j x * fderiv ℝ
          (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x (coordinateAxis j)) * f x
  have hterm (i j : Fin 2) : MemLp (term i j) 2 (volume.restrict K) := by
    exact ((WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
      (hg i) hK ((hA i j).mul (ha1 j))).add
        (WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
          (hg j) hK ((hA i j).mul (ha1 i)))).add
      (WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
        hf hK ((hA i j).mul (ha2 i j)))
  have hsum := (((hterm 0 0).add (hterm 0 1)).add (hterm 1 0)).add (hterm 1 1)
  convert hsum using 1
  ext x
  simp only [principalCommutator, term, Fintype.sum_prod_type,
    Fin.sum_univ_two, Pi.add_apply]
  ring

/-- Coefficient of the value slot after regrouping the principal
commutator. -/
def principalValueCoeff
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (a : CoordinatePlane → ℝ) (x : CoordinatePlane) : ℝ :=
  ∑ ij : Fin 2 × Fin 2, A ij.1 ij.2 x *
    fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis ij.1)) x
      (coordinateAxis ij.2)

/-- Coefficient of one first slot after regrouping the principal
commutator. -/
def principalFirstCoeff
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (a : CoordinatePlane → ℝ) (k : Fin 2) (x : CoordinatePlane) : ℝ :=
  (∑ j, A k j x * fderiv ℝ a x (coordinateAxis j)) +
    ∑ i, A i k x * fderiv ℝ a x (coordinateAxis i)

/-- The explicit second-localization commutator is a value multiplier plus
two first-slot multipliers. -/
theorem principalCommutator_eq_regrouped
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (a f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (x : CoordinatePlane) :
    principalCommutator A a f g x =
      principalValueCoeff A a x * f x +
        ∑ k, principalFirstCoeff A a k x * g k x := by
  simp only [principalCommutator, principalValueCoeff, principalFirstCoeff,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem principalValueCoeff_continuousOn
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {a : CoordinatePlane → ℝ} {K : Set CoordinatePlane}
    (hA : ∀ i j, ContinuousOn (A i j) K)
    (ha2 : ∀ i j, ContinuousOn
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x
        (coordinateAxis j)) K) :
    ContinuousOn (principalValueCoeff A a) K := by
  apply ContinuousOn.congr
    (((((hA 0 0).mul (ha2 0 0)).add ((hA 0 1).mul (ha2 0 1))).add
      ((hA 1 0).mul (ha2 1 0))).add ((hA 1 1).mul (ha2 1 1)))
  intro x hx
  simp only [principalValueCoeff, Fintype.sum_prod_type, Fin.sum_univ_two,
    Pi.add_apply, Pi.mul_apply]
  ring

theorem principalFirstCoeff_continuousOn
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {a : CoordinatePlane → ℝ} {K : Set CoordinatePlane}
    (hA : ∀ i j, ContinuousOn (A i j) K)
    (ha1 : ∀ i, ContinuousOn
      (fun x ↦ fderiv ℝ a x (coordinateAxis i)) K) (k : Fin 2) :
    ContinuousOn (principalFirstCoeff A a k) K := by
  apply ContinuousOn.congr
    ((((hA k 0).mul (ha1 0)).add ((hA k 1).mul (ha1 1))).add
      (((hA 0 k).mul (ha1 0)).add ((hA 1 k).mul (ha1 1))))
  intro x hx
  simp only [principalFirstCoeff, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]

/-- The principal commutator as a bounded linear operator of its compact
`L²` value and first readings. -/
def principalCommutatorOperator
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {a : CoordinatePlane → ℝ} {K : Set CoordinatePlane}
    (hK : IsCompact K) (hA : ∀ i j, ContinuousOn (A i j) K)
    (ha1 : ∀ i, ContinuousOn
      (fun x ↦ fderiv ℝ a x (coordinateAxis i)) K)
    (ha2 : ∀ i j, ContinuousOn
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x
        (coordinateAxis j)) K) :
    (Lp ℝ 2 (volume.restrict K) ×
      (Fin 2 → Lp ℝ 2 (volume.restrict K))) →L[ℝ]
        Lp ℝ 2 (volume.restrict K) :=
  ((WeakLocalMultiplier.compactMultiplier hK
      (principalValueCoeff_continuousOn hA ha2)).comp
    (ContinuousLinearMap.fst ℝ _ _)) +
  ∑ k, (WeakLocalMultiplier.compactMultiplier hK
      (principalFirstCoeff_continuousOn hA ha1 k)).comp
    ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ Lp ℝ 2 (volume.restrict K)) k).comp
        (ContinuousLinearMap.snd ℝ _ _))

/-- The bounded compact operator represents the pointwise principal
commutator almost everywhere. -/
theorem principalCommutatorOperator_coe_ae
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {a : CoordinatePlane → ℝ} {K : Set CoordinatePlane}
    (hK : IsCompact K) (hA : ∀ i j, ContinuousOn (A i j) K)
    (ha1 : ∀ i, ContinuousOn
      (fun x ↦ fderiv ℝ a x (coordinateAxis i)) K)
    (ha2 : ∀ i j, ContinuousOn
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x
        (coordinateAxis j)) K)
    (f : Lp ℝ 2 (volume.restrict K))
    (g : Fin 2 → Lp ℝ 2 (volume.restrict K)) :
    (principalCommutatorOperator hK hA ha1 ha2 (f, g) : CoordinatePlane → ℝ)
      =ᵐ[volume.restrict K]
        principalCommutator A a (f : CoordinatePlane → ℝ)
          (fun k ↦ (g k : CoordinatePlane → ℝ)) := by
  change ((WeakLocalMultiplier.compactMultiplier hK
        (principalValueCoeff_continuousOn hA ha2) f +
      ∑ k, WeakLocalMultiplier.compactMultiplier hK
        (principalFirstCoeff_continuousOn hA ha1 k) (g k) :
          Lp ℝ 2 (volume.restrict K)) : CoordinatePlane → ℝ) =ᵐ[volume.restrict K] _
  have hv := WeakLocalMultiplier.compactMultiplier_coe_ae hK
    (principalValueCoeff_continuousOn hA ha2) f
  have hg : ∀ᵐ x ∂volume.restrict K, ∀ k,
      (WeakLocalMultiplier.compactMultiplier hK
        (principalFirstCoeff_continuousOn hA ha1 k) (g k) : CoordinatePlane → ℝ) x =
      principalFirstCoeff A a k x * g k x := by
    rw [ae_all_iff]
    intro k
    exact WeakLocalMultiplier.compactMultiplier_coe_ae hK
      (principalFirstCoeff_continuousOn hA ha1 k) (g k)
  have hsum := L2CoefficientFreezing.coeFn_finset_sum_ae
    (μ := volume.restrict K) Finset.univ
    (fun k ↦ WeakLocalMultiplier.compactMultiplier hK
      (principalFirstCoeff_continuousOn hA ha1 k) (g k))
  have hadd := Lp.coeFn_add
    (WeakLocalMultiplier.compactMultiplier hK
      (principalValueCoeff_continuousOn hA ha2) f)
    (∑ k, WeakLocalMultiplier.compactMultiplier hK
      (principalFirstCoeff_continuousOn hA ha1 k) (g k))
  filter_upwards [hv, hg, hsum, hadd] with x hvx hgx hsx hax
  rw [principalCommutator_eq_regrouped]
  change (_ + ∑ k, _ : Lp ℝ 2 (volume.restrict K)) x = _
  rw [hax]
  simp only [Pi.add_apply]
  rw [hvx, hsx]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact hgx k

/-- Quantitative lower-order estimate supplied by the operator norm. -/
theorem norm_principalCommutatorOperator_le
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {a : CoordinatePlane → ℝ} {K : Set CoordinatePlane}
    (hK : IsCompact K) (hA : ∀ i j, ContinuousOn (A i j) K)
    (ha1 : ∀ i, ContinuousOn
      (fun x ↦ fderiv ℝ a x (coordinateAxis i)) K)
    (ha2 : ∀ i j, ContinuousOn
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x
        (coordinateAxis j)) K)
    (v : Lp ℝ 2 (volume.restrict K) ×
      (Fin 2 → Lp ℝ 2 (volume.restrict K))) :
    ‖principalCommutatorOperator hK hA ha1 ha2 v‖ ≤
      ‖principalCommutatorOperator hK hA ha1 ha2‖ * ‖v‖ :=
  (principalCommutatorOperator hK hA ha1 ha2).le_opNorm v

/-- Boundary value of the product jet. -/
def mulValueTrace (a : CoordinatePlane → ℝ) (b : ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ a (boundaryPoint t) * b t

/-- Boundary first slots of the product jet. -/
def mulFirstTrace (a : CoordinatePlane → ℝ) (b : ℝ → ℝ)
    (c : Fin 2 → ℝ → ℝ) : Fin 2 → ℝ → ℝ :=
  fun i t ↦ a (boundaryPoint t) * c i t +
    fderiv ℝ a (boundaryPoint t) (coordinateAxis i) * b t

/-- A smooth multiplier turns a genuine half-plane Green carrier into the
exact second-order Leibniz carrier.  Only the six resulting `L²` facts are
parameters; both Green identities and both boundary trace formulas are
derived here. -/
def UpperGreenW22Data.mulSmooth (ha : ContDiff ℝ ∞ a)
    (hv : MemLp (mulValue a f) 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (mulFirst a f g i) 2 (volume.restrict upperHalfPlane))
    (hh : ∀ i j, MemLp (mulSecond a f g h i j) 2 (volume.restrict upperHalfPlane))
    (hb : MemLp (mulValueTrace a G.valueTrace) 2 volume)
    (hc : ∀ i, MemLp (mulFirstTrace a G.valueTrace G.firstTrace i) 2 volume) :
    UpperGreenW22Data (mulValue a f) (mulFirst a f g) (mulSecond a f g h) where
  valueTrace := mulValueTrace a G.valueTrace
  firstTrace := mulFirstTrace a G.valueTrace G.firstTrace
  value_memLp := hv
  first_memLp := hg
  second_memLp := hh
  valueTrace_memLp := hb
  firstTrace_memLp := hc
  firstGreen := by
    intro i φ hφ hφc
    simpa only [mulValue, mulFirst, mulValueTrace, boundaryPairing] using
      value_row_green_smooth G (ha.of_le (by norm_num)) hφ hφc i
  secondGreen := by
    intro i j φ hφ hφc
    let da : CoordinatePlane → ℝ := fun x ↦ fderiv ℝ a x (coordinateAxis i)
    have hda : ContDiff ℝ 1 da := by
      have hdaInf : ContDiff ℝ ∞ da := by
        simpa only [da] using (ha.fderiv_right (by simp)).clm_apply contDiff_const
      exact hdaInf.of_le (by norm_num)
    have H1 := first_row_green_smooth G (ha.of_le (by norm_num)) hφ hφc i j
    have H2 := value_row_green_smooth G hda hφ hφc j
    have I1 := row_pairings G (ha.of_le (by norm_num)).contDiffOn
      (hφ.of_le (by norm_num)).contDiffOn hφc i j
    have I2 := value_row_pairings G hda.contDiffOn
      (hφ.of_le (by norm_num)).contDiffOn hφc j
    have within_eq (b : CoordinatePlane → ℝ) (hb : ContDiff ℝ 1 b) :
        (fun x ↦ withinPartial b j x) =ᵐ[volume.restrict upperHalfPlane]
          fun x ↦ fderiv ℝ b x (coordinateAxis j) := by
      apply ae_restrict_of_forall_mem measurableSet_upperHalfPlane
      intro x hx
      exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis j))
        ((hb.differentiable (by simp)).differentiableAt.fderivWithin
          (uniqueDiffOn_upper x hx))
    have I1L : Integrable
        (fun x ↦ a x * g i x * fderiv ℝ φ x (coordinateAxis j))
        (volume.restrict upperHalfPlane) :=
      I1.1.congr ((within_eq φ (hφ.of_le (by norm_num))).mono fun x hx ↦ by
        exact congrArg (fun z ↦ a x * g i x * z) hx)
    have I2L : Integrable
        (fun x ↦ da x * f x * fderiv ℝ φ x (coordinateAxis j))
        (volume.restrict upperHalfPlane) :=
      I2.1.congr ((within_eq φ (hφ.of_le (by norm_num))).mono fun x hx ↦ by
        exact congrArg (fun z ↦ da x * f x * z) hx)
    have I1D : Integrable
        (fun x ↦ fderiv ℝ a x (coordinateAxis j) * g i x * φ x)
        (volume.restrict upperHalfPlane) :=
      I1.2.2.1.congr ((within_eq a (ha.of_le (by norm_num))).mono fun x hx ↦ by
        exact congrArg (fun z ↦ z * g i x * φ x) hx)
    have I2D : Integrable
        (fun x ↦ fderiv ℝ da x (coordinateAxis j) * f x * φ x)
        (volume.restrict upperHalfPlane) :=
      I2.2.2.1.congr ((within_eq da hda).mono fun x hx ↦ by
        exact congrArg (fun z ↦ z * f x * φ x) hx)
    have I1R : Integrable
        (fun x ↦ (a x * h i j x + fderiv ℝ a x (coordinateAxis j) * g i x) * φ x)
        (volume.restrict upperHalfPlane) := by
      exact (I1.2.1.add I1D).congr (.of_forall fun x ↦ by
        simp only [Pi.add_apply]
        ring)
    have I2R : Integrable
        (fun x ↦ (da x * g j x + fderiv ℝ da x (coordinateAxis j) * f x) * φ x)
        (volume.restrict upperHalfPlane) := by
      exact (I2.2.1.add I2D).congr (.of_forall fun x ↦ by
        simp only [Pi.add_apply]
        ring)
    have hleft :
        (∫ x, mulFirst a f g i x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict upperHalfPlane)) =
        (∫ x, a x * g i x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict upperHalfPlane)) +
        ∫ x, da x * f x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict upperHalfPlane) := by
      rw [← integral_add I1L I2L]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by simp only [mulFirst, da]; ring
    have hboundary :
        (∫ t, mulFirstTrace a G.valueTrace G.firstTrace i t * φ (boundaryPoint t)) =
        (∫ t, a (boundaryPoint t) * G.firstTrace i t * φ (boundaryPoint t)) +
        ∫ t, da (boundaryPoint t) * G.valueTrace t * φ (boundaryPoint t) := by
      rw [← integral_add I1.2.2.2 I2.2.2.2]
      apply integral_congr_ae
      exact .of_forall fun t ↦ by simp only [mulFirstTrace, da]; ring
    have hright :
        (∫ x, mulSecond a f g h i j x * φ x
          ∂(volume.restrict upperHalfPlane)) =
        (∫ x, (a x * h i j x + fderiv ℝ a x (coordinateAxis j) * g i x) * φ x
          ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (da x * g j x + fderiv ℝ da x (coordinateAxis j) * f x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
      rw [← integral_add I1R I2R]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by simp only [mulSecond, da]; ring
    have hif :
        (if j = 0 then
            ∫ t, mulFirstTrace a G.valueTrace G.firstTrace i t * φ (boundaryPoint t)
          else 0) =
        (if j = 0 then
            ∫ t, a (boundaryPoint t) * G.firstTrace i t * φ (boundaryPoint t)
          else 0) +
        (if j = 0 then
            ∫ t, da (boundaryPoint t) * G.valueTrace t * φ (boundaryPoint t)
          else 0) := by
      by_cases hj : j = 0 <;> simp only [hj, if_true, if_false, hboundary, add_zero]
    simp only [boundaryPairing]
    rw [hleft, hright, hif]
    linarith only [H1, H2]

/-- Boundedness of a multiplier and its first two directional derivatives
automatically supplies every `L²` premise of `mulSmooth`.  The boundary
bounds are kept explicit because they use the one-dimensional measure. -/
def UpperGreenW22Data.mulSmoothOfMemLpTop (ha : ContDiff ℝ ∞ a)
    (ha0 : MemLp a ∞ (volume.restrict upperHalfPlane))
    (ha1 : ∀ i, MemLp (fun x ↦ fderiv ℝ a x (coordinateAxis i)) ∞
      (volume.restrict upperHalfPlane))
    (ha2 : ∀ i j, MemLp
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x (coordinateAxis j))
      ∞ (volume.restrict upperHalfPlane))
    (hb0 : MemLp (fun t ↦ a (boundaryPoint t)) ∞ volume)
    (hb1 : ∀ i, MemLp (fun t ↦ fderiv ℝ a (boundaryPoint t) (coordinateAxis i)) ∞
      volume) :
    UpperGreenW22Data (mulValue a f) (mulFirst a f g) (mulSecond a f g h) := by
  have mul_mem {q b : CoordinatePlane → ℝ}
      (hq : MemLp q 2 (volume.restrict upperHalfPlane))
      (hb : MemLp b ∞ (volume.restrict upperHalfPlane)) :
      MemLp (fun x ↦ b x * q x) 2 (volume.restrict upperHalfPlane) := by
    simpa only [mul_comm] using hq.mul' (r := 2) hb
  have mul_mem_boundary {q b : ℝ → ℝ} (hq : MemLp q 2 volume)
      (hb : MemLp b ∞ volume) : MemLp (fun t ↦ b t * q t) 2 volume := by
    simpa only [mul_comm] using hq.mul' (r := 2) hb
  apply UpperGreenW22Data.mulSmooth G ha
  · exact mul_mem G.value_memLp ha0
  · intro i
    exact (mul_mem (G.first_memLp i) ha0).add (mul_mem G.value_memLp (ha1 i))
  · intro i j
    exact (((mul_mem (G.second_memLp i j) ha0).add
      (mul_mem (G.first_memLp i) (ha1 j))).add
      (mul_mem (G.first_memLp j) (ha1 i))).add (mul_mem G.value_memLp (ha2 i j))
  · exact mul_mem_boundary G.valueTrace_memLp hb0
  · intro i
    exact (mul_mem_boundary (G.firstTrace_memLp i) hb0).add
      (mul_mem_boundary G.valueTrace_memLp (hb1 i))

end SteklovLean.HalfSpaceGreenMultiplier

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.mulValue_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.mulValue_sub

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.mulFirst_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.mulFirst_sub

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.mulSecond_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.mulSecond_sub

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.value_eq_mulValue_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.value_eq_mulValue_div

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.first_eq_mulFirst_sub_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.first_eq_mulFirst_sub_div

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.second_eq_mulSecond_sub_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.second_eq_mulSecond_sub_div

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.abs_value_le_mulValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.abs_value_le_mulValue

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.abs_first_le_mulFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.abs_first_le_mulFirst

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.abs_second_le_mulSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.abs_second_le_mulSecond

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.value_row_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.value_row_green

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.UpperGreenW22Data.mulSmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.UpperGreenW22Data.mulSmooth

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.UpperGreenW22Data.mulSmoothOfMemLpTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.UpperGreenW22Data.mulSmoothOfMemLpTop

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.sum_mulSecond_eq_mul_sum_add_principalCommutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.sum_mulSecond_eq_mul_sum_add_principalCommutator

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.principalCommutator_memLp_restrict_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.principalCommutator_memLp_restrict_compact

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.principalValueCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.principalValueCoeff

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.principalFirstCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.principalFirstCoeff

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.principalCommutator_eq_regrouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.principalCommutator_eq_regrouped

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.principalValueCoeff_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.principalValueCoeff_continuousOn

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.principalFirstCoeff_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.principalFirstCoeff_continuousOn

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.principalCommutatorOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.principalCommutatorOperator

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.principalCommutatorOperator_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.principalCommutatorOperator_coe_ae

/-- info: 'SteklovLean.HalfSpaceGreenMultiplier.norm_principalCommutatorOperator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenMultiplier.norm_principalCommutatorOperator_le
