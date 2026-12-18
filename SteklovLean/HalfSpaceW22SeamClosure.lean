module

public import SteklovLean.HalfSpaceW22Extension

@[expose] public section

/-!
# Closing the weak derivative across the flat half-space seam

This module supplies the missing Green/trace mechanism for the three-scale reflection.  Boundary
terms are not hidden in a weak-extension premise: an upper-half-plane Green carrier records the
two genuine integration-by-parts formulas and their one-dimensional traces.  The lower formulas
are derived from the proved normal-rescaling Jacobian, and the two sides cancel because the
reflection coefficients reproduce the value and first normal jet.
-/

open MeasureTheory Set Function Filter
open scoped ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceW22SeamClosure

open SteklovLean
open SteklovLean.WeakDeriv
open SteklovLean.HalfSpaceW22Extension

noncomputable def coordinateAxis (i : Fin 2) : CoordinatePlane :=
  fun j ↦ if i = j then 1 else 0

@[simp] theorem coordinateAxis_apply (i j : Fin 2) : coordinateAxis i j = if i = j then 1 else 0 := by
  rfl

noncomputable def normalRescaleCLM (r : ℝ) : CoordinatePlane →L[ℝ] CoordinatePlane :=
  LinearMap.toContinuousLinearMap (normalRescale r)

@[simp] theorem normalRescaleCLM_apply (r : ℝ) (x : CoordinatePlane) :
    normalRescaleCLM r x = normalRescale r x := rfl

def directionScale (r : ℝ) (i : Fin 2) : ℝ := if i = 0 then -r else 1

theorem normalRescale_inv_apply_axis {r : ℝ} (_hr : r ≠ 0) (i : Fin 2) :
    normalRescale r⁻¹ (coordinateAxis i) = directionScale r i • coordinateAxis i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [coordinateAxis, directionScale, normalRescale_apply_zero,
      normalRescale_apply_one]

theorem normalRescale_inv_comp {r : ℝ} (hr : r ≠ 0) (x : CoordinatePlane) :
    normalRescale r⁻¹ (normalRescale r x) = x := by
  funext i
  fin_cases i
  · simp [normalRescale_apply_zero, hr]
  · simp [normalRescale_apply_one]

noncomputable def normalRescaleLinearEquiv (r : ℝ) (hr : r ≠ 0) :
    CoordinatePlane ≃ₗ[ℝ] CoordinatePlane where
  toLinearMap := normalRescale r
  invFun := normalRescale r⁻¹
  left_inv x := by
    funext i
    fin_cases i
    · simp [normalRescale_apply_zero, hr]
    · simp [normalRescale_apply_one]
  right_inv x := by
    funext i
    fin_cases i
    · simp [normalRescale_apply_zero, hr]
    · simp [normalRescale_apply_one]

noncomputable def normalRescaleContinuousLinearEquiv (r : ℝ) (hr : r ≠ 0) :
    CoordinatePlane ≃L[ℝ] CoordinatePlane :=
  (normalRescaleLinearEquiv r hr).toContinuousLinearEquiv

@[simp] theorem normalRescaleContinuousLinearEquiv_apply (r : ℝ) (hr : r ≠ 0)
    (x : CoordinatePlane) : normalRescaleContinuousLinearEquiv r hr x = normalRescale r x := rfl

def pullbackTest (r : ℝ) (φ : CoordinatePlane → ℝ) : CoordinatePlane → ℝ :=
  φ ∘ normalRescaleCLM r⁻¹

theorem contDiff_pullbackTest {r : ℝ} {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (pullbackTest r φ) := by
  exact hφ.comp (normalRescaleCLM r⁻¹).contDiff

theorem hasCompactSupport_pullbackTest {r : ℝ} (hr : r ≠ 0)
    {φ : CoordinatePlane → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (pullbackTest r φ) := by
  change HasCompactSupport (φ ∘ normalRescaleCLM r⁻¹)
  convert hφc.comp_homeomorph
      (normalRescaleContinuousLinearEquiv r⁻¹ (inv_ne_zero hr)).toHomeomorph using 1
  funext x
  rfl

theorem fderiv_pullbackTest_axis {r : ℝ} (hr : r ≠ 0)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : CoordinatePlane) (i : Fin 2) :
    fderiv ℝ (pullbackTest r φ) x (coordinateAxis i) =
      directionScale r i * fderiv ℝ φ (normalRescale r⁻¹ x) (coordinateAxis i) := by
  have hcomp := fderiv_comp x
    (hφ.differentiable (by simp)).differentiableAt
    (normalRescaleCLM r⁻¹).differentiableAt
  unfold pullbackTest
  rw [hcomp]
  simp only [normalRescaleCLM_apply,
    ContinuousLinearMap.comp_apply, (normalRescaleCLM r⁻¹).fderiv]
  rw [normalRescale_inv_apply_axis hr]
  exact map_smul _ _ _

def boundaryPlane : Set CoordinatePlane := {x | x 0 = 0}

theorem volume_boundaryPlane : (volume : Measure CoordinatePlane) boundaryPlane = 0 := by
  rw [show (volume : Measure CoordinatePlane) = Measure.pi (fun _ : Fin 2 ↦ volume) from volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 0 0

theorem upperHalfPlane_ae_eq_openUpperHalfPlane :
    upperHalfPlane =ᵐ[(volume : Measure CoordinatePlane)] openUpperHalfPlane := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · apply measure_mono_null (t := boundaryPlane) _ volume_boundaryPlane
    intro x hx
    change 0 ≤ x 0 ∧ ¬ 0 < x 0 at hx
    change x 0 = 0
    exact le_antisymm (not_lt.mp hx.2) hx.1
  · have hempty : openUpperHalfPlane \ upperHalfPlane = (∅ : Set CoordinatePlane) := by
      ext x
      change (0 < x 0 ∧ ¬ 0 ≤ x 0) ↔ False
      constructor
      · rintro ⟨hpos, hnot⟩
        exact (hnot hpos.le).elim
      · intro h
        exact h.elim
    rw [hempty, measure_empty]

theorem restrict_openUpperHalfPlane_eq_upperHalfPlane :
    (volume : Measure CoordinatePlane).restrict openUpperHalfPlane =
      volume.restrict upperHalfPlane := by
  exact Measure.restrict_congr_set upperHalfPlane_ae_eq_openUpperHalfPlane.symm

/-- Change variables from the lower half-plane to the upper half-plane.  The scalar `r` is the
actual inverse-determinant factor, not a separately assumed comparison constant. -/
theorem integral_comp_normalRescale_restrict_openLower {r : ℝ} (hr : 0 < r)
    {F : CoordinatePlane → ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict upperHalfPlane)) :
    ∫ x, F (normalRescale r x) ∂(volume.restrict openLowerHalfPlane) =
      r * ∫ y, F y ∂(volume.restrict upperHalfPlane) := by
  have hFmap : AEStronglyMeasurable F
      (Measure.map (normalRescale r) (volume.restrict openLowerHalfPlane)) := by
    rw [map_normalRescale_restrict_openLower hr,
      restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact hF.smul_measure (ENNReal.ofReal r)
  calc
    ∫ x, F (normalRescale r x) ∂(volume.restrict openLowerHalfPlane) =
        ∫ y, F y ∂(Measure.map (normalRescale r)
          (volume.restrict openLowerHalfPlane)) := by
      symm
      exact integral_map
        (LinearMap.continuous_of_finiteDimensional (normalRescale r)).aemeasurable hFmap
    _ = ∫ y, F y ∂(ENNReal.ofReal r • volume.restrict upperHalfPlane) := by
      rw [map_normalRescale_restrict_openLower hr,
        restrict_openUpperHalfPlane_eq_upperHalfPlane]
    _ = r * ∫ y, F y ∂(volume.restrict upperHalfPlane) := by
      rw [integral_smul_measure]
      simp [ENNReal.toReal_ofReal hr.le]

def jacobianDirectionScale (r : ℝ) (i : Fin 2) : ℝ := if i = 0 then -1 else r

/-- Change variables in exactly the pairing that occurs in weak differentiation.  A normal
derivative contributes `-1`; a tangential derivative contributes the Jacobian `r`. -/
theorem integral_comp_mul_fderiv_axis_restrict_openLower {r : ℝ} (hr : 0 < r)
    {q φ : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane))
    (hφ : ContDiff ℝ ∞ φ) (_hφc : HasCompactSupport φ) (i : Fin 2) :
    ∫ x, q (normalRescale r x) * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict openLowerHalfPlane) =
      jacobianDirectionScale r i *
        ∫ y, q y * fderiv ℝ (pullbackTest r φ) y (coordinateAxis i)
          ∂(volume.restrict upperHalfPlane) := by
  let dφ : CoordinatePlane → ℝ := fun y ↦
    fderiv ℝ φ (normalRescale r⁻¹ y) (coordinateAxis i)
  have hdφcont : Continuous dφ := by
    exact ((EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous.comp
      (normalRescaleCLM r⁻¹).continuous)
  have hprod : AEStronglyMeasurable (fun y ↦ q y * dφ y)
      (volume.restrict upperHalfPlane) := by
    exact hq.aestronglyMeasurable.mul hdφcont.aestronglyMeasurable
  have hfun : (fun x ↦ q (normalRescale r x) * fderiv ℝ φ x (coordinateAxis i)) =
      (fun y ↦ q y * dφ y) ∘ normalRescale r := by
    funext x
    simp only [Function.comp_apply, dφ, normalRescale_inv_comp hr.ne']
  rw [hfun]
  change (∫ x, (fun y ↦ q y * dφ y) (normalRescale r x)
      ∂(volume.restrict openLowerHalfPlane)) = _
  rw [integral_comp_normalRescale_restrict_openLower hr hprod]
  calc
    r * ∫ y, q y * dφ y ∂(volume.restrict upperHalfPlane) =
        ∫ y, r * (q y * dφ y) ∂(volume.restrict upperHalfPlane) := by
      rw [integral_const_mul]
    _ = ∫ y, jacobianDirectionScale r i *
          (q y * fderiv ℝ (pullbackTest r φ) y (coordinateAxis i))
          ∂(volume.restrict upperHalfPlane) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hpull := fderiv_pullbackTest_axis hr.ne' hφ y i
      fin_cases i
      · norm_num [jacobianDirectionScale, directionScale, dφ] at hpull ⊢
        rw [hpull]
        ring
      · norm_num [jacobianDirectionScale, directionScale, dφ] at hpull ⊢
        rw [hpull]
        exact Or.inl (Or.inl rfl)
    _ = jacobianDirectionScale r i *
        ∫ y, q y * fderiv ℝ (pullbackTest r φ) y (coordinateAxis i)
          ∂(volume.restrict upperHalfPlane) := by
      rw [integral_const_mul]

theorem integral_comp_mul_restrict_openLower {r : ℝ} (hr : 0 < r)
    {q φ : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane))
    (hφ : Continuous φ) :
    ∫ x, q (normalRescale r x) * φ x ∂(volume.restrict openLowerHalfPlane) =
      r * ∫ y, q y * pullbackTest r φ y ∂(volume.restrict upperHalfPlane) := by
  let pφ : CoordinatePlane → ℝ := fun y ↦ φ (normalRescale r⁻¹ y)
  have hpφcont : Continuous pφ := hφ.comp (normalRescaleCLM r⁻¹).continuous
  have hprod : AEStronglyMeasurable (fun y ↦ q y * pφ y)
      (volume.restrict upperHalfPlane) :=
    hq.aestronglyMeasurable.mul hpφcont.aestronglyMeasurable
  have hfun : (fun x ↦ q (normalRescale r x) * φ x) =
      (fun y ↦ q y * pφ y) ∘ normalRescale r := by
    funext x
    simp only [Function.comp_apply, pφ, normalRescale_inv_comp hr.ne']
  rw [hfun]
  change (∫ x, (fun y ↦ q y * pφ y) (normalRescale r x)
      ∂(volume.restrict openLowerHalfPlane)) = _
  rw [integral_comp_normalRescale_restrict_openLower hr hprod]
  rfl

def boundaryPoint (t : ℝ) : CoordinatePlane := fun i ↦ if i = 0 then 0 else t

def boundaryPairing (trace : ℝ → ℝ) (φ : CoordinatePlane → ℝ) : ℝ :=
  ∫ t, trace t * φ (boundaryPoint t)

@[simp] theorem normalRescale_boundaryPoint (r t : ℝ) :
    normalRescale r (boundaryPoint t) = boundaryPoint t := by
  funext i
  fin_cases i <;> simp [boundaryPoint, normalRescale_apply_zero, normalRescale_apply_one]

theorem boundaryPairing_pullbackTest (r : ℝ) (trace : ℝ → ℝ)
    (φ : CoordinatePlane → ℝ) :
    boundaryPairing trace (pullbackTest r φ) = boundaryPairing trace φ := by
  apply integral_congr_ae
  exact .of_forall fun t ↦ by
    simp [pullbackTest]

/-- Concrete upper-half-plane W22 Green carrier.  Unlike an assumed weak extension, its premises
are the two one-sided integration-by-parts identities with explicit one-dimensional traces. -/
structure UpperGreenW22Data (f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) where
  valueTrace : ℝ → ℝ
  firstTrace : Fin 2 → ℝ → ℝ
  value_memLp : MemLp f 2 (volume.restrict upperHalfPlane)
  first_memLp : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane)
  second_memLp : ∀ i j, MemLp (h i j) 2 (volume.restrict upperHalfPlane)
  valueTrace_memLp : MemLp valueTrace 2 (volume : Measure ℝ)
  firstTrace_memLp : ∀ i, MemLp (firstTrace i) 2 (volume : Measure ℝ)
  firstGreen : ∀ (i : Fin 2) (φ : CoordinatePlane → ℝ), ContDiff ℝ ∞ φ →
    HasCompactSupport φ →
    ∫ x, f x * fderiv ℝ φ x (coordinateAxis i) ∂(volume.restrict upperHalfPlane) =
      -(if i = 0 then boundaryPairing valueTrace φ else 0) -
        ∫ x, g i x * φ x ∂(volume.restrict upperHalfPlane)
  secondGreen : ∀ (i j : Fin 2) (φ : CoordinatePlane → ℝ), ContDiff ℝ ∞ φ →
    HasCompactSupport φ →
    ∫ x, g i x * fderiv ℝ φ x (coordinateAxis j) ∂(volume.restrict upperHalfPlane) =
      -(if j = 0 then boundaryPairing (firstTrace i) φ else 0) -
        ∫ x, h i j x * φ x ∂(volume.restrict upperHalfPlane)

def reflectionCoefficientTotal (order : ℕ) : ℝ :=
  6 * (-1 : ℝ) ^ order - 32 * (-(2 : ℝ)⁻¹) ^ order +
    27 * (-(3 : ℝ)⁻¹) ^ order

theorem integral_reflectedLowerJet_mul_fderiv_axis (order : ℕ)
    {q φ : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane))
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (i : Fin 2) :
    ∫ x, reflectedLowerJet order q x * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict openLowerHalfPlane) =
      (6 * (-1 : ℝ) ^ order) *
          ∫ x, q (normalRescale 1 x) * fderiv ℝ φ x (coordinateAxis i)
            ∂(volume.restrict openLowerHalfPlane) -
      (32 * (-(2 : ℝ)⁻¹) ^ order) *
          ∫ x, q (normalRescale 2 x) * fderiv ℝ φ x (coordinateAxis i)
            ∂(volume.restrict openLowerHalfPlane) +
      (27 * (-(3 : ℝ)⁻¹) ^ order) *
          ∫ x, q (normalRescale 3 x) * fderiv ℝ φ x (coordinateAxis i)
            ∂(volume.restrict openLowerHalfPlane) := by
  let dφ := fun x ↦ fderiv ℝ φ x (coordinateAxis i)
  let F1 := fun x ↦ (6 * (-1 : ℝ) ^ order) * (q (normalRescale 1 x) * dφ x)
  let F2 := fun x ↦ (32 * (-(2 : ℝ)⁻¹) ^ order) * (q (normalRescale 2 x) * dφ x)
  let F3 := fun x ↦ (27 * (-(3 : ℝ)⁻¹) ^ order) * (q (normalRescale 3 x) * dφ x)
  have hdcont : Continuous dφ :=
    (EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous
  have hdcs : HasCompactSupport dφ :=
    EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i)
  have hdmem : MemLp dφ 2 (volume.restrict openLowerHalfPlane) :=
    (hdcont.memLp_of_hasCompactSupport hdcs).restrict _
  have h1 := memLp_comp_normalRescale_restrict_openLower one_pos hq
  have h2 := memLp_comp_normalRescale_restrict_openLower (by norm_num : (0 : ℝ) < 2) hq
  have h3 := memLp_comp_normalRescale_restrict_openLower (by norm_num : (0 : ℝ) < 3) hq
  have hi1 : Integrable F1 (volume.restrict openLowerHalfPlane) := by
    exact (h1.integrable_mul hdmem).const_mul _
  have hi2 : Integrable F2 (volume.restrict openLowerHalfPlane) := by
    exact (h2.integrable_mul hdmem).const_mul _
  have hi3 : Integrable F3 (volume.restrict openLowerHalfPlane) := by
    exact (h3.integrable_mul hdmem).const_mul _
  calc
    ∫ x, reflectedLowerJet order q x * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict openLowerHalfPlane) =
        ∫ x, F1 x - F2 x + F3 x ∂(volume.restrict openLowerHalfPlane) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [reflectedLowerJet, F1, F2, F3, dφ]
      ring
    _ = (∫ x, F1 x ∂(volume.restrict openLowerHalfPlane)) -
          (∫ x, F2 x ∂(volume.restrict openLowerHalfPlane)) +
          ∫ x, F3 x ∂(volume.restrict openLowerHalfPlane) := by
      calc
        _ = (∫ x, F1 x - F2 x ∂(volume.restrict openLowerHalfPlane)) +
            ∫ x, F3 x ∂(volume.restrict openLowerHalfPlane) := by
          simpa only [Pi.sub_apply] using integral_add (hi1.sub hi2) hi3
        _ = _ := by rw [integral_sub hi1 hi2]
    _ = _ := by
      simp only [F1, F2, F3, dφ, integral_const_mul]

theorem integral_reflectedLowerJet_mul (order : ℕ)
    {q φ : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane))
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∫ x, reflectedLowerJet order q x * φ x ∂(volume.restrict openLowerHalfPlane) =
      (6 * (-1 : ℝ) ^ order) *
          ∫ x, q (normalRescale 1 x) * φ x ∂(volume.restrict openLowerHalfPlane) -
      (32 * (-(2 : ℝ)⁻¹) ^ order) *
          ∫ x, q (normalRescale 2 x) * φ x ∂(volume.restrict openLowerHalfPlane) +
      (27 * (-(3 : ℝ)⁻¹) ^ order) *
          ∫ x, q (normalRescale 3 x) * φ x ∂(volume.restrict openLowerHalfPlane) := by
  let F1 := fun x ↦ (6 * (-1 : ℝ) ^ order) * (q (normalRescale 1 x) * φ x)
  let F2 := fun x ↦ (32 * (-(2 : ℝ)⁻¹) ^ order) * (q (normalRescale 2 x) * φ x)
  let F3 := fun x ↦ (27 * (-(3 : ℝ)⁻¹) ^ order) * (q (normalRescale 3 x) * φ x)
  have hφmem : MemLp φ 2 (volume.restrict openLowerHalfPlane) :=
    (hφ.memLp_of_hasCompactSupport hφc).restrict _
  have h1 := memLp_comp_normalRescale_restrict_openLower one_pos hq
  have h2 := memLp_comp_normalRescale_restrict_openLower (by norm_num : (0 : ℝ) < 2) hq
  have h3 := memLp_comp_normalRescale_restrict_openLower (by norm_num : (0 : ℝ) < 3) hq
  have hi1 : Integrable F1 (volume.restrict openLowerHalfPlane) := by
    exact (h1.integrable_mul hφmem).const_mul _
  have hi2 : Integrable F2 (volume.restrict openLowerHalfPlane) := by
    exact (h2.integrable_mul hφmem).const_mul _
  have hi3 : Integrable F3 (volume.restrict openLowerHalfPlane) := by
    exact (h3.integrable_mul hφmem).const_mul _
  calc
    ∫ x, reflectedLowerJet order q x * φ x ∂(volume.restrict openLowerHalfPlane) =
        ∫ x, F1 x - F2 x + F3 x ∂(volume.restrict openLowerHalfPlane) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [reflectedLowerJet, F1, F2, F3]
      ring
    _ = (∫ x, F1 x ∂(volume.restrict openLowerHalfPlane)) -
          (∫ x, F2 x ∂(volume.restrict openLowerHalfPlane)) +
          ∫ x, F3 x ∂(volume.restrict openLowerHalfPlane) := by
      calc
        _ = (∫ x, F1 x - F2 x ∂(volume.restrict openLowerHalfPlane)) +
            ∫ x, F3 x ∂(volume.restrict openLowerHalfPlane) := by
          simpa only [Pi.sub_apply] using integral_add (hi1.sub hi2) hi3
        _ = _ := by rw [integral_sub hi1 hi2]
    _ = _ := by
      simp only [F1, F2, F3, integral_const_mul]

/-! ## Seam closure: the global weak first- and second-derivative identities

The three preceding blocks give, on the lower half-plane, the reflected value/derivative pairing
as an explicit linear combination of three rescaled upper-half-plane pairings, and, on the upper
half-plane, the two genuine Green identities carried by `UpperGreenW22Data`.  Here they are joined.
Substituting the Green identities into every rescaled pairing (steps 1), the boundary traces enter
each of the three branches with the reflection coefficients of the appropriate order; those sum to
`1` (orders `0` and `1`), so they cancel exactly against the single seam trace produced by the
upper Green identity (step 2).  Splitting the whole-plane volume integral into the two half-planes
(step 3) then turns the two cancellations into the two global weak identities:

* `UpperGreenW22Data.global_weak_first_lineDeriv`: `extendFirstJet g i` is the whole-plane weak
  `coordinateAxis i`-derivative of `extendValueJet f`;
* `UpperGreenW22Data.global_weak_second_lineDeriv`: `extendSecondJet h i j` is the whole-plane weak
  `coordinateAxis j`-derivative of `extendFirstJet g i`.

Both are stated with `SteklovLean.WeakDeriv.HasWeakLineDerivAt` on raw `volume`, with **no** boundary
term: the reflection cancellation is what removes it.  These are the value→first and first→second
weak links only; the remaining analytic bridge (graph-`L²` closure, curved-collar transport,
inverse-Gram comparison, smooth-core density, Fourier-carrier identification) is deliberately not
attempted here. -/

/-- On the open lower half-plane a jet extension agrees with its reflected lower branch. -/
theorem reflectedJetExtension_of_mem_lower (order : ℕ) (q : CoordinatePlane → ℝ)
    {x : CoordinatePlane} (hx : x ∈ openLowerHalfPlane) :
    reflectedJetExtension order q x = reflectedLowerJet order q x := by
  have hxnn : ¬ (0 ≤ x 0) := not_le.mpr hx
  simp [reflectedJetExtension, hxnn]

theorem extendValueJet_eq_on_lower (f : CoordinatePlane → ℝ) {x : CoordinatePlane}
    (hx : x ∈ openLowerHalfPlane) : extendValueJet f x = reflectedLowerJet 0 f x :=
  reflectedJetExtension_of_mem_lower 0 f hx

theorem extendFirstJet_eq_on_lower (g : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ openLowerHalfPlane) :
    extendFirstJet g i x = reflectedLowerJet (normalMultiplicity₁ i) (g i) x :=
  reflectedJetExtension_of_mem_lower _ _ hx

theorem extendSecondJet_eq_on_lower (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (i j : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ openLowerHalfPlane) :
    extendSecondJet h i j x = reflectedLowerJet (normalMultiplicity₂ i j) (h i j) x :=
  reflectedJetExtension_of_mem_lower _ _ hx

/-- Split a whole-plane volume integral into its upper- and open-lower-half-plane parts.  The two
sets partition the plane (their common boundary is `volume`-null but here they already tile it up
to the closed/open convention), so no measure is lost. -/
theorem integral_split_upper_lower {F : CoordinatePlane → ℝ}
    (hF : Integrable F (volume : Measure CoordinatePlane)) :
    ∫ x, F x ∂(volume : Measure CoordinatePlane) =
      ∫ x, F x ∂(volume.restrict upperHalfPlane) +
        ∫ x, F x ∂(volume.restrict openLowerHalfPlane) := by
  have hcompl : upperHalfPlaneᶜ = openLowerHalfPlane := by
    ext x
    simp [upperHalfPlane, openLowerHalfPlane]
  rw [← integral_add_compl measurableSet_upperHalfPlane hF, hcompl]

/-- Substitute the first Green identity into one rescaled lower pairing.  Transporting the lower
`coordinateAxis i`-pairing to the upper half-plane (with its genuine Jacobian
`jacobianDirectionScale r i`) and then applying `firstGreen` to the pulled-back test replaces it by
the seam value trace and the interior `g i`-pairing; the trace factor `boundaryPairing` is invariant
under the pullback. -/
theorem lower_value_deriv_green {f : CoordinatePlane → ℝ}
    {g : Fin 2 → CoordinatePlane → ℝ} {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : UpperGreenW22Data f g hh) {r : ℝ} (hr : 0 < r) (i : Fin 2)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, f (normalRescale r x) * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict openLowerHalfPlane) =
      jacobianDirectionScale r i *
        (-(if i = 0 then boundaryPairing data.valueTrace φ else 0)
          - ∫ y, g i y * pullbackTest r φ y ∂(volume.restrict upperHalfPlane)) := by
  rw [integral_comp_mul_fderiv_axis_restrict_openLower hr data.value_memLp hφ hφc i,
    data.firstGreen i (pullbackTest r φ) (contDiff_pullbackTest hφ)
      (hasCompactSupport_pullbackTest hr.ne' hφc),
    boundaryPairing_pullbackTest]

/-- Substitute the second Green identity into one rescaled lower pairing of the first jet `g i`. -/
theorem lower_first_deriv_green {f : CoordinatePlane → ℝ}
    {g : Fin 2 → CoordinatePlane → ℝ} {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : UpperGreenW22Data f g hh) {r : ℝ} (hr : 0 < r) (i j : Fin 2)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, g i (normalRescale r x) * fderiv ℝ φ x (coordinateAxis j)
        ∂(volume.restrict openLowerHalfPlane) =
      jacobianDirectionScale r j *
        (-(if j = 0 then boundaryPairing (data.firstTrace i) φ else 0)
          - ∫ y, hh i j y * pullbackTest r φ y ∂(volume.restrict upperHalfPlane)) := by
  rw [integral_comp_mul_fderiv_axis_restrict_openLower hr (data.first_memLp i) hφ hφc j,
    data.secondGreen i j (pullbackTest r φ) (contDiff_pullbackTest hφ)
      (hasCompactSupport_pullbackTest hr.ne' hφc),
    boundaryPairing_pullbackTest]

/-- **Step 3, first derivative.**  The reflected value extension has, on the whole plane and against
every smooth compactly supported test, the reflected first-jet extension as its weak
`coordinateAxis i`-derivative.  There is no boundary term: the value seam trace produced by the
upper Green identity is cancelled by the order-`0` reflection-coefficient sum in the normal branch,
and the tangential branch never produces one. -/
theorem UpperGreenW22Data.global_weak_first_lineDeriv
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : UpperGreenW22Data f g hh) (i : Fin 2) :
    HasWeakLineDerivAt (volume : Measure CoordinatePlane)
      (extendValueJet f) (extendFirstJet g i) (coordinateAxis i) := by
  intro φ hφ hφc
  have hdcont : Continuous (fun x ↦ fderiv ℝ φ x (coordinateAxis i)) :=
    (EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous
  have hdcs : HasCompactSupport (fun x ↦ fderiv ℝ φ x (coordinateAxis i)) :=
    EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i)
  have hdmem : MemLp (fun x ↦ fderiv ℝ φ x (coordinateAxis i)) 2
      (volume : Measure CoordinatePlane) :=
    hdcont.memLp_of_hasCompactSupport hdcs
  have hφmem : MemLp φ 2 (volume : Measure CoordinatePlane) :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hintLHS : Integrable
      (fun x ↦ extendValueJet f x * fderiv ℝ φ x (coordinateAxis i))
      (volume : Measure CoordinatePlane) :=
    (memLp_reflectedJetExtension 0 data.value_memLp).integrable_mul hdmem
  have hintRHS : Integrable
      (fun x ↦ extendFirstJet g i x * φ x) (volume : Measure CoordinatePlane) :=
    (memLp_reflectedJetExtension (normalMultiplicity₁ i) (data.first_memLp i)).integrable_mul hφmem
  have hUpperL_congr :
      ∫ x, extendValueJet f x * fderiv ℝ φ x (coordinateAxis i) ∂(volume.restrict upperHalfPlane)
        = ∫ x, f x * fderiv ℝ φ x (coordinateAxis i) ∂(volume.restrict upperHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [extendValueJet_eq_on_upper f hx]
  have hLowerL_congr :
      ∫ x, extendValueJet f x * fderiv ℝ φ x (coordinateAxis i)
          ∂(volume.restrict openLowerHalfPlane)
        = ∫ x, reflectedLowerJet 0 f x * fderiv ℝ φ x (coordinateAxis i)
            ∂(volume.restrict openLowerHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [extendValueJet_eq_on_lower f hx]
  have hUpperR_congr :
      ∫ x, extendFirstJet g i x * φ x ∂(volume.restrict upperHalfPlane)
        = ∫ x, g i x * φ x ∂(volume.restrict upperHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [extendFirstJet_eq_on_upper g i hx]
  have hLowerR_congr :
      ∫ x, extendFirstJet g i x * φ x ∂(volume.restrict openLowerHalfPlane)
        = ∫ x, reflectedLowerJet (normalMultiplicity₁ i) (g i) x * φ x
            ∂(volume.restrict openLowerHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [extendFirstJet_eq_on_lower g i hx]
  rw [integral_split_upper_lower hintLHS, integral_split_upper_lower hintRHS,
    hUpperL_congr, data.firstGreen i φ hφ hφc, hLowerL_congr,
    integral_reflectedLowerJet_mul_fderiv_axis 0 data.value_memLp hφ hφc i,
    lower_value_deriv_green data one_pos i hφ hφc,
    lower_value_deriv_green data (by norm_num : (0 : ℝ) < 2) i hφ hφc,
    lower_value_deriv_green data (by norm_num : (0 : ℝ) < 3) i hφ hφc,
    hUpperR_congr, hLowerR_congr,
    integral_reflectedLowerJet_mul (normalMultiplicity₁ i) (data.first_memLp i)
      hφ.continuous hφc,
    integral_comp_mul_restrict_openLower one_pos (data.first_memLp i) hφ.continuous,
    integral_comp_mul_restrict_openLower (by norm_num : (0 : ℝ) < 2) (data.first_memLp i)
      hφ.continuous,
    integral_comp_mul_restrict_openLower (by norm_num : (0 : ℝ) < 3) (data.first_memLp i)
      hφ.continuous]
  fin_cases i <;>
    simp only [normalMultiplicity₁, jacobianDirectionScale] <;>
    norm_num [Fin.ext_iff] <;> ring

/-- **Step 3, second derivative.**  The reflected first-jet extension has, on the whole plane, the
reflected second-jet extension as its weak `coordinateAxis j`-derivative.  Here the normal branch
`j = 0` produces the first-jet seam trace `firstTrace i`; it is cancelled by the reflection
coefficients of order `normalMultiplicity₁ i` (which is `0` or `1`), both of which sum to `1`. -/
theorem UpperGreenW22Data.global_weak_second_lineDeriv
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : UpperGreenW22Data f g hh) (i j : Fin 2) :
    HasWeakLineDerivAt (volume : Measure CoordinatePlane)
      (extendFirstJet g i) (extendSecondJet hh i j) (coordinateAxis j) := by
  intro φ hφ hφc
  have hdcont : Continuous (fun x ↦ fderiv ℝ φ x (coordinateAxis j)) :=
    (EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis j)).continuous
  have hdcs : HasCompactSupport (fun x ↦ fderiv ℝ φ x (coordinateAxis j)) :=
    EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis j)
  have hdmem : MemLp (fun x ↦ fderiv ℝ φ x (coordinateAxis j)) 2
      (volume : Measure CoordinatePlane) :=
    hdcont.memLp_of_hasCompactSupport hdcs
  have hφmem : MemLp φ 2 (volume : Measure CoordinatePlane) :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hintLHS : Integrable
      (fun x ↦ extendFirstJet g i x * fderiv ℝ φ x (coordinateAxis j))
      (volume : Measure CoordinatePlane) :=
    (memLp_reflectedJetExtension (normalMultiplicity₁ i) (data.first_memLp i)).integrable_mul hdmem
  have hintRHS : Integrable
      (fun x ↦ extendSecondJet hh i j x * φ x) (volume : Measure CoordinatePlane) :=
    (memLp_reflectedJetExtension (normalMultiplicity₂ i j)
      (data.second_memLp i j)).integrable_mul hφmem
  have hUpperL_congr :
      ∫ x, extendFirstJet g i x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict upperHalfPlane)
        = ∫ x, g i x * fderiv ℝ φ x (coordinateAxis j) ∂(volume.restrict upperHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [extendFirstJet_eq_on_upper g i hx]
  have hLowerL_congr :
      ∫ x, extendFirstJet g i x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict openLowerHalfPlane)
        = ∫ x, reflectedLowerJet (normalMultiplicity₁ i) (g i) x
            * fderiv ℝ φ x (coordinateAxis j) ∂(volume.restrict openLowerHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [extendFirstJet_eq_on_lower g i hx]
  have hUpperR_congr :
      ∫ x, extendSecondJet hh i j x * φ x ∂(volume.restrict upperHalfPlane)
        = ∫ x, hh i j x * φ x ∂(volume.restrict upperHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [extendSecondJet_eq_on_upper hh i j hx]
  have hLowerR_congr :
      ∫ x, extendSecondJet hh i j x * φ x ∂(volume.restrict openLowerHalfPlane)
        = ∫ x, reflectedLowerJet (normalMultiplicity₂ i j) (hh i j) x * φ x
            ∂(volume.restrict openLowerHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [extendSecondJet_eq_on_lower hh i j hx]
  rw [integral_split_upper_lower hintLHS, integral_split_upper_lower hintRHS,
    hUpperL_congr, data.secondGreen i j φ hφ hφc, hLowerL_congr,
    integral_reflectedLowerJet_mul_fderiv_axis (normalMultiplicity₁ i) (data.first_memLp i)
      hφ hφc j,
    lower_first_deriv_green data one_pos i j hφ hφc,
    lower_first_deriv_green data (by norm_num : (0 : ℝ) < 2) i j hφ hφc,
    lower_first_deriv_green data (by norm_num : (0 : ℝ) < 3) i j hφ hφc,
    hUpperR_congr, hLowerR_congr,
    integral_reflectedLowerJet_mul (normalMultiplicity₂ i j) (data.second_memLp i j)
      hφ.continuous hφc,
    integral_comp_mul_restrict_openLower one_pos (data.second_memLp i j) hφ.continuous,
    integral_comp_mul_restrict_openLower (by norm_num : (0 : ℝ) < 2) (data.second_memLp i j)
      hφ.continuous,
    integral_comp_mul_restrict_openLower (by norm_num : (0 : ℝ) < 3) (data.second_memLp i j)
      hφ.continuous]
  fin_cases i <;> fin_cases j <;>
    simp only [normalMultiplicity₂, normalMultiplicity₁, jacobianDirectionScale] <;>
    norm_num [Fin.ext_iff] <;> ring

/-! ## Step 4: the whole-plane weak `W^{2,2}` graph closure

Steps 1–3 produced the two whole-plane weak-derivative identities with no boundary term.  Together
with the `L²` operator bounds of `HalfSpaceW22Extension`, they bundle into membership in a concrete
flat model of the whole-plane weak `W^{2,2}` graph space, with the graph `L²`-seminorm controlled
by the upper-half data.

This is a datum type, **not** a claim that any fixed space is nonzero: an inhabitant is produced
exactly from an `UpperGreenW22Data` Green carrier (the same hypothesis carried since step 1).  The
carrier is not vacuous — a genuine `C²` upper-half-plane field with its traces satisfies the two
Green formulas — but it is a hypothesis, not constructed here, which is why the trace field stays a
`reduction`.  The graph norm is stated in `ℝ≥0∞`; there is no `.toReal`, so the bound cannot be
satisfied by an infinite value. -/

/-- A whole-plane weak `W^{2,2}` graph datum: a value function together with its whole-plane weak
first and second `coordinateAxis` derivatives, all in `L²(volume)`, and the two weak-derivative
identities linking value → first → second across the whole plane. -/
structure WholePlaneWeakW22 where
  value : CoordinatePlane → ℝ
  first : Fin 2 → CoordinatePlane → ℝ
  second : Fin 2 → Fin 2 → CoordinatePlane → ℝ
  value_memLp : MemLp value 2 (volume : Measure CoordinatePlane)
  first_memLp : ∀ i, MemLp (first i) 2 (volume : Measure CoordinatePlane)
  second_memLp : ∀ i j, MemLp (second i j) 2 (volume : Measure CoordinatePlane)
  weak_first : ∀ i, HasWeakLineDerivAt (volume : Measure CoordinatePlane)
    value (first i) (coordinateAxis i)
  weak_second : ∀ i j, HasWeakLineDerivAt (volume : Measure CoordinatePlane)
    (first i) (second i j) (coordinateAxis j)

/-- The whole-plane weak `W^{2,2}` graph `L²`-seminorm: the sum of the `L²(volume)` norms of the
value, the two first jets, and the four ordered second jets.  Kept in `ℝ≥0∞` (no `.toReal`). -/
noncomputable def WholePlaneWeakW22.graphNorm (u : WholePlaneWeakW22) : ℝ≥0∞ :=
  eLpNorm u.value 2 volume +
    (∑ i, eLpNorm (u.first i) 2 volume) +
    ∑ i, ∑ j, eLpNorm (u.second i j) 2 volume

/-- Every jet-extension operator constant is finite, so the graph-norm control below is a genuine
bound and not the trivial `≤ ⊤`. -/
theorem reflectedJetL2Constant_ne_top (order : ℕ) :
    reflectedJetL2Constant order ≠ ⊤ := by
  have hmul : ∀ (c n : ℝ),
      ‖c‖ₑ * (ENNReal.ofReal n ^ (1 / (2 : ℝ≥0∞)).toReal) ≠ ⊤ := by
    intro c n
    exact ENNReal.mul_ne_top enorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  simp only [reflectedJetL2Constant, reflectedLowerJetL2Constant]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ?_⟩
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hmul _ _, hmul _ _⟩, hmul _ _⟩

/-- **Step 4.**  The reflected extension of an upper-half Green carrier is a whole-plane weak
`W^{2,2}` graph datum: the reflected value, first and second jets, their whole-plane `L²`
membership, and the two whole-plane weak-derivative identities of steps 1–3. -/
noncomputable def UpperGreenW22Data.toWholePlaneWeakW22
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : UpperGreenW22Data f g hh) : WholePlaneWeakW22 where
  value := extendValueJet f
  first := extendFirstJet g
  second := extendSecondJet hh
  value_memLp := memLp_reflectedJetExtension 0 data.value_memLp
  first_memLp := fun i => memLp_reflectedJetExtension _ (data.first_memLp i)
  second_memLp := fun i j => memLp_reflectedJetExtension _ (data.second_memLp i j)
  weak_first := data.global_weak_first_lineDeriv
  weak_second := data.global_weak_second_lineDeriv

/-- **Step 4, norm control.**  The whole-plane weak `W^{2,2}` graph norm of the reflected extension
is bounded, term by term with the explicit finite Jacobian constants of the reflection, by the
upper-half `L²` norms of the value, first and second jets.  There is no boundary term and no
`.toReal`: the seam trace was already cancelled in steps 1–3, and the constants are finite by
`reflectedJetL2Constant_ne_top`. -/
theorem UpperGreenW22Data.graphNorm_toWholePlaneWeakW22_le
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : UpperGreenW22Data f g hh) :
    data.toWholePlaneWeakW22.graphNorm ≤
      reflectedJetL2Constant 0 * eLpNorm f 2 (volume.restrict upperHalfPlane) +
        (∑ i, reflectedJetL2Constant (normalMultiplicity₁ i) *
          eLpNorm (g i) 2 (volume.restrict upperHalfPlane)) +
        ∑ i, ∑ j, reflectedJetL2Constant (normalMultiplicity₂ i j) *
          eLpNorm (hh i j) 2 (volume.restrict upperHalfPlane) := by
  have hval : data.toWholePlaneWeakW22.graphNorm =
      eLpNorm (extendValueJet f) 2 volume +
        (∑ i, eLpNorm (extendFirstJet g i) 2 volume) +
        ∑ i, ∑ j, eLpNorm (extendSecondJet hh i j) 2 volume := rfl
  rw [hval]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact eLpNorm_reflectedJetExtension_le 0 data.value_memLp
  · refine Finset.sum_le_sum fun i _ => ?_
    exact eLpNorm_reflectedJetExtension_le (normalMultiplicity₁ i) (data.first_memLp i)
  · refine Finset.sum_le_sum fun i _ => ?_
    refine Finset.sum_le_sum fun j _ => ?_
    exact eLpNorm_reflectedJetExtension_le (normalMultiplicity₂ i j) (data.second_memLp i j)

end SteklovLean.HalfSpaceW22SeamClosure

section AxiomCheck
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.volume_boundaryPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.volume_boundaryPlane
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.integral_comp_normalRescale_restrict_openLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.integral_comp_normalRescale_restrict_openLower
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.integral_comp_mul_fderiv_axis_restrict_openLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.integral_comp_mul_fderiv_axis_restrict_openLower
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.boundaryPairing_pullbackTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.boundaryPairing_pullbackTest
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.integral_reflectedLowerJet_mul_fderiv_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.integral_reflectedLowerJet_mul_fderiv_axis
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.integral_reflectedLowerJet_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.integral_reflectedLowerJet_mul
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.reflectedJetExtension_of_mem_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.reflectedJetExtension_of_mem_lower
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.extendValueJet_eq_on_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.extendValueJet_eq_on_lower
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.extendFirstJet_eq_on_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.extendFirstJet_eq_on_lower
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.extendSecondJet_eq_on_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.extendSecondJet_eq_on_lower
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.integral_split_upper_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.integral_split_upper_lower
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.lower_value_deriv_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.lower_value_deriv_green
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.lower_first_deriv_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.lower_first_deriv_green
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.UpperGreenW22Data.global_weak_first_lineDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.UpperGreenW22Data.global_weak_first_lineDeriv
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.UpperGreenW22Data.global_weak_second_lineDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.UpperGreenW22Data.global_weak_second_lineDeriv
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.reflectedJetL2Constant_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.reflectedJetL2Constant_ne_top
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.UpperGreenW22Data.toWholePlaneWeakW22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.UpperGreenW22Data.toWholePlaneWeakW22
/-- info: 'SteklovLean.HalfSpaceW22SeamClosure.UpperGreenW22Data.graphNorm_toWholePlaneWeakW22_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22SeamClosure.UpperGreenW22Data.graphNorm_toWholePlaneWeakW22_le
end AxiomCheck
