module

public import SteklovLean.HalfSpaceSmoothGreenWitness
public import SteklovLean.HalfSpaceRellichStress

@[expose] public section

/-!
# Gauss--Green on the product model of the upper half plane

The established half-space Gauss--Green theorem is stated on the coordinate
space `Fin 2 → ℝ`, while the geometric flux and Rellich identities use
`ℝ × ℝ`.  This file transports the theorem through the measure-preserving
continuous linear equivalence `HalfSpaceSmoothGreenWitness.cle`.
-/

noncomputable section

open MeasureTheory Set Module Function
open scoped ContDiff

namespace SteklovLean.HalfSpaceProductGreen

open HalfSpaceW22Extension
open HalfSpaceW22SeamClosure
open HalfSpaceSmoothGreenWitness
open PlanarFluxReflection
open HalfSpaceRellichStress

local notation "b" => Basis.finTwoProd ℝ

/-- The product upper half plane `[0,∞) × ℝ`. -/
def productUpperHalfPlane : Set Plane := Ici 0 ×ˢ (univ : Set ℝ)

def productOpenUpperHalfPlane : Set Plane := Ioi 0 ×ˢ (univ : Set ℝ)

def productBoundaryPlane : Set Plane := {z | z.1 = 0}

theorem volume_productBoundaryPlane : (volume : Measure Plane) productBoundaryPlane = 0 := by
  have h := measurePreserving_cle.measure_preimage
    (show NullMeasurableSet productBoundaryPlane (volume : Measure Plane) by
      exact (measurableSet_eq_fun measurable_fst measurable_const).nullMeasurableSet)
  rw [show cle ⁻¹' productBoundaryPlane = HalfSpaceW22SeamClosure.boundaryPlane by
    ext x
    simp [productBoundaryPlane, HalfSpaceW22SeamClosure.boundaryPlane]] at h
  rw [HalfSpaceW22SeamClosure.volume_boundaryPlane] at h
  exact h.symm

theorem productUpperHalfPlane_ae_eq_open :
    productUpperHalfPlane =ᵐ[(volume : Measure Plane)] productOpenUpperHalfPlane := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · apply measure_mono_null (t := productBoundaryPlane) _ volume_productBoundaryPlane
    intro z hz
    have hz' : 0 ≤ z.1 ∧ ¬0 < z.1 := by
      simpa [productUpperHalfPlane, productOpenUpperHalfPlane] using hz
    exact le_antisymm (not_lt.mp hz'.2) hz'.1
  · have hempty : productOpenUpperHalfPlane \ productUpperHalfPlane = (∅ : Set Plane) := by
      ext z
      constructor
      · intro hz
        have hz' : 0 < z.1 ∧ ¬0 ≤ z.1 := by
          simpa [productOpenUpperHalfPlane, productUpperHalfPlane] using hz
        exact (hz'.2 hz'.1.le).elim
      · intro hz
        exact hz.elim
    rw [hempty, measure_empty]

theorem restrict_productOpenUpperHalfPlane_eq :
    (volume : Measure Plane).restrict productOpenUpperHalfPlane =
      volume.restrict productUpperHalfPlane :=
  Measure.restrict_congr_set productUpperHalfPlane_ae_eq_open.symm

theorem ae_mem_productOpenUpperHalfPlane :
    ∀ᵐ z ∂(volume.restrict productUpperHalfPlane), z ∈ productOpenUpperHalfPlane := by
  rw [← restrict_productOpenUpperHalfPlane_eq]
  exact ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)

@[simp] theorem cle_boundaryPoint (t : ℝ) :
    cle (boundaryPoint t) = ((0 : ℝ), t) := by
  rfl

/-- Directional derivatives commute with the coordinate equivalence from
`Fin 2 → ℝ` to `ℝ × ℝ`. -/
theorem rderiv_comp_cle (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (x : CoordinatePlane) (i : Fin 2) :
    fderiv ℝ (φ ∘ cle) x (coordinateAxis i) = rderiv φ i (cle x) := by
  have hcomp := ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
    cle.hasFDerivAt).fderiv
  rw [hcomp]
  simp only [ContinuousLinearMap.comp_apply, rderiv]
  have haxis : cle (coordinateAxis i) = b i := by
    fin_cases i <;> simp [coordinateAxis, cle, Basis.finTwoProd_zero,
      Basis.finTwoProd_one]
  congr 1

/-- Gauss--Green on the product upper half plane. -/
theorem integral_productUpperHalfPlane_rderiv_axis {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (i : Fin 2) :
    ∫ z, rderiv φ i z ∂(volume.restrict productUpperHalfPlane) =
      -(if i = 0 then ∫ t : ℝ, φ (0, t) else 0) := by
  let ψ : CoordinatePlane → ℝ := φ ∘ cle
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp cle.contDiff
  have hψc : HasCompactSupport ψ :=
    hφc.comp_isClosedEmbedding cle.toHomeomorph.isClosedEmbedding
  have hgreen := integral_upperHalfPlane_fderiv_axis hψ hψc i
  have htransport := integral_upperHalfPlane_eq_prod hψ hψc i
  rw [htransport] at hgreen
  change (∫ z in productUpperHalfPlane,
      fderiv ℝ ψ (cle.symm z) (coordinateAxis i) ∂(volume.prod volume)) = _ at hgreen
  have hpoint (z : Plane) :
      fderiv ℝ ψ (cle.symm z) (coordinateAxis i) = rderiv φ i z := by
    rw [show ψ = φ ∘ cle by rfl, rderiv_comp_cle φ hφ]
    simp
  simp_rw [hpoint] at hgreen
  change (∫ z, rderiv φ i z ∂((volume.prod volume).restrict productUpperHalfPlane)) = _ at hgreen
  rw [← Measure.volume_eq_prod] at hgreen
  simpa [ψ, productUpperHalfPlane, boundaryPoint] using hgreen

/-! ### The sharp `C¹` version needed for geometric coefficients -/

theorem hasCompactSupport_slice_fst {φ : Plane → ℝ} (hφc : HasCompactSupport φ) (x1 : ℝ) :
    HasCompactSupport (fun x0 : ℝ ↦ φ (x0, x1)) := by
  refine HasCompactSupport.intro (K := Prod.fst '' tsupport φ)
    (hφc.image continuous_fst) ?_
  intro x0 hx
  by_contra hne
  exact hx ⟨(x0, x1), subset_tsupport _ (Function.mem_support.mpr hne), rfl⟩

theorem hasCompactSupport_slice_snd {φ : Plane → ℝ} (hφc : HasCompactSupport φ) (x0 : ℝ) :
    HasCompactSupport (fun x1 : ℝ ↦ φ (x0, x1)) := by
  refine HasCompactSupport.intro (K := Prod.snd '' tsupport φ)
    (hφc.image continuous_snd) ?_
  intro x1 hx
  by_contra hne
  exact hx ⟨(x0, x1), subset_tsupport _ (Function.mem_support.mpr hne), rfl⟩

theorem hasDerivAt_slice_fst {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (x0 x1 : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (s, x1)) (rderiv φ 0 (x0, x1)) x0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s, x1)) ((1 : ℝ), (0 : ℝ)) x0 := by
    exact (hasDerivAt_id x0).prodMk (hasDerivAt_const x0 x1)
  have hcomp := ((hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp x0
    hline.hasFDerivAt).hasDerivAt
  change HasDerivAt (φ ∘ fun s : ℝ ↦ (s, x1)) (rderiv φ 0 (x0, x1)) x0
  simpa [rderiv, Basis.finTwoProd_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply] using hcomp

theorem hasDerivAt_slice_snd {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (x0 x1 : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (x0, s)) (rderiv φ 1 (x0, x1)) x1 := by
  have hline : HasDerivAt (fun s : ℝ ↦ (x0, s)) ((0 : ℝ), (1 : ℝ)) x1 := by
    exact (hasDerivAt_const x1 x0).prodMk (hasDerivAt_id x1)
  have hcomp := ((hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp x1
    hline.hasFDerivAt).hasDerivAt
  change HasDerivAt (φ ∘ fun s : ℝ ↦ (x0, s)) (rderiv φ 1 (x0, x1)) x1
  simpa [rderiv, Basis.finTwoProd_one, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply] using hcomp

theorem continuous_rderiv {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin 2) :
    Continuous (rderiv φ i) := by
  exact (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem hasCompactSupport_rderiv {φ : Plane → ℝ} (hφc : HasCompactSupport φ) (i : Fin 2) :
    HasCompactSupport (rderiv φ i) :=
  hφc.fderiv_apply ℝ (b i)

theorem integrable_rderiv {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (i : Fin 2) :
    Integrable (rderiv φ i) :=
  (continuous_rderiv hφ i).integrable_of_hasCompactSupport (hasCompactSupport_rderiv hφc i)

theorem inner_normal_c1 {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (x1 : ℝ) :
    ∫ x0 in Ici (0 : ℝ), rderiv φ 0 (x0, x1) = -φ (0, x1) := by
  have hslice : ContDiff ℝ 1 (fun x0 : ℝ ↦ φ (x0, x1)) := by fun_prop
  have hderiv (x0 : ℝ) : rderiv φ 0 (x0, x1) = deriv (fun s : ℝ ↦ φ (s, x1)) x0 :=
    ((hasDerivAt_slice_fst hφ x0 x1).deriv).symm
  simp_rw [hderiv]
  rw [integral_Ici_eq_integral_Ioi,
    HasCompactSupport.integral_Ioi_deriv_eq hslice (hasCompactSupport_slice_fst hφc x1) 0]

/-- Product-plane Gauss--Green with the optimal `C¹` regularity. -/
theorem integral_productUpperHalfPlane_rderiv_axis_c1 {φ : Plane → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (i : Fin 2) :
    ∫ z, rderiv φ i z ∂(volume.restrict productUpperHalfPlane) =
      -(if i = 0 then ∫ t : ℝ, φ (0, t) else 0) := by
  rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
  fin_cases i
  · change (∫ z, rderiv φ 0 z ∂((volume.prod volume).restrict productUpperHalfPlane)) =
      -∫ t : ℝ, φ (0, t)
    have hint : Integrable (rderiv φ 0) (volume.prod volume) := integrable_rderiv hφ hφc 0
    have hF : Integrable (uncurry (fun x0 x1 : ℝ ↦ rderiv φ 0 (x0, x1)))
        ((volume.restrict (Ici 0)).prod (volume.restrict univ)) := by
      rw [Measure.prod_restrict]
      exact hint.integrableOn
    rw [show productUpperHalfPlane = Ici 0 ×ˢ (univ : Set ℝ) by rfl,
      setIntegral_prod _ hint.integrableOn, integral_integral_swap hF]
    simp only [setIntegral_univ, inner_normal_c1 hφ hφc, integral_neg]
  · have htarget : (∫ z, rderiv φ 1 z
        ∂((volume.prod volume).restrict productUpperHalfPlane)) = 0 := by
      have hint : Integrable (rderiv φ 1) (volume.prod volume) := integrable_rderiv hφ hφc 1
      rw [show productUpperHalfPlane = Ici 0 ×ˢ (univ : Set ℝ) by rfl,
        setIntegral_prod _ hint.integrableOn]
      have hzero (x0 : ℝ) : ∫ x1 in (univ : Set ℝ), rderiv φ 1 (x0, x1) = 0 := by
        rw [setIntegral_univ]
        exact integral_eq_zero_of_hasDerivAt_of_integrable
          (fun x1 ↦ hasDerivAt_slice_snd hφ x0 x1)
          ((continuous_rderiv hφ 1).comp
            (continuous_const.prodMk continuous_id) |>.integrable_of_hasCompactSupport
              (hasCompactSupport_slice_snd (hasCompactSupport_rderiv hφc 1) x0))
          ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (hasCompactSupport_slice_snd hφc x0))
      simp only [hzero, integral_zero]
    simpa using htarget

end SteklovLean.HalfSpaceProductGreen

/-! The transported theorem has no project-specific axioms. -/
/-- info: 'SteklovLean.HalfSpaceProductGreen.integral_productUpperHalfPlane_rderiv_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceProductGreen.integral_productUpperHalfPlane_rderiv_axis

/-- info: 'SteklovLean.HalfSpaceProductGreen.integral_productUpperHalfPlane_rderiv_axis_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceProductGreen.integral_productUpperHalfPlane_rderiv_axis_c1
