module

public import SteklovLean.PlanarRellichIntegral

@[expose] public section

/-! # The exact second-order contribution to the Carleman cross term

Rellich and Green identities cancel the divergence-times-energy terms. Only
first derivatives of the scalar remain on the right, with the actual matrix
and multiplier derivatives. No positivity or absorption estimate is assumed.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace SteklovLean.PlanarCarlemanSecondOrder

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open PlanarZeroExtensionEquation (divergence continuousOn_divergence)
open PlanarDivergenceProduct
open PlanarCarlemanPotential (contDiffOn_energy direction_flux)
open PlanarConjugationAdjoints (energy_mul_left)
open PlanarTransportIntegration
open PlanarRellichStress
open PlanarRellichIntegral

/-- Local continuity and vanishing off a compact scalar support imply
integrability; this discharges all cross-term splitting conditions. -/
theorem integrable_of_scalar_support {U : Set Plane} (hU : IsOpen U)
    {v f : Plane → ℝ} (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U)
    (hf : ContinuousOn f U) (hz : ∀ x ∉ tsupport v, f x = 0) : Integrable f := by
  have hs := tsupport_subset_of_zero hz
  exact EuclideanC1Integration.integrable_of_continuousOn_compactSupport hU hf
    (hvc.of_isClosed_subset (isClosed_tsupport f) hs) (hs.trans hvU)

/-- The divergence-corrected transport cross term for a local variable vector
field. C1 regularity of its divergence is a regularity assumption, not an
integral or cancellation hypothesis. -/
theorem secondOrder_cross_general {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {V : Fin 2 → Plane → ℝ} {v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) (hr : ContDiffOn ℝ 1 (divField V) U)
    (hs : ∀ x ∈ U, (A x).IsSymm) (hv : ContDiff ℝ 2 v)
    (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) (τ : ℝ) :
    2 * (∫ x, divergence A v x * (-2 * τ * direction V v x - τ * divField V x * v x)) =
      2 * τ * ∫ x, 2 * deformation A V v x - coefficientDrift A V v x +
        v x * energy A (divField V) v x := by
  let r := divField V
  let P : Plane → ℝ := fun x ↦ r x * energy A v v x
  let Q : Plane → ℝ := fun x ↦ coefficientDrift A V v x - 2 * deformation A V v x
  let R : Plane → ℝ := fun x ↦ v x * energy A r v x
  let B : Plane → ℝ := fun x ↦ 2 * direction V v x * divergence A v x
  let D : Plane → ℝ := fun x ↦ divergence A v x * (r * v) x
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have he : ContinuousOn (energy A r v) U := by
    have h := continuousOn_direction hU (fun i ↦ (contDiffOn_flux hU hA hv.contDiffOn i).continuousOn) hr
    have heq : direction (flux A v) r = energy A r v := funext fun x ↦ direction_flux A v r x
    rwa [heq] at h
  have hiP : Integrable P := by
    apply integrable_of_scalar_support hU hvc hvU
      (hr.continuousOn.mul (contDiffOn_energy hU hA hv.contDiffOn hv.contDiffOn).continuousOn)
    intro x hx
    simp [energy, fderiv_of_notMem_tsupport ℝ hx]
  have hiQ : Integrable Q := by
    apply integrable_of_scalar_support hU hvc hvU
      ((continuousOn_coefficientDrift hU hA hV hv.contDiffOn).sub
        (continuousOn_const.mul (continuousOn_deformation hU hA hV hv.contDiffOn)))
    intro x hx
    simp [coefficientDrift, deformation, flux, HalfSpaceRellichStress.rderiv,
      fderiv_of_notMem_tsupport ℝ hx]
  have hiR : Integrable R := by
    apply integrable_of_scalar_support hU hvc hvU (hv.continuous.continuousOn.mul he)
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hiB : Integrable B := by
    apply integrable_of_scalar_support hU hvc hvU
      ((continuousOn_const.mul (continuousOn_direction hU (fun i ↦ (hV i).continuousOn)
        hv1.contDiffOn)).mul (continuousOn_divergence hU hA hv.contDiffOn))
    intro x hx
    simp [direction, fderiv_of_notMem_tsupport ℝ hx]
  have hiD : Integrable D := by
    apply integrable_of_scalar_support hU hvc hvU
      ((continuousOn_divergence hU hA hv.contDiffOn).mul (hr.continuousOn.mul hv.continuous.continuousOn))
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hrel : (∫ x, B x) = (∫ x, P x) + ∫ x, Q x := by
    rw [← integral_add hiP hiQ]
    calc
      _ = ∫ x, divField V x * energy A v v x + coefficientDrift A V v x - 2 * deformation A V v x :=
        integral_rellich hU hA hV hs hv hvc hvU
      _ = _ := integral_congr_ae (.of_forall fun x ↦ by dsimp only [P, Q, r]; ring)
  have hrvs : tsupport (r * v) ⊆ tsupport v := tsupport_mul_subset_right
  have hrv : ContDiff ℝ 1 (r * v) := EuclideanC1Integration.contDiff_of_tsupport_subset hU
    (hr.mul hv1.contDiffOn) (hrvs.trans hvU)
  have hrvc : HasCompactSupport (r * v) := hvc.mul_left
  have hgreen := integral_divField_mul_test hU (contDiffOn_flux hU hA hv.contDiffOn)
    hrv hrvc (hrvs.trans hvU)
  have heq (x : Plane) : direction (flux A v) (r * v) x = P x + R x := by
    rw [direction_flux]
    by_cases hx : x ∈ U
    · rw [energy_mul_left A v ((hr.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))
        (hv1.differentiable (by norm_num)).differentiableAt]
    · have hxs : x ∉ tsupport v := fun h ↦ hx (hvU h)
      have hprod : fderiv ℝ (r * v) x = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h ↦ hxs (hrvs h))
      simp [P, R, energy, hprod, fderiv_of_notMem_tsupport ℝ hxs,
        image_eq_zero_of_notMem_tsupport hxs]
  change (∫ x, D x) = -∫ x, direction (flux A v) (r * v) x at hgreen
  simp_rw [heq] at hgreen
  rw [integral_add hiP hiR] at hgreen
  have halg (x : Plane) : divergence A v x * (-2 * τ * direction V v x - τ * divField V x * v x) =
      -τ * (B x + D x) := by
    dsimp only [B, D, r, Pi.mul_apply]
    ring
  simp_rw [halg]
  rw [integral_const_mul, integral_add hiB hiD, hrel, hgreen]
  have hrhs : (∫ x, 2 * deformation A V v x - coefficientDrift A V v x + v x * energy A (divField V) v x) =
      (∫ x, R x) - ∫ x, Q x := by
    rw [← integral_sub hiR hiQ]
    apply integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [R, Q, r]
    ring
  rw [hrhs]
  ring

/-- C2 coefficients and a C3 weight give a C2 physical multiplier field. -/
theorem contDiffOn_flux_two {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hφ : ContDiffOn ℝ 3 φ U) (i : Fin 2) : ContDiffOn ℝ 2 (flux A φ i) U :=
  ContDiffOn.sum fun j _ ↦ (hA i j).mul
    ((hφ.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const)

/-- Exact second-order/transport cross term for the original conjugated
operator. The C1 divergence regularity is now derived, not supplied. -/
theorem secondOrder_cross_term {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hs : ∀ x ∈ U, (A x).IsSymm) (hφ : ContDiffOn ℝ 3 φ U)
    (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) (τ : ℝ) :
    2 * (∫ x, divergence A v x * PlanarExponentialConjugation.transportPart A φ v τ x) =
      2 * τ * ∫ x, 2 * deformation A (flux A φ) v x - coefficientDrift A (flux A φ) v x +
        v x * energy A (divergence A φ) v x := by
  have hV2 := contDiffOn_flux_two hU hA hφ
  have hV1 (i : Fin 2) : ContDiffOn ℝ 1 (flux A φ i) U := (hV2 i).of_le (by norm_num)
  have hr : ContDiffOn ℝ 1 (divField (flux A φ)) U :=
    ContDiffOn.sum fun i _ ↦ ((hV2 i).fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hmain := secondOrder_cross_general hU (fun i j ↦ (hA i j).of_le (by norm_num))
    hV1 hr hs hv hvc hvU τ
  have heq (x : Plane) : divergence A v x * PlanarExponentialConjugation.transportPart A φ v τ x =
      divergence A v x * (-2 * τ * direction (flux A φ) v x - τ * divField (flux A φ) x * v x) := by
    by_cases hx : x ∈ U
    · rw [PlanarExponentialConjugation.transportPart, direction_flux,
        energy_symm A φ v x (hs x hx)]
      rfl
    · have hxs : x ∉ tsupport v := fun h ↦ hx (hvU h)
      simp [PlanarExponentialConjugation.transportPart, direction, energy, flux,
        fderiv_of_notMem_tsupport ℝ hxs, image_eq_zero_of_notMem_tsupport hxs]
  simp_rw [heq]
  exact hmain

/-- The entire mixed term of the literal conjugated operator, with only first
scalar derivatives in the integrands on the right. This is still an identity;
quantitative positivity and absorption are not claimed. -/
theorem full_cross_term {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hs : ∀ x ∈ U, (A x).IsSymm) (hφ : ContDiffOn ℝ 3 φ U)
    (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) (τ : ℝ) :
    2 * (∫ x, PlanarExponentialConjugation.secondOrderPart A φ v τ x *
      PlanarExponentialConjugation.transportPart A φ v τ x) =
      2 * τ * (∫ x, 2 * deformation A (flux A φ) v x - coefficientDrift A (flux A φ) v x +
        v x * energy A (divergence A φ) v x) +
      2 * τ ^ 3 * ∫ x, energy A (energy A φ φ) φ x * v x ^ 2 := by
  have hA1 (i j : Fin 2) : ContDiffOn ℝ 1 (fun x ↦ A x i j) U := (hA i j).of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 φ U := hφ.of_le (by norm_num)
  have hK : ContinuousOn (PlanarExponentialConjugation.transportPart A φ v τ) U :=
    (continuousOn_const.mul (PlanarConjugationAdjoints.continuousOn_energy hU hA1 hφ2 hv.contDiffOn)).sub
      ((continuousOn_const.mul (continuousOn_divergence hU hA1 hφ2)).mul hv.continuous.continuousOn)
  have hiL : Integrable (fun x ↦ divergence A v x *
      PlanarExponentialConjugation.transportPart A φ v τ x) := by
    apply integrable_of_scalar_support hU hvc hvU ((continuousOn_divergence hU hA1 hv.contDiffOn).mul hK)
    intro x hx
    simp [PlanarExponentialConjugation.transportPart, energy, flux,
      fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
  have hiP : Integrable (fun x ↦ (τ ^ 2 * energy A φ φ x * v x) *
      PlanarExponentialConjugation.transportPart A φ v τ x) := by
    apply integrable_of_scalar_support hU hvc hvU
      (((continuousOn_const.mul (contDiffOn_energy hU hA1 hφ2 hφ2).continuousOn).mul
        hv.continuous.continuousOn).mul hK)
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  simp only [PlanarExponentialConjugation.secondOrderPart, add_mul]
  rw [integral_add hiL hiP, mul_add, secondOrder_cross_term hU hA hs hφ hv hvc hvU τ,
    PlanarCarlemanPotential.potential_cross_term hU hA1 hs hφ2 (hv.of_le (by norm_num)) hvc hvU τ]

end SteklovLean.PlanarCarlemanSecondOrder

/-- info: 'SteklovLean.PlanarCarlemanSecondOrder.secondOrder_cross_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarCarlemanSecondOrder.secondOrder_cross_general

/-- info: 'SteklovLean.PlanarCarlemanSecondOrder.secondOrder_cross_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarCarlemanSecondOrder.secondOrder_cross_term

/-- info: 'SteklovLean.PlanarCarlemanSecondOrder.full_cross_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarCarlemanSecondOrder.full_cross_term
