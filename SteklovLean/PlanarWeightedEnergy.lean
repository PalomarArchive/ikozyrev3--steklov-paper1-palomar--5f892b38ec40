module

public import SteklovLean.PlanarCarlemanUnabsorbedEstimate

@[expose] public section

/-! # Weighted energy identity for compact C2 scalar tests

The weight is only locally C1. Its product with the compact scalar glues to a
legitimate C1 test. Every integral condition is derived from that support.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace SteklovLean.PlanarWeightedEnergy

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open PlanarZeroExtensionEquation (divergence continuousOn_divergence)
open PlanarDivergenceProduct
open PlanarConjugationAdjoints (energy_mul_left)
open PlanarTransportIntegration
open PlanarCarlemanSecondOrder (integrable_of_scalar_support)

/-- Integration by parts against w v, without a global regularity assumption
on the weight or matrix. No symmetry or positivity is required for this identity. -/
theorem integral_weighted_energy {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {w v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hw : ContDiffOn ℝ 1 w U) (hv : ContDiff ℝ 2 v)
    (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) :
    (∫ x, w x * energy A v v x) =
      -(∫ x, w x * v x * divergence A v x) - ∫ x, v x * energy A w v x := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have htU : tsupport (w * v) ⊆ U := tsupport_mul_subset_right.trans hvU
  have ht : ContDiff ℝ 1 (w * v) := EuclideanC1Integration.contDiff_of_tsupport_subset hU
    (hw.mul hv1.contDiffOn) htU
  have htc : HasCompactSupport (w * v) := hvc.mul_left
  have hgreen := integral_divField_mul_test hU (contDiffOn_flux hU hA hv.contDiffOn) ht htc htU
  have hE : ContinuousOn (energy A w v) U := by
    have h := continuousOn_direction hU (fun i ↦ (contDiffOn_flux hU hA hv.contDiffOn i).continuousOn) hw
    have heq : direction (flux A v) w = energy A w v :=
      funext fun x ↦ PlanarCarlemanPotential.direction_flux A v w x
    rwa [heq] at h
  have hi1 : Integrable (fun x ↦ w x * energy A v v x) := by
    apply integrable_of_scalar_support hU hvc hvU
      (hw.continuousOn.mul (PlanarCarlemanPotential.contDiffOn_energy hU hA hv.contDiffOn hv.contDiffOn).continuousOn)
    intro x hx
    simp [energy, fderiv_of_notMem_tsupport ℝ hx]
  have hi2 : Integrable (fun x ↦ v x * energy A w v x) := by
    apply integrable_of_scalar_support hU hvc hvU (hv.continuous.continuousOn.mul hE)
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have heq (x : Plane) : direction (flux A v) (w * v) x =
      w x * energy A v v x + v x * energy A w v x := by
    rw [PlanarCarlemanPotential.direction_flux]
    by_cases hx : x ∈ U
    · exact energy_mul_left A v ((hw.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))
        (hv1.differentiable (by norm_num)).differentiableAt
    · have hxs : x ∉ tsupport v := fun h ↦ hx (hvU h)
      have hprod : fderiv ℝ (w * v) x = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h ↦ hxs (tsupport_mul_subset_right h))
      simp [energy, hprod, fderiv_of_notMem_tsupport ℝ hxs, image_eq_zero_of_notMem_tsupport hxs]
  simp_rw [heq] at hgreen
  rw [integral_add hi1 hi2] at hgreen
  have hread : (∫ x, divField (flux A v) x * (w * v) x) =
      ∫ x, w x * v x * divergence A v x := by
    apply integral_congr_ae (.of_forall fun x ↦ ?_)
    change divergence A v x * (w x * v x) = _
    ring
  rw [hread] at hgreen
  linarith

/-- The exponential weight energy is the original energy times its square. -/
theorem energy_exp_phase {ψ : Plane → ℝ} {x : Plane} (hψ : DifferentiableAt ℝ ψ x)
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) :
    energy A (fun y ↦ Real.exp (κ * ψ y)) (fun y ↦ Real.exp (κ * ψ y)) x =
      κ ^ 2 * (Real.exp (κ * ψ x)) ^ 2 * energy A ψ ψ x := by
  simp only [energy, flux, fderiv_exp (hψ.const_mul κ), fderiv_const_mul hψ κ,
    smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- The derivative of the scalar weight in the weighted energy identity. -/
theorem energy_exp_left {ψ : Plane → ℝ} {x : Plane} (hψ : DifferentiableAt ℝ ψ x)
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (v : Plane → ℝ) (κ : ℝ) :
    energy A (fun y ↦ Real.exp (κ * ψ y)) v x =
      κ * Real.exp (κ * ψ x) * energy A ψ v x := by
  simp only [energy, fderiv_exp (hψ.const_mul κ), fderiv_const_mul hψ κ,
    smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- Exact weighted energy in terms of the second-order part S, suitable for
absorbing the gradient error while retaining the parameter dependence. -/
theorem integral_exponential_energy {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) (hv : ContDiff ℝ 2 v)
    (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) (κ τ : ℝ) :
    let φ := fun y ↦ Real.exp (κ * ψ y)
    (∫ x, φ x * energy A v v x) =
      -(∫ x, φ x * v x * PlanarExponentialConjugation.secondOrderPart A φ v τ x) +
        τ ^ 2 * κ ^ 2 * (∫ x, φ x ^ 3 * energy A ψ ψ x * v x ^ 2) -
        κ * (∫ x, φ x * v x * energy A ψ v x) := by
  let φ : Plane → ℝ := fun y ↦ Real.exp (κ * ψ y)
  have hφ : ContDiffOn ℝ 2 φ U := (contDiffOn_const.mul hψ).exp
  have hE := PlanarCarlemanPotential.contDiffOn_energy hU hA hψ hψ
  have hEv := PlanarConjugationAdjoints.continuousOn_energy hU hA hψ hv.contDiffOn
  have hS : ContinuousOn (PlanarExponentialConjugation.secondOrderPart A φ v τ) U :=
    (continuousOn_divergence hU hA hv.contDiffOn).add
      ((continuousOn_const.mul (PlanarCarlemanPotential.contDiffOn_energy hU hA hφ hφ).continuousOn).mul
        hv.continuous.continuousOn)
  have hiS : Integrable (fun x ↦ φ x * v x * PlanarExponentialConjugation.secondOrderPart A φ v τ x) := by
    apply integrable_of_scalar_support hU hvc hvU ((hφ.continuousOn.mul hv.continuous.continuousOn).mul hS)
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hiV : Integrable (fun x ↦ φ x ^ 3 * energy A ψ ψ x * v x ^ 2) := by
    apply integrable_of_scalar_support hU hvc hvU
      (((hφ.continuousOn.pow 3).mul hE.continuousOn).mul (hv.continuous.continuousOn.pow 2))
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hread (x : Plane) : φ x * v x * divergence A v x =
      φ x * v x * PlanarExponentialConjugation.secondOrderPart A φ v τ x -
        (τ ^ 2 * κ ^ 2) * (φ x ^ 3 * energy A ψ ψ x * v x ^ 2) := by
    by_cases hx : x ∈ U
    · have hd := (hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
      rw [PlanarExponentialConjugation.secondOrderPart, energy_exp_phase hd A κ]
      dsimp only [φ]
      ring
    · have hz := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hvU h))
      simp [hz]
  have hweight (x : Plane) : v x * energy A φ v x = κ * (φ x * v x * energy A ψ v x) := by
    by_cases hx : x ∈ U
    · rw [energy_exp_left ((hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)) A v κ]
      dsimp only [φ]
      ring
    · simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hvU h))]
  have h := integral_weighted_energy hU hA (hφ.of_le (by norm_num)) hv hvc hvU
  simp_rw [hread, hweight] at h
  rw [integral_sub hiS (hiV.const_mul (τ ^ 2 * κ ^ 2)), integral_const_mul, integral_const_mul] at h
  change (∫ x, φ x * energy A v v x) = _
  linarith

end SteklovLean.PlanarWeightedEnergy

/-- info: 'SteklovLean.PlanarWeightedEnergy.integral_exponential_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarWeightedEnergy.integral_exponential_energy
