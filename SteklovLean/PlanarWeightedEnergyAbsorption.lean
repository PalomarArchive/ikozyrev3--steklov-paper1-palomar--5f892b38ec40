module

public import SteklovLean.PlanarWeightedEllipticity

@[expose] public section

/-! # Absorption of weighted gradient errors

The weighted energy is bounded using half the S-square and one directional
square. All remaining terms are scalar, with their parameters explicit.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace SteklovLean.PlanarWeightedEnergyAbsorption

open PlanarFluxReflection (Plane)
open PlanarDivergenceProduct (energy)
open PlanarRellichGradientBound (gradientSq)
open PlanarExponentialConjugation
open PlanarCarlemanSecondOrder (integrable_of_scalar_support)

/-- The two Young inequalities used in the weighted integration by parts. -/
theorem young_energy (H τ κ e v S F : ℝ) (hτ : 0 ≤ τ) (he : 0 ≤ e) :
    -2 * H * τ * κ * (e * v * S) - 2 * H * τ * κ ^ 2 * (e * v * F) ≤
      S ^ 2 / 2 + τ * κ ^ 2 * (e * F ^ 2) +
      2 * H ^ 2 * τ ^ 2 * κ ^ 2 * (e ^ 2 * v ^ 2) +
      H ^ 2 * τ * κ ^ 2 * (e * v ^ 2) := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg hτ (sq_nonneg κ)) he)
    (sq_nonneg (F + H * v))
  nlinarith [sq_nonneg (S + 2 * H * τ * κ * e * v)]

/-- An energy estimate derived from the literal operator and compact C2 tests. -/
theorem weighted_energy_le {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) (hv : ContDiff ℝ 2 v)
    (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U)
    (H κ τ : ℝ) (hτ : 0 ≤ τ) :
    let φ := fun y ↦ Real.exp (κ * ψ y)
    2 * H * τ * κ * (∫ x, φ x * energy A v v x) ≤
      (∫ x, (secondOrderPart A φ v τ x) ^ 2) / 2 +
      τ * κ ^ 2 * (∫ x, φ x * (energy A ψ v x) ^ 2) +
      2 * H * τ ^ 3 * κ ^ 3 * (∫ x, φ x ^ 3 * energy A ψ ψ x * v x ^ 2) +
      2 * H ^ 2 * τ ^ 2 * κ ^ 2 * (∫ x, φ x ^ 2 * v x ^ 2) +
      H ^ 2 * τ * κ ^ 2 * (∫ x, φ x * v x ^ 2) := by
  let φ : Plane → ℝ := fun y ↦ Real.exp (κ * ψ y)
  have hφ : ContDiffOn ℝ 2 φ U := (contDiffOn_const.mul hψ).exp
  have hF := PlanarConjugationAdjoints.continuousOn_energy hU hA hψ hv.contDiffOn
  have hS : ContinuousOn (secondOrderPart A φ v τ) U :=
    (PlanarZeroExtensionEquation.continuousOn_divergence hU hA hv.contDiffOn).add
      ((continuousOn_const.mul (PlanarConjugationAdjoints.continuousOn_energy hU hA hφ hφ)).mul
        hv.continuous.continuousOn)
  have hiS : Integrable (fun x ↦ (secondOrderPart A φ v τ x) ^ 2) := by
    apply integrable_of_scalar_support hU hvc hvU (hS.pow 2)
    intro x hx
    simp [PlanarCarlemanUnabsorbedEstimate.secondOrder_eq_zero_off A φ v τ hx]
  have hiP : Integrable (fun x ↦ φ x * (energy A ψ v x) ^ 2) := by
    apply integrable_of_scalar_support hU hvc hvU (hφ.continuousOn.mul (hF.pow 2))
    intro x hx
    simp [energy, HalfSpaceDivergenceExpansion.flux, fderiv_of_notMem_tsupport ℝ hx]
  have hiV (n : ℕ) : Integrable (fun x ↦ φ x ^ n * v x ^ 2) := by
    apply integrable_of_scalar_support hU hvc hvU
      ((hφ.continuousOn.pow n).mul (hv.continuous.continuousOn.pow 2))
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hiV1 : Integrable (fun x ↦ φ x * v x ^ 2) := by simpa using hiV 1
  have hiVS : Integrable (fun x ↦ φ x * v x * secondOrderPart A φ v τ x) := by
    apply integrable_of_scalar_support hU hvc hvU
      ((hφ.continuousOn.mul hv.continuous.continuousOn).mul hS)
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hiVF : Integrable (fun x ↦ φ x * v x * energy A ψ v x) := by
    apply integrable_of_scalar_support hU hvc hvU
      ((hφ.continuousOn.mul hv.continuous.continuousOn).mul hF)
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hiSP : Integrable (fun x ↦ (secondOrderPart A φ v τ x) ^ 2 / 2 +
      τ * κ ^ 2 * (φ x * (energy A ψ v x) ^ 2)) :=
    (hiS.div_const 2).add (hiP.const_mul _)
  have hiSPV : Integrable (fun x ↦ (secondOrderPart A φ v τ x) ^ 2 / 2 +
      τ * κ ^ 2 * (φ x * (energy A ψ v x) ^ 2) +
      2 * H ^ 2 * τ ^ 2 * κ ^ 2 * (φ x ^ 2 * v x ^ 2)) :=
    hiSP.add ((hiV 2).const_mul _)
  have h := integral_mono
    ((hiVS.const_mul (-2 * H * τ * κ)).sub (hiVF.const_mul (2 * H * τ * κ ^ 2)))
    (hiSPV.add (hiV1.const_mul (H ^ 2 * τ * κ ^ 2)))
    (fun x ↦ young_energy H τ κ (φ x) (v x) (secondOrderPart A φ v τ x)
      (energy A ψ v x) hτ (Real.exp_pos _).le)
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_sub (hiVS.const_mul _) (hiVF.const_mul _),
    integral_add hiSPV (hiV1.const_mul _),
    integral_add hiSP ((hiV 2).const_mul _),
    integral_add (hiS.div_const 2) (hiP.const_mul _)] at h
  simp only [integral_const_mul, integral_div] at h
  have he := PlanarWeightedEnergy.integral_exponential_energy hU hA hψ hv hvc hvU κ τ
  change (∫ x, φ x * energy A v v x) = _ at he
  change 2 * H * τ * κ * (∫ x, φ x * energy A v v x) ≤ _
  rw [he]
  nlinarith only [h]

/-- Compact ellipticity gives a constant before all scalar tests and parameters.
There is no gradient integral on the right hand side. -/
theorem exists_gradient_absorption {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) (hpos : ∀ x ∈ K, (A x).PosDef) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ C : ℝ, 0 ≤ C → ∀ κ : ℝ, 0 ≤ κ →
      ∀ v : Plane → ℝ, ContDiff ℝ 2 v → tsupport v ⊆ K → ∀ τ : ℝ, 0 ≤ τ →
      let φ := fun y ↦ Real.exp (κ * ψ y)
      let H := C * L
      2 * C * τ * κ * (∫ x, φ x * gradientSq v x) ≤
        (∫ x, (secondOrderPart A φ v τ x) ^ 2) / 2 +
        τ * κ ^ 2 * (∫ x, φ x * (energy A ψ v x) ^ 2) +
        2 * H * τ ^ 3 * κ ^ 3 * (∫ x, φ x ^ 3 * energy A ψ ψ x * v x ^ 2) +
        2 * H ^ 2 * τ ^ 2 * κ ^ 2 * (∫ x, φ x ^ 2 * v x ^ 2) +
        H ^ 2 * τ * κ ^ 2 * (∫ x, φ x * v x ^ 2) := by
  obtain ⟨L, hL, hb⟩ := PlanarWeightedEllipticity.exists_integral_gradient_control hU hK hKU hA hpos
  refine ⟨L, hL, ?_⟩
  intro C hC κ hκ v hv hvK τ hτ
  let φ : Plane → ℝ := fun y ↦ Real.exp (κ * ψ y)
  have hφ : ContinuousOn φ U := ((contDiffOn_const.mul hψ).exp).continuousOn
  have h := mul_le_mul_of_nonneg_left (hb φ hφ (fun _ _ ↦ (Real.exp_pos _).le) v hv hvK)
    (by positivity : 0 ≤ 2 * C * τ * κ)
  have he := weighted_energy_le hU hA hψ hv
    (hK.of_isClosed_subset (isClosed_tsupport v) hvK) (hvK.trans hKU) (C * L) κ τ hτ
  dsimp only at he ⊢
  convert h.trans (le_of_eq_of_le (by ring) he) using 1

end SteklovLean.PlanarWeightedEnergyAbsorption

/-- info: 'SteklovLean.PlanarWeightedEnergyAbsorption.exists_gradient_absorption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarWeightedEnergyAbsorption.exists_gradient_absorption
