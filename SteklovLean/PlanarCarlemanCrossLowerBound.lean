module

public import SteklovLean.PlanarMixedIntegralBound

@[expose] public section

/-! # A lower bound for the full Carleman mixed term before gradient absorption

Both error constants are constructed before the weight parameter, the test
function and tau. The exact cubic potential term and favorable directional
square are retained. This is not yet the norm coercivity estimate.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace SteklovLean.PlanarCarlemanCrossLowerBound

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open PlanarZeroExtensionEquation (divergence)
open PlanarDivergenceProduct
open PlanarRellichGradientBound (gradientSq)
open PlanarRellichStress (deformation coefficientDrift)
open PlanarExponentialConjugation (secondOrderPart transportPart)
open PlanarCarlemanSecondOrder (integrable_of_scalar_support)

/-- The entire mixed term has one lower estimate uniform in both parameters.
The remaining negative gradient and scalar errors are explicit. -/
theorem exists_cross_lower_bound {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) (hs : ∀ x ∈ U, (A x).IsSymm) :
    ∃ Cg : ℝ, 1 ≤ Cg ∧ ∃ Cv : ℝ, 1 ≤ Cv ∧
      ∀ κ : ℝ, 1 ≤ κ → ∀ v : Plane → ℝ, ContDiff ℝ 2 v → tsupport v ⊆ K →
      ∀ τ : ℝ, 0 ≤ τ →
      let φ := fun y ↦ Real.exp (κ * ψ y)
      4 * τ * κ ^ 2 * (∫ x, φ x * (energy A ψ v x) ^ 2) +
        2 * τ ^ 3 * (∫ x, energy A (energy A φ φ) φ x * v x ^ 2) -
        2 * Cg * τ * κ * (∫ x, φ x * gradientSq v x) -
        2 * Cv * τ * κ ^ 5 * (∫ x, φ x * v x ^ 2) ≤
      2 * (∫ x, secondOrderPart A φ v τ x * transportPart A φ v τ x) := by
  have hA1 (i j : Fin 2) := (hA i j).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hψ2 := hψ.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hsK : ∀ x ∈ K, (A x).IsSymm := fun x hx ↦ hs x (hKU hx)
  obtain ⟨Cr, hCr, hrel⟩ := PlanarRellichIntegralBound.exists_integral_bound hU hK hKU hA1 hψ2 hsK
  obtain ⟨Cm, hCm, hmix⟩ := PlanarMixedIntegralBound.exists_integral_bound hU hK hKU hA hψ hsK
  refine ⟨Cr + 1, by linarith, Cm, hCm, ?_⟩
  intro κ hκ v hv hvK τ hτ
  let φ : Plane → ℝ := fun y ↦ Real.exp (κ * ψ y)
  have hφ : ContDiffOn ℝ 3 φ U := (contDiffOn_const.mul hψ).exp
  have hφ2 := hφ.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvK
  have hvU := hvK.trans hKU
  have hF (i : Fin 2) := contDiffOn_flux hU hA1 hφ2 i
  have hiR : Integrable (fun x ↦ 2 * deformation A (flux A φ) v x - coefficientDrift A (flux A φ) v x) := by
    apply integrable_of_scalar_support hU hvc hvU
      ((continuousOn_const.mul (PlanarRellichIntegral.continuousOn_deformation hU hA1 hF hv.contDiffOn)).sub
        (PlanarRellichIntegral.continuousOn_coefficientDrift hU hA1 hF hv.contDiffOn))
    intro x hx
    simp [deformation, coefficientDrift, flux, HalfSpaceRellichStress.rderiv,
      fderiv_of_notMem_tsupport ℝ hx]
  have he : ContinuousOn (energy A (divergence A φ) v) U := by
    have h := PlanarTransportIntegration.continuousOn_direction hU
      (fun i ↦ (contDiffOn_flux hU hA1 hv.contDiffOn i).continuousOn)
      (PlanarMixedConvexification.contDiffOn_divergence_one hU hA hφ)
    have heq : PlanarTransportIntegration.direction (flux A v) (divergence A φ) =
        energy A (divergence A φ) v := funext fun x ↦ PlanarCarlemanPotential.direction_flux A v _ x
    rwa [heq] at h
  have hiM : Integrable (fun x ↦ v x * energy A (divergence A φ) v x) := by
    apply integrable_of_scalar_support hU hvc hvU (hv.continuous.continuousOn.mul he)
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hr := hrel κ (by linarith) v hv hvK
  have hm := hmix κ hκ v hv hvK
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hr hm) (show 0 ≤ 2 * τ by positivity)
  change 4 * τ * κ ^ 2 * (∫ x, φ x * (energy A ψ v x) ^ 2) +
      2 * τ ^ 3 * (∫ x, energy A (energy A φ φ) φ x * v x ^ 2) -
      2 * (Cr + 1) * τ * κ * (∫ x, φ x * gradientSq v x) -
      2 * Cm * τ * κ ^ 5 * (∫ x, φ x * v x ^ 2) ≤
    2 * (∫ x, secondOrderPart A φ v τ x * transportPart A φ v τ x)
  rw [PlanarCarlemanSecondOrder.full_cross_term hU hA hs hφ hv hvc hvU τ,
    integral_add hiR hiM]
  change _ ≤ 2 * τ * ((∫ x, 2 * deformation A (flux A φ) v x - coefficientDrift A (flux A φ) v x) +
    ∫ x, v x * energy A (divergence A φ) v x) + _
  dsimp only [φ] at *
  nlinarith [hsum]

end SteklovLean.PlanarCarlemanCrossLowerBound

/-- info: 'SteklovLean.PlanarCarlemanCrossLowerBound.exists_cross_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarCarlemanCrossLowerBound.exists_cross_lower_bound
