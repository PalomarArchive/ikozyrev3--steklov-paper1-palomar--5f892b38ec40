module

public import SteklovLean.PlanarMixedGradientBound
public import SteklovLean.PlanarRellichIntegralBound

@[expose] public section

/-! # Integrated mixed-term estimate with a uniform parameter constant

This bounds the derivative-of-divergence term for the same compact C2 test
class as the exact Carleman identity. It is not yet gradient absorption.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace SteklovLean.PlanarMixedIntegralBound

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open PlanarZeroExtensionEquation (divergence)
open PlanarDivergenceProduct
open PlanarRellichGradientBound (gradientSq)
open PlanarCarlemanSecondOrder (integrable_of_scalar_support)

/-- The uniform mixed bound holds under the actual Lebesgue integral. -/
theorem exists_integral_bound {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) (hs : ∀ x ∈ K, (A x).IsSymm) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ κ : ℝ, 1 ≤ κ → ∀ v : Plane → ℝ,
      ContDiff ℝ 2 v → tsupport v ⊆ K →
      -κ * (∫ x, Real.exp (κ * ψ x) * gradientSq v x) -
        C * κ ^ 5 * (∫ x, Real.exp (κ * ψ x) * v x ^ 2) ≤
      ∫ x, v x * energy A (divergence A (fun y ↦ Real.exp (κ * ψ y))) v x := by
  obtain ⟨C, hC, hb⟩ := PlanarMixedGradientBound.exists_mixed_bound hU hK hKU hA hψ hs
  refine ⟨C, hC, ?_⟩
  intro κ hκ v hv hvK
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvK
  have hvU := hvK.trans hKU
  have hA1 (i j : Fin 2) := (hA i j).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hφ : ContDiffOn ℝ 3 (fun x ↦ Real.exp (κ * ψ x)) U := (contDiffOn_const.mul hψ).exp
  have hLφ := PlanarMixedConvexification.contDiffOn_divergence_one hU hA hφ
  have he : ContinuousOn (energy A (divergence A (fun y ↦ Real.exp (κ * ψ y))) v) U := by
    have h := PlanarTransportIntegration.continuousOn_direction hU
      (fun i ↦ (contDiffOn_flux hU hA1 hv.contDiffOn i).continuousOn) hLφ
    have heq : PlanarTransportIntegration.direction (flux A v)
        (divergence A (fun y ↦ Real.exp (κ * ψ y))) =
        energy A (divergence A (fun y ↦ Real.exp (κ * ψ y))) v :=
      funext fun x ↦ PlanarCarlemanPotential.direction_flux A v _ x
    rwa [heq] at h
  have hiM : Integrable (fun x ↦ v x * energy A (divergence A (fun y ↦ Real.exp (κ * ψ y))) v x) := by
    apply integrable_of_scalar_support hU hvc hvU (hv.continuous.continuousOn.mul he)
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hiV : Integrable (fun x ↦ Real.exp (κ * ψ x) * v x ^ 2) := by
    apply integrable_of_scalar_support hU hvc hvU
      (hφ.continuousOn.mul (hv.continuous.continuousOn.pow 2))
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hgrad : ContinuousOn (gradientSq v) U :=
    (((hv.continuous_fderiv (by norm_num)).clm_apply
      (continuous_const (y := Module.Basis.finTwoProd ℝ 0))).pow 2).continuousOn.add
    (((hv.continuous_fderiv (by norm_num)).clm_apply
      (continuous_const (y := Module.Basis.finTwoProd ℝ 1))).pow 2).continuousOn
  have hiG : Integrable (fun x ↦ Real.exp (κ * ψ x) * gradientSq v x) := by
    apply integrable_of_scalar_support hU hvc hvU (hφ.continuousOn.mul hgrad)
    intro x hx
    simp [gradientSq, HalfSpaceRellichStress.rderiv, fderiv_of_notMem_tsupport ℝ hx]
  have hp (x : Plane) : (-κ) * (Real.exp (κ * ψ x) * gradientSq v x) -
      (C * κ ^ 5) * (Real.exp (κ * ψ x) * v x ^ 2) ≤
      v x * energy A (divergence A (fun y ↦ Real.exp (κ * ψ y))) v x := by
    by_cases hx : x ∈ K
    · have h := hb κ hκ v x hx
      nlinarith
    · have hxs : x ∉ tsupport v := fun h ↦ hx (hvK h)
      simp [gradientSq, HalfSpaceRellichStress.rderiv, fderiv_of_notMem_tsupport ℝ hxs,
        image_eq_zero_of_notMem_tsupport hxs]
  have h := integral_mono ((hiG.const_mul (-κ)).sub (hiV.const_mul (C * κ ^ 5))) hiM hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hiG.const_mul (-κ)) (hiV.const_mul (C * κ ^ 5)),
    integral_const_mul, integral_const_mul] at h
  exact h

end SteklovLean.PlanarMixedIntegralBound

/-- info: 'SteklovLean.PlanarMixedIntegralBound.exists_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarMixedIntegralBound.exists_integral_bound
