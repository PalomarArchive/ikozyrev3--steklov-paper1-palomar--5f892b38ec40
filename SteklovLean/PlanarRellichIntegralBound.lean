module

public import SteklovLean.PlanarRellichGradientBound

@[expose] public section

/-! # Integral gradient estimate with uniform convexification constants

The compact-set constant is chosen before both the scalar and the parameter.
The favorable square is preserved. The derivative-of-divergence mixed term is
not covered by this estimate and remains an explicit separate obligation.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace SteklovLean.PlanarRellichIntegralBound

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open PlanarDivergenceProduct
open PlanarRellichStress (deformation coefficientDrift)
open PlanarRellichGradientBound (gradientSq)
open PlanarCarlemanSecondOrder (integrable_of_scalar_support)

/-- The pointwise uniform gradient bound gives an actual integral lower bound.
All integrability follows from C2 scalar regularity and compact support in K. -/
theorem exists_integral_bound {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) (hs : ∀ x ∈ K, (A x).IsSymm) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ κ : ℝ, 0 ≤ κ → ∀ v : Plane → ℝ,
      ContDiff ℝ 2 v → tsupport v ⊆ K →
      2 * κ ^ 2 * (∫ x, Real.exp (κ * ψ x) * (energy A ψ v x) ^ 2) -
        C * κ * (∫ x, Real.exp (κ * ψ x) * gradientSq v x) ≤
      ∫ x, 2 * deformation A (flux A (fun y ↦ Real.exp (κ * ψ y))) v x -
        coefficientDrift A (flux A (fun y ↦ Real.exp (κ * ψ y))) v x := by
  obtain ⟨C, hC, hb⟩ := PlanarRellichGradientBound.exists_convexified_bound hU hK hKU hA hψ hs
  refine ⟨C, hC, ?_⟩
  intro κ hκ v hv hvK
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvK
  have hvU := hvK.trans hKU
  have hφ : ContDiffOn ℝ 2 (fun x ↦ Real.exp (κ * ψ x)) U := (contDiffOn_const.mul hψ).exp
  have hF (i : Fin 2) := contDiffOn_flux hU hA hφ i
  have he := PlanarConjugationAdjoints.continuousOn_energy hU hA hψ hv.contDiffOn
  have hiS : Integrable (fun x ↦ Real.exp (κ * ψ x) * (energy A ψ v x) ^ 2) := by
    apply integrable_of_scalar_support hU hvc hvU (hφ.continuousOn.mul (he.pow 2))
    intro x hx
    simp [energy, flux, fderiv_of_notMem_tsupport ℝ hx]
  have hgrad : ContinuousOn (gradientSq v) U :=
    (((hv.continuous_fderiv (by norm_num)).clm_apply
      (continuous_const (y := Module.Basis.finTwoProd ℝ 0))).pow 2).continuousOn.add
    (((hv.continuous_fderiv (by norm_num)).clm_apply
      (continuous_const (y := Module.Basis.finTwoProd ℝ 1))).pow 2).continuousOn
  have hiG : Integrable (fun x ↦ Real.exp (κ * ψ x) * gradientSq v x) := by
    apply integrable_of_scalar_support hU hvc hvU (hφ.continuousOn.mul hgrad)
    intro x hx
    simp [gradientSq, HalfSpaceRellichStress.rderiv, fderiv_of_notMem_tsupport ℝ hx]
  have hiR : Integrable (fun x ↦ 2 * deformation A (flux A (fun y ↦ Real.exp (κ * ψ y))) v x -
      coefficientDrift A (flux A (fun y ↦ Real.exp (κ * ψ y))) v x) := by
    apply integrable_of_scalar_support hU hvc hvU
      ((continuousOn_const.mul (PlanarRellichIntegral.continuousOn_deformation hU hA hF hv.contDiffOn)).sub
        (PlanarRellichIntegral.continuousOn_coefficientDrift hU hA hF hv.contDiffOn))
    intro x hx
    simp [deformation, coefficientDrift, flux, HalfSpaceRellichStress.rderiv,
      fderiv_of_notMem_tsupport ℝ hx]
  have hp (x : Plane) : (2 * κ ^ 2) * (Real.exp (κ * ψ x) * (energy A ψ v x) ^ 2) -
      (C * κ) * (Real.exp (κ * ψ x) * gradientSq v x) ≤
      2 * deformation A (flux A (fun y ↦ Real.exp (κ * ψ y))) v x -
        coefficientDrift A (flux A (fun y ↦ Real.exp (κ * ψ y))) v x := by
    by_cases hx : x ∈ K
    · have h := hb κ hκ v x hx
      nlinarith
    · have hxs : x ∉ tsupport v := fun h ↦ hx (hvK h)
      simp [energy, deformation, coefficientDrift, flux, gradientSq,
        HalfSpaceRellichStress.rderiv, fderiv_of_notMem_tsupport ℝ hxs]
  have h := integral_mono ((hiS.const_mul (2 * κ ^ 2)).sub (hiG.const_mul (C * κ))) hiR hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hiS.const_mul (2 * κ ^ 2)) (hiG.const_mul (C * κ)),
    integral_const_mul, integral_const_mul] at h
  exact h

end SteklovLean.PlanarRellichIntegralBound

/-- info: 'SteklovLean.PlanarRellichIntegralBound.exists_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarRellichIntegralBound.exists_integral_bound
