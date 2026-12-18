module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-!
# Compatibility of the classical L¹ and Plancherel L² Fourier transforms

For a function which belongs to both `L¹` and `L²`, the bounded continuous classical Fourier
transform is almost everywhere the same function as the Plancherel transform.  This bridge lets
compact-support Arzelà--Ascoli estimates feed directly into Fourier-side Sobolev norms.
-/

noncomputable section

open MeasureTheory FourierTransform SchwartzMap
open scoped Real SchwartzMap BoundedContinuousFunction

namespace SteklovLean.FourierL1L2Compatibility

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Fourier self-adjointness when the first factor is Schwartz and the second is merely `L¹`. -/
theorem integral_fourier_smul_integrable
    (φ : 𝓢(V, ℂ)) {v : V → ℂ} (hv : Integrable v) :
    ∫ x, (𝓕 (φ : V → ℂ)) x • v x = ∫ x, (φ : V → ℂ) x • (𝓕 v) x := by
  have hL : Continuous fun p : V × V ↦ (innerₗ V) p.1 p.2 := by
    simp only [innerₗ_apply_apply]
    exact continuous_inner
  have hflip : (innerₗ V).flip = innerₗ V := by
    ext a b
    simp only [LinearMap.flip_apply, innerₗ_apply_apply]
    rw [real_inner_comm]
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (V := V) (W := V) (e := Real.fourierChar) (μ := (volume : Measure V))
      (ν := (volume : Measure V)) (L := innerₗ V) (f := (φ : V → ℂ)) (g := v)
      Real.continuous_fourierChar hL φ.integrable hv
  rw [hflip] at key
  exact key

/-- The `L¹` integral transform and the Plancherel `L²` transform agree almost everywhere on
their common domain. -/
theorem fourier_ae_eq_of_coe_ae_eq
    (f₁ : Lp ℂ 1 (volume : Measure V)) (f₂ : Lp ℂ 2 (volume : Measure V))
    (h₁₂ : (f₁ : V → ℂ) =ᵐ[volume] (f₂ : V → ℂ)) :
    ((𝓕 f₂ : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume]
      (Real.Lp.fourierTransform f₁ : V → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕 f₂ : Lp ℂ 2 (volume : Measure V))).locallyIntegrable (by norm_num)
  · exact (Real.Lp.fourierTransform f₁).continuous.locallyIntegrable
  · intro g hg hsupp
    have hsupp' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hsupp.comp_left rfl
    have hg' := Complex.ofRealCLM.contDiff.comp hg
    let φ : 𝓢(V, ℂ) := hsupp'.toSchwartzMap hg'
    have hφ : (φ : V → ℂ) = Complex.ofReal ∘ g := rfl
    calc
      ∫ x, g x • ((𝓕 f₂ : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x =
          ((𝓕 f₂ : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) φ := by
        rw [Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards with x
        simp [hφ]
      _ = 𝓕 (f₂ : 𝓢'(V, ℂ)) φ := by
        rw [Lp.fourier_toTemperedDistribution_eq]
      _ = (f₂ : 𝓢'(V, ℂ)) (𝓕 φ) := TemperedDistribution.fourier_apply _ _
      _ = ∫ x, (𝓕 (φ : V → ℂ)) x • (f₁ : V → ℂ) x := by
        rw [Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [h₁₂] with x hx
        rw [hx, SchwartzMap.fourier_coe]
      _ = ∫ x, (φ : V → ℂ) x • (Real.Lp.fourierTransform f₁ : V → ℂ) x :=
        integral_fourier_smul_integrable φ (L1.integrable_coeFn f₁)
      _ = ∫ x, g x • (Real.Lp.fourierTransform f₁ : V → ℂ) x := by
        apply integral_congr_ae
        filter_upwards with x
        simp [hφ]

end SteklovLean.FourierL1L2Compatibility

section AxiomCheck

/-- info: 'SteklovLean.FourierL1L2Compatibility.integral_fourier_smul_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FourierL1L2Compatibility.integral_fourier_smul_integrable

/-- info: 'SteklovLean.FourierL1L2Compatibility.fourier_ae_eq_of_coe_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FourierL1L2Compatibility.fourier_ae_eq_of_coe_ae_eq

end AxiomCheck
