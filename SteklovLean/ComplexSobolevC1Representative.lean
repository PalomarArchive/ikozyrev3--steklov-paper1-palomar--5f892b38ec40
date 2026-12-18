module

public import SteklovLean.CompactSobolevC1Representative
public import SteklovLean.BeltramiL2Resolvent
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! Actual complex C1 representative of an H3 L2 distribution on the real complex plane. -/
noncomputable section
open TemperedDistribution MeasureTheory FourierTransform Filter Set VectorFourier
open scoped ContDiff SchwartzMap Real Topology BoundedContinuousFunction
namespace SteklovLean.ComplexSobolevC1Representative
open ModelClassicalDerivativeBridge BeltramiL2Resolvent

theorem exists_contDiff_ae (w : PlaneL2) (hs : MemSobolev 3 2 (Lp.toTemperedDistribution w)) :
    ∃ U : ℂ → ℂ, ContDiff ℝ 1 U ∧ (w : ℂ → ℂ) =ᵐ[volume] U := by
  obtain ⟨v, hv, hgrad⟩ := exists_fourierRep (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex]) hs
  let vfun : ℂ → ℂ := v
  let G : ℂ →ᵇ ℂ := Real.Lp.fourierTransformInv v
  have hvint : Integrable vfun := L1.integrable_coeFn v
  have hKint : Integrable (fun ξ ↦ fourierSMulRight (innerSL ℝ) vfun ξ) := by
    apply (hgrad.const_mul (2 * Real.pi * ‖(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)‖)).mono'
    · exact (Lp.aestronglyMeasurable v).fourierSMulRight
    · filter_upwards with ξ
      exact (norm_fourierSMulRight_le (innerSL ℝ) vfun ξ).trans (le_of_eq (by ring))
  have hKcont : Continuous (𝓕 (fun ξ ↦ fourierSMulRight (innerSL ℝ) vfun ξ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hKint
  have hGeq : (G : ℂ → ℂ) = fun x ↦ 𝓕 vfun (-x) := by
    change (Real.Lp.fourierTransformInv v : ℂ → ℂ) = _
    rw [Real.Lp.coe_fourierTransformInv]
    funext x
    exact Real.fourierInv_eq_fourier_neg vfun x
  have hG1 : ContDiff ℝ 1 (G : ℂ → ℂ) := by
    apply contDiff_one_iff_hasFDerivAt.mpr
    refine ⟨fun x ↦ (𝓕 (fun ξ ↦ fourierSMulRight (innerSL ℝ) vfun ξ) (-x)).comp
      (-ContinuousLinearMap.id ℝ ℂ), ?_, ?_⟩
    · exact (hKcont.comp continuous_neg).clm_comp continuous_const
    · intro x
      rw [hGeq]
      exact (Real.hasFDerivAt_fourier hvint hgrad (-x)).comp x (hasFDerivAt_id x).neg
  have hrep := rep_of_fourier_eq hv
  have he : (w : ℂ → ℂ) =ᵐ[volume] (G : ℂ → ℂ) := by
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp w).locallyIntegrable one_le_two) G.continuous.locallyIntegrable
    intro η hη hηc
    let φ : 𝓢(ℂ,ℂ) :=
      (hηc.comp_left (g := fun r : ℝ ↦ (r:ℂ)) rfl).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hη)
    have H := hrep φ
    rw [Lp.toTemperedDistribution_apply] at H
    change (∫ x : ℂ, (η x : ℂ) • w x) = ∫ x : ℂ, (η x : ℂ) • G x at H
    simpa only [Complex.coe_smul] using H
  exact ⟨G,hG1,he⟩
end SteklovLean.ComplexSobolevC1Representative
/-- info: 'SteklovLean.ComplexSobolevC1Representative.exists_contDiff_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexSobolevC1Representative.exists_contDiff_ae
