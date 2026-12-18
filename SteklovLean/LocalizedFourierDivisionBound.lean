module

public import SteklovLean.SchwartzFrequencyDivision

@[expose] public section

/-! An actual L2 estimate for regularized Fourier division after spatial
Schwartz localization, used to recognize local L2 potentials. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Topology
namespace SteklovLean.LocalizedFourierDivisionBound
open BeltramiL2Resolvent SchwartzFrequencyDivision

def localize (χ φ : 𝓢(ℂ,ℂ)) : 𝓢(ℂ,ℂ) := SchwartzMap.smulLeftCLM ℂ χ φ

def weighted (χ : 𝓢(ℂ,ℂ)) : 𝓢(ℂ,ℂ →L[ℝ] ℂ) :=
  -(2*Real.pi*Complex.I) • SchwartzMap.smulRightCLM ℂ ℂ (innerSL ℝ) χ

private theorem weighted_product (χ φ : 𝓢(ℂ,ℂ)) :
    (weighted (localize χ φ)).toLp 1 (volume : Measure ℂ) =
      (φ.toLp 2 volume • (weighted χ).toLp 2 volume : Lp (ℂ →L[ℝ] ℂ) 1 volume) := by
  apply Lp.ext
  filter_upwards [(weighted (localize χ φ)).coeFn_toLp 1 volume,
    Lp.coeFn_lpSMul (r := 1) (φ.toLp 2 volume) ((weighted χ).toLp 2 volume),
    φ.coeFn_toLp 2 volume,(weighted χ).coeFn_toLp 2 volume] with ξ h0 h1 h2 h3
  rw [h0,h1]
  change weighted (localize χ φ) ξ = (φ.toLp 2 volume) ξ • ((weighted χ).toLp 2 volume) ξ
  rw [h2,h3]
  ext v
  simp only [weighted,localize,SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth,
    SchwartzMap.smulRightCLM_apply_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,RCLike.real_smul_eq_coe_mul]
  ring

theorem weighted_L1_bound (χ φ : 𝓢(ℂ,ℂ)) :
    ‖(weighted (localize χ φ)).toLp 1 volume‖ ≤
      ‖(weighted χ).toLp 2 volume‖*‖φ.toLp 2 volume‖ := by
  rw [weighted_product]
  simpa only [mul_comm] using Lp.norm_smul_le (φ.toLp 2 volume) ((weighted χ).toLp 2 volume)

private theorem fourier_derivative_bound (ψ : 𝓢(ℂ,ℂ)) (ξ : ℂ) :
    ‖fderiv ℝ (𝓕 ψ : 𝓢(ℂ,ℂ)) ξ‖ ≤ ‖(weighted ψ).toLp 1 volume‖ := by
  change ‖SchwartzMap.fderivCLM ℂ ℂ ℂ (𝓕 ψ) ξ‖ ≤ _
  rw [SchwartzMap.fderivCLM_fourier_eq]
  exact SchwartzMap.norm_fourier_apply_le_toLp_one (weighted ψ) ξ

/-- All first derivatives of the inverse Fourier transform have the same
actual moment-L1 bound, with no Sobolev hypothesis on a proposed potential. -/
theorem inverse_derivative_bound (ψ : 𝓢(ℂ,ℂ)) (ξ : ℂ) :
    ‖fderiv ℝ (𝓕⁻ ψ : 𝓢(ℂ,ℂ)) ξ‖ ≤ ‖(weighted ψ).toLp 1 volume‖ := by
  have hd := ((𝓕 ψ : 𝓢(ℂ,ℂ)).differentiable (-ξ)).hasFDerivAt.comp ξ
    (hasFDerivAt_id ξ).neg
  change ‖fderiv ℝ (fun z : ℂ ↦ (𝓕 ψ) (-z)) ξ‖ ≤ _
  change HasFDerivAt (fun z : ℂ ↦ (𝓕 ψ) (-z)) _ ξ at hd
  rw [hd.fderiv]
  calc
    _ ≤ ‖fderiv ℝ (𝓕 ψ : 𝓢(ℂ,ℂ)) (-ξ)‖*‖-(ContinuousLinearMap.id ℝ ℂ)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ (𝓕 ψ : 𝓢(ℂ,ℂ)) (-ξ)‖ := by simp
    _ ≤ _ := fourier_derivative_bound ψ (-ξ)

theorem inverse_seminorm_bound (χ φ : 𝓢(ℂ,ℂ)) :
    SchwartzMap.seminorm ℂ 0 1 (𝓕⁻ (localize χ φ)) ≤
      ‖(weighted χ).toLp 2 volume‖*‖φ.toLp 2 volume‖ := by
  apply SchwartzMap.seminorm_le_bound ℂ 0 1 _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro ξ
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_one] using
    (inverse_derivative_bound (localize χ φ) ξ).trans (weighted_L1_bound χ φ)

theorem localize_L2_bound (χ φ : 𝓢(ℂ,ℂ)) :
    ‖(localize χ φ).toLp 2 volume‖ ≤ SchwartzMap.seminorm ℂ 0 0 χ*‖φ.toLp 2 volume‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(localize χ φ).coeFn_toLp 2 volume,φ.coeFn_toLp 2 volume] with ξ h0 h1
  rw [h0,h1]
  simp only [localize,SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ χ ξ) (norm_nonneg _)

/-- Spatial localization turns the regularized division estimate into a true
L2 bound on the ORIGINAL spatial test. Every constant depends only on χ. -/
theorem divide_inverse_localize_bound (χ φ : 𝓢(ℂ,ℂ)) :
    ‖divideCLM (𝓕⁻ (localize χ φ))‖ ≤
      (‖ballL2‖*‖(weighted χ).toLp 2 volume‖+SchwartzMap.seminorm ℂ 0 0 χ)*
        ‖φ.toLp 2 volume‖ := by
  have hn : ‖(𝓕⁻ (localize χ φ) : 𝓢(ℂ,ℂ)).toLp 2 volume‖ =
      ‖(localize χ φ).toLp 2 volume‖ := by
    rw [←SchwartzMap.toLp_fourierInv_eq]
    exact (Lp.fourierTransformₗᵢ ℂ ℂ).symm.norm_map _
  calc
    _ ≤ ‖ballL2‖*SchwartzMap.seminorm ℂ 0 1 (𝓕⁻ (localize χ φ))+
        ‖(𝓕⁻ (localize χ φ) : 𝓢(ℂ,ℂ)).toLp 2 volume‖ := divideL2_bound _
    _ ≤ ‖ballL2‖*(‖(weighted χ).toLp 2 volume‖*‖φ.toLp 2 volume‖)+
        SchwartzMap.seminorm ℂ 0 0 χ*‖φ.toLp 2 volume‖ := by
      rw [hn]
      exact add_le_add (mul_le_mul_of_nonneg_left (inverse_seminorm_bound χ φ) (norm_nonneg _))
        (localize_L2_bound χ φ)
    _ = _ := by ring

end SteklovLean.LocalizedFourierDivisionBound
/-- info: 'SteklovLean.LocalizedFourierDivisionBound.weighted_L1_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedFourierDivisionBound.weighted_L1_bound
/-- info: 'SteklovLean.LocalizedFourierDivisionBound.inverse_derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedFourierDivisionBound.inverse_derivative_bound
/-- info: 'SteklovLean.LocalizedFourierDivisionBound.inverse_seminorm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedFourierDivisionBound.inverse_seminorm_bound
/-- info: 'SteklovLean.LocalizedFourierDivisionBound.localize_L2_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedFourierDivisionBound.localize_L2_bound
/-- info: 'SteklovLean.LocalizedFourierDivisionBound.divide_inverse_localize_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedFourierDivisionBound.divide_inverse_localize_bound
