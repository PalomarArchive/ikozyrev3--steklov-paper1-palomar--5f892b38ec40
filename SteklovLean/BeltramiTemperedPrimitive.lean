module

public import SteklovLean.SchwartzFrequencyDivision
public import SteklovLean.BeltramiDistributionCompatibility

@[expose] public section

/-! Constructed spatial tempered primitive of the actual Beurling L2 field.
No scalar representative, classical regularity or nonsingularity is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter FourierTransform TemperedDistribution
open scoped SchwartzMap LineDeriv
namespace SteklovLean.BeltramiTemperedPrimitive
open BeltramiL2Resolvent SchwartzFrequencyDivision BeltramiDistributionCompatibility

/-- A genuine continuous functional on Schwartz tests, constructed by the
regularized division map and the actual L2 pairing with the Fourier datum. -/
def frequencyPrimitive (h : PlaneL2) : 𝓢'(ℂ,ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℂ,ℂ) ℂ
    (((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2 (𝓕 h)).comp divideCLM)

theorem frequencyPrimitive_apply (h : PlaneL2) (φ : 𝓢(ℂ,ℂ)) :
    frequencyPrimitive h φ = ∫ ξ : ℂ,(𝓕 h) ξ * divideCLM φ ξ := by
  change (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2 (𝓕 h) (divideCLM φ) = _
  exact (ContinuousLinearMap.mul ℂ ℂ).lpPairing_eq_integral _ _

/-- Multiplication by frequency recovers the ORIGINAL Fourier datum. -/
theorem frequencyPrimitive_id (h : PlaneL2) :
    smulLeftCLM ℂ (fun ξ : ℂ ↦ ξ) (frequencyPrimitive h) = Lp.toTemperedDistribution (𝓕 h) := by
  ext φ
  rw [smulLeftCLM_apply_apply,frequencyPrimitive_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [divideCLM_ae (SchwartzMap.smulLeftCLM ℂ (fun ξ : ℂ ↦ ξ) φ),
    divide_frequency_test φ] with ξ h0 h1
  rw [h0,h1]
  exact mul_comm _ _

/-- Multiplication by conjugate frequency recovers the SAME actual B h. -/
theorem frequencyPrimitive_conjugate (h : PlaneL2) :
    smulLeftCLM ℂ (fun ξ : ℂ ↦ starRingEnd ℂ ξ) (frequencyPrimitive h) =
      Lp.toTemperedDistribution (𝓕 (beurling h)) := by
  rw [fourier_beurling]
  ext φ
  rw [smulLeftCLM_apply_apply,frequencyPrimitive_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [divideCLM_ae (SchwartzMap.smulLeftCLM ℂ (fun ξ : ℂ ↦ starRingEnd ℂ ξ) φ),
    divide_conjugate_test φ,multiplier_ae symbol symbol_memLp (𝓕 h)] with ξ h0 h1 h2
  rw [h0,h1,h2]
  change (𝓕 h) ξ*(symbol ξ*φ ξ)=φ ξ*(symbol ξ*(𝓕 h) ξ)
  ring

/-- The actual spatial primitive, with the exact doubled-Wirtinger Fourier
normalization. This is a tempered distribution, not yet a classical map. -/
def primitive (h : PlaneL2) : 𝓢'(ℂ,ℂ) :=
  (2/(2*Real.pi*Complex.I) : ℂ) • 𝓕⁻ (frequencyPrimitive h)

private theorem scale_cancel :
    (2*Real.pi*Complex.I : ℂ)*(2/(2*Real.pi*Complex.I))=2 := by
  have hn : (2*Real.pi*Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact mul_div_cancel₀ 2 hn

theorem fourier_primitive (h : PlaneL2) :
    𝓕 (primitive h) = (2/(2*Real.pi*Complex.I) : ℂ) • frequencyPrimitive h := by
  rw [primitive,FourierTransform.fourier_smul,fourier_fourierInv_eq]

theorem dbar_primitive (h : PlaneL2) :
    dbar (primitive h) = (2:ℂ) • Lp.toTemperedDistribution h := by
  have he : 𝓕 (dbar (primitive h)) = 𝓕 ((2:ℂ) • Lp.toTemperedDistribution h) := by
    rw [fourier_dbar,fourier_primitive,map_smul,smul_smul,scale_cancel,
      frequencyPrimitive_id,FourierTransform.fourier_smul,Lp.fourier_toTemperedDistribution_eq]
  simpa only [fourierInv_fourier_eq] using congrArg (fun f : 𝓢'(ℂ,ℂ) ↦ 𝓕⁻ f) he

theorem dz_primitive (h : PlaneL2) :
    dz (primitive h) = (2:ℂ) • Lp.toTemperedDistribution (beurling h) := by
  have he : 𝓕 (dz (primitive h)) = 𝓕 ((2:ℂ) • Lp.toTemperedDistribution (beurling h)) := by
    rw [fourier_dz,fourier_primitive,map_smul,smul_smul,scale_cancel,
      frequencyPrimitive_conjugate,FourierTransform.fourier_smul,Lp.fourier_toTemperedDistribution_eq]
  simpa only [fourierInv_fourier_eq] using congrArg (fun f : 𝓢'(ℂ,ℂ) ↦ 𝓕⁻ f) he

/-- The constructed spatial distribution has exactly the TWO original L2
field components as derivatives. This is a genuine weak potential, not merely
a closedness assertion or a supplied primitive. -/
theorem partials_primitive (h : PlaneL2) :
    (∂_{(1:ℂ)} (primitive h) = Lp.toTemperedDistribution (xField h)) ∧
      (∂_{Complex.I} (primitive h) = Lp.toTemperedDistribution (yField h)) := by
  have hx : ∂_{(1:ℂ)} (primitive h) =
      Lp.toTemperedDistribution h+Lp.toTemperedDistribution (beurling h) := by
    have he : (2:ℂ) • ∂_{(1:ℂ)} (primitive h) =
        (2:ℂ) • (Lp.toTemperedDistribution h+Lp.toTemperedDistribution (beurling h)) := by
      calc
        _ = dbar (primitive h)+dz (primitive h) := by unfold dbar dz; module
        _ = _ := by rw [dbar_primitive,dz_primitive]; module
    have he' := congrArg (fun f : 𝓢'(ℂ,ℂ) ↦ (2:ℂ)⁻¹ • f) he
    simpa only [smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ)≠0),one_smul] using he'
  have hi : Complex.I • ∂_{Complex.I} (primitive h) =
      Lp.toTemperedDistribution h-Lp.toTemperedDistribution (beurling h) := by
    have hd := dbar_primitive h
    unfold dbar at hd
    rw [hx] at hd
    calc
      _ = (Lp.toTemperedDistribution h+Lp.toTemperedDistribution (beurling h)+
          Complex.I • ∂_{Complex.I} (primitive h))-
          (Lp.toTemperedDistribution h+Lp.toTemperedDistribution (beurling h)) := by module
      _ = _ := by rw [hd]; module
  have hy : ∂_{Complex.I} (primitive h) =
      Complex.I • (Lp.toTemperedDistribution (beurling h)-Lp.toTemperedDistribution h) := by
    have he := congrArg (fun f : 𝓢'(ℂ,ℂ) ↦ (-Complex.I) • f) hi
    simp only [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at he
    rw [he]
    module
  constructor
  · change ∂_{(1:ℂ)} (primitive h) = (Lp.toTemperedDistributionCLM ℂ volume 2) (xField h)
    simpa only [xField,map_add,Lp.toTemperedDistributionCLM_apply] using hx
  · change ∂_{Complex.I} (primitive h) = (Lp.toTemperedDistributionCLM ℂ volume 2) (yField h)
    simpa only [yField,map_smul,map_sub,Lp.toTemperedDistributionCLM_apply] using hy

/-- The actual bounded multiplication operator agrees with multiplication
of the SAME L2 distribution whenever the given coefficient has temperate growth. -/
theorem multiplier_distribution (m : ℂ → ℂ) (hm : MemLp m ⊤ volume)
    (hg : m.HasTemperateGrowth) (f : PlaneL2) :
    Lp.toTemperedDistribution (multiplier m hm f) =
      smulLeftCLM ℂ m (Lp.toTemperedDistribution f) := by
  ext φ
  simp only [smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [multiplier_ae m hm f] with ξ hξ
  simp only [SchwartzMap.smulLeftCLM_apply_apply hg,smul_eq_mul,hξ]
  ring

/-- The constructed SAME primitive satisfies the actual sourced Beltrami
PDE in spatial distributions. No PDE or primitive is a field supplied as input. -/
theorem normalized_primitive_equation (m : ℂ → ℂ) (hm : MemLp m ⊤ volume)
    (hm2 : MemLp m 2 volume) (hg : m.HasTemperateGrowth) (h : PlaneL2)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z*(1+beurling h z))) :
    dbar (primitive h) = (2:ℂ) • Lp.toTemperedDistribution (hm2.toLp m) +
      smulLeftCLM ℂ m (dz (primitive h)) := by
  have hc := (equation_iff_ae m hm hm2 h).mpr he
  have hsum : h=hm2.toLp m+multiplier m hm (beurling h) := sub_eq_iff_eq_add.mp hc
  have hd : Lp.toTemperedDistribution h = Lp.toTemperedDistribution (hm2.toLp m) +
      smulLeftCLM ℂ m (Lp.toTemperedDistribution (beurling h)) := by
    have hh := congrArg (Lp.toTemperedDistributionCLM ℂ volume 2) hsum
    simpa only [map_add,Lp.toTemperedDistributionCLM_apply,multiplier_distribution m hm hg] using hh
  rw [dbar_primitive,dz_primitive,hd,map_smul]
  module

end SteklovLean.BeltramiTemperedPrimitive
/-- info: 'SteklovLean.BeltramiTemperedPrimitive.frequencyPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiTemperedPrimitive.frequencyPrimitive
/-- info: 'SteklovLean.BeltramiTemperedPrimitive.frequencyPrimitive_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiTemperedPrimitive.frequencyPrimitive_apply
/-- info: 'SteklovLean.BeltramiTemperedPrimitive.frequencyPrimitive_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiTemperedPrimitive.frequencyPrimitive_id
/-- info: 'SteklovLean.BeltramiTemperedPrimitive.frequencyPrimitive_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiTemperedPrimitive.frequencyPrimitive_conjugate
/-- info: 'SteklovLean.BeltramiTemperedPrimitive.fourier_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiTemperedPrimitive.fourier_primitive
/-- info: 'SteklovLean.BeltramiTemperedPrimitive.dbar_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiTemperedPrimitive.dbar_primitive
/-- info: 'SteklovLean.BeltramiTemperedPrimitive.dz_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiTemperedPrimitive.dz_primitive
/-- info: 'SteklovLean.BeltramiTemperedPrimitive.partials_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiTemperedPrimitive.partials_primitive
/-- info: 'SteklovLean.BeltramiTemperedPrimitive.multiplier_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiTemperedPrimitive.multiplier_distribution
/-- info: 'SteklovLean.BeltramiTemperedPrimitive.normalized_primitive_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiTemperedPrimitive.normalized_primitive_equation
