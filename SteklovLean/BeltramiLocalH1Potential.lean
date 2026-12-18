module

public import SteklovLean.BeltramiTemperedPrimitive
public import SteklovLean.LocalizedFourierDivisionBound
public import SteklovLean.TemperedL2Recognition
public import SteklovLean.ModelLocalizationLeibniz
public import SteklovLean.Elliptic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! Actual local L2/H1 recognition of the constructed Beltrami potential. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter FourierTransform TemperedDistribution
open scoped SchwartzMap LineDeriv Laplacian
namespace SteklovLean.BeltramiLocalH1Potential
open BeltramiL2Resolvent BeltramiTemperedPrimitive BeltramiDistributionCompatibility
open SchwartzFrequencyDivision LocalizedFourierDivisionBound

theorem localized_test_bound (h : PlaneL2) (χ : 𝓢(ℂ,ℂ)) :
    ∃ C : ℝ,∀ φ : 𝓢(ℂ,ℂ),
      ‖(smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)) φ‖ ≤ C*‖φ.toLp 2 volume‖ := by
  let P : PlaneL2 →L[ℂ] ℂ := (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2 (𝓕 h)
  let K : ℝ := ‖ballL2‖*‖(weighted χ).toLp 2 volume‖+SchwartzMap.seminorm ℂ 0 0 χ
  refine ⟨‖(2/(2*Real.pi*Complex.I) : ℂ)‖*‖P‖*K,?_⟩
  intro φ
  change ‖(2/(2*Real.pi*Complex.I) : ℂ)*P (divideCLM (𝓕⁻ (localize χ φ)))‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖(2/(2*Real.pi*Complex.I) : ℂ)‖*
        (‖P‖*‖divideCLM (𝓕⁻ (localize χ φ))‖) :=
      mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖(2/(2*Real.pi*Complex.I) : ℂ)‖*(‖P‖*(K*‖φ.toLp 2 volume‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (divide_inverse_localize_bound χ φ) (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

/-- Every actual Schwartz localization of the constructed potential is a
canonical L2 distribution; no local function representative is an input. -/
theorem localized_L2 (h : PlaneL2) (χ : 𝓢(ℂ,ℂ)) :
    ∃ w : PlaneL2,smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)=Lp.toTemperedDistribution w := by
  obtain ⟨C,hC⟩ := localized_test_bound h χ
  exact TemperedL2Recognition.exists_representative _ hC

theorem localized_H0 (h : PlaneL2) (χ : 𝓢(ℂ,ℂ)) :
    MemSobolev 0 2 (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)) :=
  memSobolev_zero_iff.mpr (localized_L2 h χ)

private theorem multiplied_H0 (χ : 𝓢(ℂ,ℂ)) (f : PlaneL2) :
    MemSobolev 0 2 (smulLeftCLM ℂ (χ : ℂ → ℂ) (Lp.toTemperedDistribution f)) := by
  exact memSobolev_zero_iff.mpr ⟨multiplier χ (χ.memLp ⊤ volume) f,
    (multiplier_distribution χ (χ.memLp ⊤ volume) χ.hasTemperateGrowth f).symm⟩

/-- A genuine compact smooth localization has BOTH first derivatives in L2,
by the actual product rule and original exact partials of the potential. -/
theorem localized_first_H0 (h : PlaneL2) (χ : 𝓢(ℂ,ℂ))
    (hc : HasCompactSupport (χ : ℂ → ℂ)) :
    MemSobolev 0 2 (∂_{(1:ℂ)} (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h))) ∧
      MemSobolev 0 2 (∂_{Complex.I} (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h))) := by
  constructor
  · rw [ModelLocalizationLeibniz.lineDerivOp_smulLeftCLM 1 hc χ.smooth',
      (partials_primitive h).1]
    exact (localized_H0 h (∂_{(1:ℂ)} χ)).add (multiplied_H0 χ (xField h))
  · rw [ModelLocalizationLeibniz.lineDerivOp_smulLeftCLM Complex.I hc χ.smooth',
      (partials_primitive h).2]
    exact (localized_H0 h (∂_{Complex.I} χ)).add (multiplied_H0 χ (yField h))

/-- Actual local H1 regularity follows from the constructed primitive's L2
value/derivatives, via the proved constant-coefficient elliptic gain. -/
theorem localized_H1 (h : PlaneL2) (χ : 𝓢(ℂ,ℂ))
    (hc : HasCompactSupport (χ : ℂ → ℂ)) :
    MemSobolev 1 2 (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)) := by
  let T := smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)
  have h0 : MemSobolev 0 2 T := localized_H0 h χ
  have hd := localized_first_H0 h χ hc
  have hΔ : MemSobolev (-1) 2 (Δ T) := by
    rw [TemperedDistribution.laplacian_eq_sum Complex.orthonormalBasisOneI,Fin.sum_univ_two]
    simpa only [T,zero_sub,Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero,Matrix.cons_val_one] using!
      (hd.1.lineDerivOp (m := (1:ℂ))).add (hd.2.lineDerivOp (m := Complex.I))
  have he := Elliptic.memSobolev_of_laplacian (h0.mono (by norm_num : (-1:ℝ)≤0)) hΔ
  simpa only [show (2:ℝ)+(-1)=1 by norm_num] using he

end SteklovLean.BeltramiLocalH1Potential
/-- info: 'SteklovLean.BeltramiLocalH1Potential.localized_test_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiLocalH1Potential.localized_test_bound
/-- info: 'SteklovLean.BeltramiLocalH1Potential.localized_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiLocalH1Potential.localized_L2
/-- info: 'SteklovLean.BeltramiLocalH1Potential.localized_H0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiLocalH1Potential.localized_H0
/-- info: 'SteklovLean.BeltramiLocalH1Potential.localized_first_H0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiLocalH1Potential.localized_first_H0
/-- info: 'SteklovLean.BeltramiLocalH1Potential.localized_H1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiLocalH1Potential.localized_H1
