module

public import SteklovLean.CatenoidSobolevMultiplierOrderGain

@[expose] public section

/-! # Further local gain for a distribution harmonic near an inner cutoff

The outer distribution is only H2 and need not be globally harmonic. The
localized derivatives of its Laplacian must vanish; the actual cutoff source
will establish this condition in the original weak harmonic application.
-/

noncomputable section
open TemperedDistribution FourierTransform MeasureTheory Set
open scoped ContDiff SchwartzMap LineDeriv Laplacian BigOperators
namespace SteklovLean.LocalHarmonicDistributionGain
open ModelLocalizationLeibniz CatenoidSobolevMultiplierOrderGain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Constant directional derivatives commute on genuine tempered distributions. -/
theorem lineDeriv_comm (m n : E) (f : 𝓢'(E, ℂ)) :
    ∂_{m} (∂_{n} f) = ∂_{n} (∂_{m} f) := by
  suffices h : 𝓕 (∂_{m} (∂_{n} f)) = 𝓕 (∂_{n} (∂_{m} f)) by
    simpa only [fourierInv_fourier_eq] using congrArg (fun q : 𝓢'(E, ℂ) ↦ 𝓕⁻ q) h
  have hm : (fun x : E ↦ (inner ℝ x m : ℂ)).HasTemperateGrowth := by fun_prop
  have hn : (fun x : E ↦ (inner ℝ x n : ℂ)).HasTemperateGrowth := by fun_prop
  simp only [fourier_lineDerivOp_eq, map_smul]
  rw [smulLeftCLM_smulLeftCLM_apply hn hm, smulLeftCLM_smulLeftCLM_apply hm hn,
    mul_comm (fun x : E ↦ (inner ℝ x n : ℂ)) (fun x : E ↦ (inner ℝ x m : ℂ))]

/-- The genuine distributional Laplacian commutes with constant derivatives. -/
theorem laplacian_lineDeriv (m : E) (f : 𝓢'(E, ℂ)) : Δ (∂_{m} f) = ∂_{m} (Δ f) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_sum b, laplacian_eq_sum b]
  change (∑ i, ∂_{b i} (∂_{b i} (∂_{m} f))) =
    LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, ℂ) m (∑ i, ∂_{b i} (∂_{b i} f))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [lineDeriv_comm (b i) m f, lineDeriv_comm (b i) m (∂_{b i} f)]
  rfl

/-- H2 of the outer field yields H2 for the localized first derivatives,
when the localized derivatives of the actual outer Laplacian vanish. -/
theorem localized_first_h2 {χ : E → ℂ} (hc : HasCompactSupport χ)
    (hs : ContDiff ℝ ∞ χ) {f : 𝓢'(E, ℂ)} (hf : MemSobolev 2 2 f)
    (m : E) (hz : smulLeftCLM ℂ χ (∂_{m} (Δ f)) = 0) :
    MemSobolev 2 2 (smulLeftCLM ℂ χ (∂_{m} f)) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have h1 : MemSobolev 0 2 (∂_{m} f) := hf.lineDerivOp.mono (by norm_num)
  have h0 := smulLeftCLM_memSobolev_zero hc hs h1
  have hΔ : MemSobolev 0 2 (Δ (smulLeftCLM ℂ χ (∂_{m} f))) := by
    rw [laplacian_smulLeftCLM hc hs, laplacian_lineDeriv, hz, add_zero]
    have hd2c : HasCompactSupport (fun x ↦ ∑ i, fderiv ℝ
        (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) := by
      have H := HasCompactSupport.finset_sum (s := Finset.univ)
        (f := fun i x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i))
        (fun i _ ↦ hasCompactSupport_fderiv_dir (hasCompactSupport_fderiv_dir hc (b i)) (b i))
      have heq : (∑ i, fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) =
          (fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) := by
        ext x
        exact Finset.sum_apply x Finset.univ _
      rwa [heq] at H
    have hd2s : ContDiff ℝ ∞ (fun x ↦ ∑ i, fderiv ℝ
        (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) := by
      exact ContDiff.sum fun i _ ↦ contDiff_fderiv_dir (contDiff_fderiv_dir hs (b i)) (b i)
    apply (smulLeftCLM_memSobolev_zero hd2c hd2s h1).add
    apply MemSobolev.smul
    apply memSobolev_finset_sum
    intro i _
    apply smulLeftCLM_memSobolev_zero (hasCompactSupport_fderiv_dir hc (b i))
      (contDiff_fderiv_dir hs (b i))
    exact (hf.lineDerivOp.lineDerivOp).mono (by norm_num)
  simpa using Elliptic.memSobolev_of_laplacian h0 hΔ

/-- Local harmonicity supplies the missing order beyond the general H2
multiplier theorem, giving H3 of the inner localization. -/
theorem localized_h3 {χ : E → ℂ} (hc : HasCompactSupport χ)
    (hs : ContDiff ℝ ∞ χ) {f : 𝓢'(E, ℂ)} (hf : MemSobolev 2 2 f)
    (hz : ∀ m : E, smulLeftCLM ℂ χ (∂_{m} (Δ f)) = 0) :
    MemSobolev 3 2 (smulLeftCLM ℂ χ f) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have h2 := smulLeftCLM_memSobolev_two hc hs hf
  have hfirst (m : E) : MemSobolev 2 2 (∂_{m} (smulLeftCLM ℂ χ f)) := by
    rw [lineDerivOp_smulLeftCLM m hc hs]
    exact (smulLeftCLM_memSobolev_two (hasCompactSupport_fderiv_dir hc m)
      (contDiff_fderiv_dir hs m) hf).add (localized_first_h2 hc hs hf m (hz m))
  have hΔ : MemSobolev 1 2 (Δ (smulLeftCLM ℂ χ f)) := by
    rw [laplacian_eq_sum b]
    apply memSobolev_finset_sum
    intro i _
    simpa only [show (2 - 1 : ℝ) = 1 by norm_num] using (hfirst (b i)).lineDerivOp (m := b i)
  simpa only [show (2 + 1 : ℝ) = 3 by norm_num] using
    Elliptic.memSobolev_of_laplacian (h2.mono (s' := 1) (by norm_num)) hΔ

end SteklovLean.LocalHarmonicDistributionGain

/-- info: 'SteklovLean.LocalHarmonicDistributionGain.lineDeriv_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHarmonicDistributionGain.lineDeriv_comm

/-- info: 'SteklovLean.LocalHarmonicDistributionGain.laplacian_lineDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHarmonicDistributionGain.laplacian_lineDeriv

/-- info: 'SteklovLean.LocalHarmonicDistributionGain.localized_first_h2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHarmonicDistributionGain.localized_first_h2

/-- info: 'SteklovLean.LocalHarmonicDistributionGain.localized_h3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHarmonicDistributionGain.localized_h3
