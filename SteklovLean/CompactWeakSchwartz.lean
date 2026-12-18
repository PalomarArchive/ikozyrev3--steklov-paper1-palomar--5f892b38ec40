module

public import SteklovLean.WeakDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.Sobolev

@[expose] public section

/-!
# Compactly supported weak derivatives as tempered distributions

Compact support is required only almost everywhere. A cutoff equal to one
near the common compact support extends the original real weak identity to
all smooth tests. Real and imaginary parts then identify the actual complex
tempered derivative. No classical derivative of the weak scalar is assumed.
-/

noncomputable section

open MeasureTheory Set Filter Function TemperedDistribution
open scoped ContDiff Topology SchwartzMap LineDeriv ENNReal

namespace SteklovLean.CompactWeakSchwartz

open WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Compact support of the two weak fields permits every smooth real test. -/
theorem integral_smooth {μ : Measure E} [μ.IsAddHaarMeasure]
    {f g : E → ℝ} {v : E} {K : Set E} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂μ, x ∉ K → f x = 0 ∧ g x = 0)
    (hw : HasWeakLineDerivAt μ f g v) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x, f x * fderiv ℝ φ x v ∂μ = -∫ x, g x * φ x ∂μ := by
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
  let χ : ContDiffBump (0 : E) :=
    { rIn := r, rOut := r + 1, rIn_pos := hr, rIn_lt_rOut := by linarith }
  have he (x : E) (hx : x ∈ K) : (fun y ↦ χ y * φ y) =ᶠ[𝓝 x] φ := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (hKr hx)] with y hy
    simp only [Pi.one_apply] at hy
    rw [hy, one_mul]
  have H := hw (fun x ↦ χ x * φ x) (χ.contDiff.mul hφ) χ.hasCompactSupport.mul_right
  have hleft : (∫ x, f x * fderiv ℝ (fun y ↦ χ y * φ y) x v ∂μ) =
      ∫ x, f x * fderiv ℝ φ x v ∂μ := by
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    by_cases h : x ∈ K
    · rw [(he x h).fderiv_eq]
    · simp [(hx h).1]
  have hright : (∫ x, g x * (χ x * φ x) ∂μ) = ∫ x, g x * φ x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    by_cases h : x ∈ K
    · rw [(he x h).eq_of_nhds]
    · simp [(hx h).2]
  rwa [hleft, hright] at H

/-- An L2 real field, complexified without changing its values. -/
def complexDistribution {f : E → ℝ} (hf : MemLp f 2 (volume : Measure E)) : 𝓢'(E, ℂ) :=
  ((hf.ofReal.toLp (fun x ↦ (f x : ℂ)) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))

theorem complexDistribution_apply {f : E → ℝ} (hf : MemLp f 2 (volume : Measure E))
    (φ : 𝓢(E, ℂ)) :
    complexDistribution hf φ = ∫ x, φ x * (f x : ℂ) := by
  rw [complexDistribution, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(show MemLp (fun x ↦ (f x : ℂ)) 2 volume from hf.ofReal).coeFn_toLp] with x hx
  simp only [hx, smul_eq_mul]

/-- The original weak derivative becomes the actual tempered derivative. -/
theorem lineDeriv_complexDistribution {f g : E → ℝ} {v : E} {K : Set E}
    (hf : MemLp f 2 (volume : Measure E)) (hg : MemLp g 2 (volume : Measure E))
    (hK : IsCompact K) (hz : ∀ᵐ x, x ∉ K → f x = 0 ∧ g x = 0)
    (hw : HasWeakLineDerivAt volume f g v) :
    ∂_{v} (complexDistribution hf) = complexDistribution hg := by
  ext φ
  rw [TemperedDistribution.lineDerivOp_apply_apply, complexDistribution_apply,
    complexDistribution_apply]
  have hi0 : Integrable (fun x ↦ φ x * (g x : ℂ)) :=
    (φ.memLp 2 volume).integrable_mul hg.ofReal
  have hi1 : Integrable (fun x ↦ (∂_{v} φ) x * (f x : ℂ)) :=
    ((∂_{v} φ).memLp 2 volume).integrable_mul hf.ofReal
  simp only [neg_apply, neg_mul, integral_neg]
  apply Complex.ext
  · change -(Complex.reCLM (∫ x, (∂_{v} φ) x * (f x : ℂ))) =
      Complex.reCLM (∫ x, φ x * (g x : ℂ))
    rw [← Complex.reCLM.integral_comp_comm hi1,
      ← Complex.reCLM.integral_comp_comm hi0]
    have H := integral_smooth (φ := fun x ↦ (φ x).re) hK hz hw
      (Complex.reCLM.contDiff.comp φ.smooth')
    have hd (x : E) : fderiv ℝ (fun y ↦ (φ y).re) x v = ((∂_{v} φ) x).re := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
        (Complex.reCLM.hasFDerivAt.comp x (φ.hasFDerivAt x)).fderiv
    simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, sub_zero, hd, mul_comm, neg_neg] using congrArg Neg.neg H
  · change -(Complex.imCLM (∫ x, (∂_{v} φ) x * (f x : ℂ))) =
      Complex.imCLM (∫ x, φ x * (g x : ℂ))
    rw [← Complex.imCLM.integral_comp_comm hi1,
      ← Complex.imCLM.integral_comp_comm hi0]
    have H := integral_smooth (φ := fun x ↦ (φ x).im) hK hz hw
      (Complex.imCLM.contDiff.comp φ.smooth')
    have hd (x : E) : fderiv ℝ (fun y ↦ (φ y).im) x v = ((∂_{v} φ) x).im := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
        (Complex.imCLM.hasFDerivAt.comp x (φ.hasFDerivAt x)).fderiv
    simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, zero_add, add_zero, hd, mul_comm, neg_neg] using congrArg Neg.neg H

end SteklovLean.CompactWeakSchwartz

/-- info: 'SteklovLean.CompactWeakSchwartz.integral_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeakSchwartz.integral_smooth

/-- info: 'SteklovLean.CompactWeakSchwartz.complexDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeakSchwartz.complexDistribution

/-- info: 'SteklovLean.CompactWeakSchwartz.complexDistribution_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeakSchwartz.complexDistribution_apply

/-- info: 'SteklovLean.CompactWeakSchwartz.lineDeriv_complexDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeakSchwartz.lineDeriv_complexDistribution
