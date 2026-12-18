module

public import SteklovLean.WeakDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace SteklovLean.WeakMixedDerivativeRecovery
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mixed constant-direction derivatives commute for smooth tests. -/
theorem test_commute (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (v w x : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x w =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y w) x v := by
  have hdreg : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x := hdreg.differentiable one_ne_zero x
  rw [fderiv_clm_apply hd (differentiableAt_const v), fderiv_clm_apply hd (differentiableAt_const w)]
  simpa using (hφ.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq w v

variable [MeasurableSpace E]

/-- The two first weak readings of one scalar satisfy the mixed test identity. -/
theorem curl (μ : Measure E) {f g₀ g₁ : E → ℝ} {v w : E} {U : Set E}
    (h₀ : WeakDeriv.HasWeakLineDerivAtOn μ f g₀ v U)
    (h₁ : WeakDeriv.HasWeakLineDerivAtOn μ f g₁ w U)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    (∫ x, g₀ x*fderiv ℝ φ x w ∂μ) = (∫ x, g₁ x*fderiv ℝ φ x v ∂μ) := by
  have ha := h₀ (fun x ↦ fderiv ℝ φ x w)
    (EuclideanClosable.contDiff_fderiv_apply hφ w) (hc.fderiv_apply ℝ w)
    ((tsupport_fderiv_apply_subset ℝ w).trans hs)
  have hb := h₁ (fun x ↦ fderiv ℝ φ x v)
    (EuclideanClosable.contDiff_fderiv_apply hφ v) (hc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  simp_rw [test_commute φ hφ w v] at ha
  linarith

/-- Recover the opposite mixed weak derivative from both first readings and
one mixed derivative, keeping genuine compact-local L2 of the recovered pair. -/
theorem recover (μ : Measure E) {f g₀ g₁ H : E → ℝ} {v w : E} {U : Set E}
    (h₀ : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 μ f g₀ v U)
    (h₁ : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 μ f g₁ w U)
    (hH : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 μ g₀ H w U) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 μ g₁ H v U := by
  refine ⟨?_, ?_⟩
  · intro φ hφ hc hs
    rw [← curl μ h₀.1 h₁.1 φ hφ hc hs]
    exact hH.1 φ hφ hc hs
  · intro K hK hKU
    exact ⟨(h₁.2 K hK hKU).2, (hH.2 K hK hKU).2⟩

end SteklovLean.WeakMixedDerivativeRecovery

/-- info: 'SteklovLean.WeakMixedDerivativeRecovery.test_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakMixedDerivativeRecovery.test_commute

/-- info: 'SteklovLean.WeakMixedDerivativeRecovery.curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakMixedDerivativeRecovery.curl

/-- info: 'SteklovLean.WeakMixedDerivativeRecovery.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakMixedDerivativeRecovery.recover
