module

public import SteklovLean.BoundaryIntervalPoincare
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SteklovLean.BoundaryStripPoincare

private theorem continuous_normal_integral (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (R : ℝ) (hR : 0 ≤ R) : Continuous (fun t ↦ ∫ x in 0..R, g (x,t)) := by
  simp only [intervalIntegral.integral_of_le hR, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous
    (f := fun t x ↦ g (x,t)) (hg.comp continuous_swap) isCompact_Icc

/-- On a fixed boundary rectangle, zero trace controls the actual scalar L2
mass by the normal derivative energy, with no support restriction elsewhere. -/
theorem integral_sq_le (R a b : ℝ) (hR : 0 ≤ R) (hab : a ≤ b)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hzero : ∀ t ∈ Icc a b, f (0,t) = 0) :
    (∫ t in a..b, ∫ x in 0..R, (f (x,t))^2) ≤
      4 * R^2 * ∫ t in a..b, ∫ x in 0..R, (fderiv ℝ f (x,t) (1,0))^2 := by
  have hd : Continuous (fun p ↦ fderiv ℝ f p (1,0)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hv := continuous_normal_integral (fun p ↦ (f p)^2) (hf.continuous.pow 2) R hR
  have he := continuous_normal_integral (fun p ↦ (fderiv ℝ f p (1,0))^2) (hd.pow 2) R hR
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab (hv.intervalIntegrable a b)
    ((he.const_mul (4 * R^2)).intervalIntegrable a b) (fun t ht ↦ by
      have hs : ContDiff ℝ 1 (fun x ↦ f (x,t)) :=
        hf.comp (contDiff_id.prodMk contDiff_const)
      have hder (x : ℝ) : deriv (fun x ↦ f (x,t)) x = fderiv ℝ f (x,t) (1,0) := by
        exact (((hf.differentiable one_ne_zero) (x,t)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv
      have h := BoundaryIntervalPoincare.integral_sq_le R hR (fun x ↦ f (x,t)) hs (hzero t ht)
      simpa only [hder] using h)
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono
end SteklovLean.BoundaryStripPoincare

/-- info: 'SteklovLean.BoundaryStripPoincare.integral_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryStripPoincare.integral_sq_le
