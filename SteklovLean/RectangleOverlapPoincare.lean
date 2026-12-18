module

public import SteklovLean.IntervalOverlapPoincare
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SteklovLean.RectangleOverlapPoincare

private theorem continuous_integral (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (a b : ℝ) (hab : a ≤ b) : Continuous (fun t ↦ ∫ x in a..b, g (x,t)) := by
  simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous
    (f := fun t x ↦ g (x,t)) (hg.comp continuous_swap) isCompact_Icc

private theorem strip_bound (R a b c d : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ R) (hcd : c ≤ d) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ t in c..d, ∫ x in 0..R, (f (x,t))^2) ≤
      8*R^2 * (∫ t in c..d, ∫ x in 0..R, (fderiv ℝ f (x,t) (1,0))^2) +
      (2*R/(b-a)) * ∫ t in c..d, ∫ x in a..b, (f (x,t))^2 := by
  have hR : 0 ≤ R := le_trans ha (le_trans hab.le hb)
  have hd : Continuous (fun p ↦ fderiv ℝ f p (1,0)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hv := continuous_integral _ (hf.continuous.pow 2) 0 R hR
  have he := continuous_integral _ (hd.pow 2) 0 R hR
  have ho := continuous_integral _ (hf.continuous.pow 2) a b hab.le
  have hiE : IntervalIntegrable (fun t ↦ 8*R^2 * ∫ x in 0..R,
      (fderiv ℝ f (x,t) (1,0))^2) volume c d := (he.const_mul _).intervalIntegrable c d
  have hiO : IntervalIntegrable (fun t ↦ (2*R/(b-a)) * ∫ x in a..b,
      (f (x,t))^2) volume c d := (ho.const_mul _).intervalIntegrable c d
  have H := intervalIntegral.integral_mono_on (μ := volume) hcd
    (hv.intervalIntegrable c d) (hiE.add hiO) (fun t _ ↦ by
      have hs : ContDiff ℝ 1 (fun x ↦ f (x,t)) := hf.comp (contDiff_id.prodMk contDiff_const)
      have hder (x : ℝ) : deriv (fun x ↦ f (x,t)) x = fderiv ℝ f (x,t) (1,0) :=
        (((hf.differentiable one_ne_zero) (x,t)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv
      simpa only [hder, Pi.pow_apply] using IntervalOverlapPoincare.mass_le R a b ha hab hb (fun x ↦ f (x,t)) hs)
  rw [intervalIntegral.integral_add hiE hiO, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at H
  exact H

/-- Energy in the rectangle and scalar mass on a positive-area subrectangle
control the full scalar mass. The two derivative directions are literal
partial derivatives, and no zero trace or supplied Poincare bound is assumed. -/
theorem mass_le (R S a b c d : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ R)
    (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ S)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ t in 0..S, ∫ x in 0..R, (f (x,t))^2) ≤
      8*R^2 * (∫ t in 0..S, ∫ x in 0..R, (fderiv ℝ f (x,t) (1,0))^2) +
      (2*R/(b-a)) *
        (8*S^2 * (∫ x in a..b, ∫ t in 0..S, (fderiv ℝ f (x,t) (0,1))^2) +
          (2*S/(d-c)) * ∫ x in a..b, ∫ t in c..d, (f (x,t))^2) := by
  have hR : 0 ≤ R := le_trans ha (le_trans hab.le hb)
  have hS : 0 ≤ S := le_trans hc (le_trans hcd.le hd)
  have H := strip_bound R a b 0 S ha hab hb hS f hf
  have hf' : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f (p.2,p.1)) := hf.comp (contDiff_snd.prodMk contDiff_fst)
  have H' := strip_bound S c d a b hc hcd hd hab.le (fun p : ℝ × ℝ ↦ f (p.2,p.1)) hf'
  have hder (z : ℝ × ℝ) : fderiv ℝ (fun p : ℝ × ℝ ↦ f (p.2,p.1)) z (1,0) =
      fderiv ℝ f (z.2,z.1) (0,1) := by
    have hswap : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.2,p.1))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
      hasFDerivAt_snd.prodMk hasFDerivAt_fst
    have ht := ((hf.differentiable one_ne_zero) (z.2,z.1)).hasFDerivAt.comp z hswap
    change fderiv ℝ (f ∘ (fun p : ℝ × ℝ ↦ (p.2,p.1))) z (1,0) = _
    rw [ht.fderiv]
    rfl
  simp only [hder] at H'
  have hswap : (∫ t in 0..S, ∫ x in a..b, (f (x,t))^2) =
      ∫ x in a..b, ∫ t in 0..S, (f (x,t))^2 := by
    have hi : Integrable (fun p : ℝ × ℝ ↦ (f p)^2)
        ((volume.restrict (Icc a b)).prod (volume.restrict (Icc 0 S))) := by
      rw [Measure.prod_restrict]
      exact (hf.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have ht := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
    simpa only [intervalIntegral.integral_of_le hS, intervalIntegral.integral_of_le hab.le,
      integral_Icc_eq_integral_Ioc] using ht
  rw [hswap] at H
  apply H.trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left H' (show 0 ≤ 2*R/(b-a) by positivity)

end SteklovLean.RectangleOverlapPoincare

/-- info: 'SteklovLean.RectangleOverlapPoincare.mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RectangleOverlapPoincare.mass_le
