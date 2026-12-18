module

public import SteklovLean.LocalRectanglePoincare

@[expose] public section

/-! # Local energy control with a nonzero boundary trace

The normal fundamental theorem of calculus retains the boundary value.
After integration along the boundary this controls the interior L2 mass by
normal gradient energy and boundary L2 mass, without a Dirichlet condition.
-/

noncomputable section
open MeasureTheory Set Filter

namespace SteklovLean.BoundaryRobinPoincare

/-- The one-dimensional energy estimate retains the actual boundary value. -/
theorem interval_sq_le (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) :
    (∫ x in 0..R, (f x)^2) ≤
      2 * R * (f 0)^2 + 4 * R^2 * ∫ x in 0..R, (deriv f x)^2 := by
  have hd := hf.continuous_deriv_one
  have hc : Continuous (fun x ↦ -(f x)^2 + 2 * (R-x) * f x * deriv f x) := by fun_prop
  have hder (x : ℝ) : HasDerivAt (fun x ↦ (R-x) * (f x)^2)
      (-(f x)^2 + 2 * (R-x) * f x * deriv f x) x := by
    convert ((hasDerivAt_const x R).sub (hasDerivAt_id x)).mul
      (((hf.differentiable one_ne_zero) x).hasDerivAt.pow 2) using 1 <;>
      (first | rfl | (simp only [Pi.sub_apply, Pi.pow_apply, id_eq]; ring))
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hder x) (hc.intervalIntegrable 0 R)
  have hn : IntervalIntegrable (fun x ↦ -(f x)^2) volume 0 R :=
    (show Continuous (fun x ↦ -(f x)^2) by fun_prop).intervalIntegrable 0 R
  have hm : IntervalIntegrable (fun x ↦ 2 * (R-x) * f x * deriv f x) volume 0 R :=
    (show Continuous (fun x ↦ 2 * (R-x) * f x * deriv f x) by fun_prop).intervalIntegrable 0 R
  have hi : (∫ x in 0..R, (f x)^2) =
      R * (f 0)^2 + ∫ x in 0..R, 2 * (R-x) * f x * deriv f x := by
    rw [intervalIntegral.integral_add hn hm, intervalIntegral.integral_neg] at hft
    simp only [sub_self, zero_mul, sub_zero, zero_sub] at hft
    linarith
  have hb := intervalIntegral.integral_mono_on hR hm
    (show IntervalIntegrable (fun x ↦ (f x)^2 / 2 + 2 * R^2 * (deriv f x)^2) volume 0 R from
      (show Continuous (fun x ↦ (f x)^2 / 2 + 2 * R^2 * (deriv f x)^2) by fun_prop).intervalIntegrable 0 R)
    (fun x hx ↦ by
      have hs : (R-x)^2 ≤ R^2 := sq_le_sq₀ (sub_nonneg.mpr hx.2) hR |>.mpr (by linarith [hx.1])
      have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg (deriv f x))
      nlinarith [sq_nonneg (f x - 2 * (R-x) * deriv f x)])
  have hl : IntervalIntegrable (fun x ↦ (f x)^2 / 2) volume 0 R :=
    (show Continuous (fun x ↦ (f x)^2 / 2) by fun_prop).intervalIntegrable 0 R
  have hr : IntervalIntegrable (fun x ↦ 2 * R^2 * (deriv f x)^2) volume 0 R :=
    (show Continuous (fun x ↦ 2 * R^2 * (deriv f x)^2) by fun_prop).intervalIntegrable 0 R
  rw [intervalIntegral.integral_add hl hr,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at hb
  linarith

private theorem continuous_normal_integral (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (R : ℝ) (hR : 0 ≤ R) : Continuous (fun t ↦ ∫ x in 0..R, g (x,t)) := by
  simp only [intervalIntegral.integral_of_le hR, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous
    (f := fun t x ↦ g (x,t)) (hg.comp continuous_swap) isCompact_Icc

/-- Integrating the normal estimate gives the genuine lower-edge trace term. -/
theorem strip_sq_le (R a b : ℝ) (hR : 0 ≤ R) (hab : a ≤ b)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ t in a..b, ∫ x in 0..R, (f (x,t))^2) ≤
      2 * R * (∫ t in a..b, (f (0,t))^2) +
      4 * R^2 * ∫ t in a..b, ∫ x in 0..R, (fderiv ℝ f (x,t) (1,0))^2 := by
  have hd : Continuous (fun p ↦ fderiv ℝ f p (1,0)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hv := continuous_normal_integral (fun p ↦ (f p)^2) (hf.continuous.pow 2) R hR
  have he := continuous_normal_integral (fun p ↦ (fderiv ℝ f p (1,0))^2) (hd.pow 2) R hR
  have ht : Continuous (fun t ↦ (f (0,t))^2) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab (hv.intervalIntegrable a b)
    (((ht.const_mul (2 * R)).add (he.const_mul (4 * R^2))).intervalIntegrable a b)
    (fun t _ ↦ by
      have hs : ContDiff ℝ 1 (fun x ↦ f (x,t)) :=
        hf.comp (contDiff_id.prodMk contDiff_const)
      have hder (x : ℝ) : deriv (fun x ↦ f (x,t)) x = fderiv ℝ f (x,t) (1,0) := by
        exact (((hf.differentiable one_ne_zero) (x,t)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv
      simpa only [hder, Pi.add_apply] using interval_sq_le R hR (fun x ↦ f (x,t)) hs)
  simp only [Pi.add_apply] at hmono
  rw [intervalIntegral.integral_add ((ht.const_mul (2 * R)).intervalIntegrable a b)
      ((he.const_mul (4 * R^2)).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  exact hmono

/-- A scalar C1 only near the closed rectangle satisfies the same estimate
with actual restricted product and line measures. -/
theorem rectangle_sq_le (R a b : ℝ) (hR : 0 ≤ R) (hab : a ≤ b)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hKU : (Icc 0 R).prod (Icc a b) ⊆ U)
    (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    (∫ p in (Icc 0 R).prod (Icc a b), (f p)^2) ≤
      2 * R * (∫ t in Icc a b, (f (0,t))^2) +
      4 * R^2 * ∫ p in (Icc 0 R).prod (Icc a b), (fderiv ℝ f p (1,0))^2 := by
  let K := (Icc 0 R).prod (Icc a b)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨g, hg, _, heq⟩ := LocalC1ScalarExtension.exists_extension hK hU hKU hf
  have hgder : Continuous (fun p ↦ fderiv ℝ g p (1,0)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hiter (v : ℝ × ℝ → ℝ) (hv : Continuous v) :
      (∫ p in K, v p) = ∫ t in a..b, ∫ x in 0..R, v (x,t) := by
    have hmeasure : (volume.restrict (Icc (0 : ℝ) R)).prod
        (volume.restrict (Icc a b)) = (volume : Measure (ℝ × ℝ)).restrict K := by
      rw [Measure.prod_restrict]
      rfl
    have hi : IntegrableOn v K volume := hv.continuousOn.integrableOn_compact hK
    change Integrable v (volume.restrict K) at hi
    rw [← hmeasure] at hi
    rw [← hmeasure, integral_prod_symm _ hi]
    simp only [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hab,
      integral_Icc_eq_integral_Ioc]
  have H := strip_sq_le R a b hR hab g hg
  rw [← hiter (fun p ↦ (g p)^2) (hg.continuous.pow 2),
    ← hiter (fun p ↦ (fderiv ℝ g p (1,0))^2) (hgder.pow 2),
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at H
  have hv : (∫ p in K, (g p)^2) = ∫ p in K, (f p)^2 :=
    setIntegral_congr_fun hK.measurableSet
      (fun p hp ↦ congrArg (fun z : ℝ ↦ z^2) (heq p hp).eq_of_nhds)
  have hd : (∫ p in K, (fderiv ℝ g p (1,0))^2) =
      ∫ p in K, (fderiv ℝ f p (1,0))^2 := by
    apply setIntegral_congr_fun hK.measurableSet
    intro p hp
    change (fderiv ℝ g p (1,0))^2 = (fderiv ℝ f p (1,0))^2
    rw [(heq p hp).fderiv_eq]
  have ht : (∫ t in Icc a b, (g (0,t))^2) = ∫ t in Icc a b, (f (0,t))^2 :=
    setIntegral_congr_fun measurableSet_Icc
      (fun t ht ↦ congrArg (fun z : ℝ ↦ z^2) (heq (0,t) ⟨⟨le_rfl,hR⟩,ht⟩).eq_of_nhds)
  rw [hv, hd, ht] at H
  exact H

end SteklovLean.BoundaryRobinPoincare

/-- info: 'SteklovLean.BoundaryRobinPoincare.interval_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryRobinPoincare.interval_sq_le

/-- info: 'SteklovLean.BoundaryRobinPoincare.strip_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryRobinPoincare.strip_sq_le

/-- info: 'SteklovLean.BoundaryRobinPoincare.rectangle_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryRobinPoincare.rectangle_sq_le
