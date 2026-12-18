module

public import SteklovLean.PlaneDifferenceIntegration
public import SteklovLean.BoundaryIntervalPoincare
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace SteklovLean.PlaneDifferenceSegment
open PlaneDifferenceIntegration

/-- The square of an average over the unit interval is bounded by the average
of the square, derived from the nonnegative variance. -/
theorem average_sq (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ t in (0 : ℝ)..1, g t)^2 ≤ ∫ t in (0 : ℝ)..1, (g t)^2 := by
  let m := ∫ t in (0 : ℝ)..1, g t
  have hn : 0 ≤ ∫ t in (0 : ℝ)..1, (g t - m)^2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ ↦ sq_nonneg _)
  have he : (fun t ↦ (g t - m)^2) = fun t ↦ (g t)^2 - (2*m) * g t + m^2 := by
    funext t
    ring
  have hsq : IntervalIntegrable (fun t ↦ (g t)^2) volume 0 1 := (hg.pow 2).intervalIntegrable 0 1
  have hm : IntervalIntegrable (fun t ↦ (2*m)*g t) volume 0 1 := (hg.const_mul (2*m)).intervalIntegrable 0 1
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ m^2) volume 0 1 := continuous_const.intervalIntegrable 0 1
  rw [he, intervalIntegral.integral_add (hsq.sub hm) hconst,
    intervalIntegral.integral_sub hsq hm,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hn
  simp only [sub_zero, one_smul] at hn
  change 0 ≤ (∫ t in (0 : ℝ)..1, (g t)^2) - (2*m)*m + m^2 at hn
  change m^2 ≤ _
  nlinarith

/-- Literal signed difference is the average of the actual directional derivative
on its segment. The interval remains [0,1] for either sign of the step. -/
theorem representation (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ 1 u)
    (x v : ℝ × ℝ) (h : ℝ) (hh : h ≠ 0) :
    quotient u v h x = ∫ t in (0 : ℝ)..1, fderiv ℝ u (x + (t*h) • v) v := by
  have hd : Continuous (fun t : ℝ ↦ fderiv ℝ u (x + (t*h) • v) v) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.comp
      (by fun_prop)
  have hpath (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + (t*h) • v) (h • v) t := by
    simpa only [one_mul, id_eq] using (((hasDerivAt_id t).mul_const h).smul_const v).const_add x
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ ↦ u (x + (t*h) • v))
      (h * fderiv ℝ u (x + (t*h) • v) v) t := by
    simpa only [map_smul, smul_eq_mul, Function.comp_def] using
      ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hpath t))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hder t) ((hd.const_mul h).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at he
  simp only [one_mul, zero_mul, zero_smul, add_zero] at he
  apply (div_eq_iff hh).mpr
  change u (x + h • v) - u x = _
  nlinarith [he]

/-- Pointwise squared differences have a segment derivative bound with no
factor growing as the step tends to zero. -/
theorem pointwise_sq (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ 1 u)
    (x v : ℝ × ℝ) (h : ℝ) :
    (quotient u v h x)^2 ≤ ∫ t in (0 : ℝ)..1, (fderiv ℝ u (x + (t*h) • v) v)^2 := by
  by_cases hh : h = 0
  · subst h
    simp only [quotient, div_zero, zero_pow (by decide : 2 ≠ 0)]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ ↦ sq_nonneg _)
  · rw [representation u hu x v h hh]
    apply average_sq
    exact ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp (by fun_prop)

/-- Uniform global squared L2 difference bound from the actual first directional
derivative. The function itself need not be globally L2, and the conclusion
includes genuine integrability of the squared difference. -/
theorem integral_sq (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ 1 u) (v : ℝ × ℝ)
    (hD : MemLp (fun x ↦ fderiv ℝ u x v) 2 volume) (h : ℝ) :
    Integrable (fun x ↦ (quotient u v h x)^2) volume ∧
    (∫ x, (quotient u v h x)^2) ≤ ∫ x, (fderiv ℝ u x v)^2 := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant)
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let F : ℝ × (ℝ × ℝ) → ℝ := fun z ↦ (fderiv ℝ u (z.2 + (z.1*h) • v) v)^2
  have hd : Continuous (fun x ↦ fderiv ℝ u x v) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hFc : Continuous F := (hd.comp (by fun_prop)).pow 2
  have hslice (t : ℝ) : Integrable (fun x ↦ F (t,x)) volume := by
    exact (hD.comp_measurePreserving (measurePreserving_add_right volume ((t*h) • v))).integrable_sq
  have he (t : ℝ) : (∫ x, F (t,x)) = ∫ x, (fderiv ℝ u x v)^2 :=
    integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ)))
      (fun x ↦ (fderiv ℝ u x v)^2) ((t*h) • v)
  have hprod : Integrable F (ν.prod volume) := by
    apply (integrable_prod_iff hFc.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hslice, ?_⟩
    have hn : (fun t ↦ ∫ x, ‖F (t,x)‖) = fun _ : ℝ ↦ ∫ x, (fderiv ℝ u x v)^2 := by
      funext t
      simpa only [F, Real.norm_eq_abs, abs_sq] using he t
    rw [hn]
    exact integrable_const _
  have hmean := hprod.integral_prod_right
  have hbound (x : ℝ × ℝ) : (quotient u v h x)^2 ≤ ∫ t, F (t,x) ∂ν := by
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      pointwise_sq u hu x v h
  have hq : Continuous (fun x ↦ (quotient u v h x)^2) := by
    unfold quotient
    fun_prop
  have hqi : Integrable (fun x ↦ (quotient u v h x)^2) volume :=
    hmean.mono' hq.aestronglyMeasurable (Filter.Eventually.of_forall (fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_sq] using hbound x))
  refine ⟨hqi, (integral_mono hqi hmean hbound).trans_eq ?_⟩
  rw [← integral_integral_swap hprod]
  simp_rw [he]
  norm_num [ν, integral_const, Measure.real]

end SteklovLean.PlaneDifferenceSegment

/-- info: 'SteklovLean.PlaneDifferenceSegment.average_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceSegment.average_sq

/-- info: 'SteklovLean.PlaneDifferenceSegment.representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceSegment.representation

/-- info: 'SteklovLean.PlaneDifferenceSegment.pointwise_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceSegment.pointwise_sq

/-- info: 'SteklovLean.PlaneDifferenceSegment.integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceSegment.integral_sq
