module

public import SteklovLean.BoundaryIntervalPoincare
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SteklovLean.IntervalOscillation

private theorem integral_cauchy_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ p, f p * g p ∂μ)^2 ≤ (∫ p, (f p)^2 ∂μ) * ∫ p, (g p)^2 ∂μ := by
  have hi (u v : X → ℝ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      inner ℝ (hu.toLp u) (hv.toLp v) = ∫ p, u p * v p ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with p hp hq
    simp only [hp, hq, RCLike.inner_apply, conj_trivial]
    ring
  have h := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  rw [hi f g hf hg, hi f f hf hf, hi g g hg hg] at h
  simpa only [pow_two] using h

/-- The oscillation from the left endpoint is controlled by the actual
integrated derivative energy, not by a supplied Lipschitz constant. -/
theorem sub_zero_sq_le (x : ℝ) (hx : 0 ≤ x) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (f x - f 0)^2 ≤ x * ∫ t in 0..x, (deriv f t)^2 := by
  let μ := volume.restrict (Icc 0 x)
  have hmem (v : ℝ → ℝ) (hv : Continuous v) : MemLp v 2 μ :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).2
      ((hv.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have h := integral_cauchy_sq μ (deriv f) (fun _ ↦ 1)
    (hmem _ hf.continuous_deriv_one) (hmem _ continuous_const)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ ((hf.differentiable one_ne_zero) t).hasDerivAt)
    (hf.continuous_deriv_one.intervalIntegrable 0 x)
  have hm : μ.real univ = x := by
    simp [μ, Measure.real, Real.volume_Icc, hx]
  simp only [mul_one, one_pow, integral_const, smul_eq_mul, mul_one, hm] at h
  have heq (v : ℝ → ℝ) : (∫ t, v t ∂μ) = ∫ t in 0..x, v t := by
    simp only [μ, intervalIntegral.integral_of_le hx, integral_Icc_eq_integral_Ioc]
  rw [heq, heq, hft] at h
  simpa only [mul_comm] using h

/-- Every pair of points in a fixed interval has oscillation bounded by the
energy on that interval. No boundary value assumption is used. -/
theorem sub_sq_le (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {x y : ℝ} (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R) :
    (f x - f y)^2 ≤ 4 * R * ∫ t in 0..R, (deriv f t)^2 := by
  have he (z : ℝ) (hz : z ∈ Icc 0 R) :
      (f z - f 0)^2 ≤ R * ∫ t in 0..R, (deriv f t)^2 := by
    have hs : (∫ t in 0..z, (deriv f t)^2) ≤ ∫ t in 0..R, (deriv f t)^2 := by
      simp only [intervalIntegral.integral_of_le hz.1, intervalIntegral.integral_of_le hR]
      exact setIntegral_mono_set ((hf.continuous_deriv_one.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall (fun t ↦ sq_nonneg _))
        (Filter.Eventually.of_forall (Ioc_subset_Ioc le_rfl hz.2))
    exact (sub_zero_sq_le z hz.1 f hf).trans
      ((mul_le_mul_of_nonneg_left hs hz.1).trans
        (mul_le_mul_of_nonneg_right hz.2
          (intervalIntegral.integral_nonneg hR (fun t _ ↦ sq_nonneg _))))
  nlinarith [he x hx, he y hy, sq_nonneg ((f x - f 0) + (f y - f 0))]

end SteklovLean.IntervalOscillation

/-- info: 'SteklovLean.IntervalOscillation.sub_zero_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntervalOscillation.sub_zero_sq_le

/-- info: 'SteklovLean.IntervalOscillation.sub_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntervalOscillation.sub_sq_le
