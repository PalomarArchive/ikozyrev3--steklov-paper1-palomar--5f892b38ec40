module

public import SteklovLean.MeyersSerrin
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-! # Smooth approximation of compact C1 tests inside their open test domain
The sequence is an actual convolution, with one common compact support inside
the original domain and L2 convergence of the value and every first direction.
-/
noncomputable section
open MeasureTheory Set Filter Function Metric ContinuousLinearMap
open scoped Topology ContDiff ENNReal Convolution Pointwise

namespace SteklovLean.WeakC1TestApprox
open WeakDeriv EuclideanClosable MeyersSerrin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A convolution supported in a small ball enlarges support only by the
corresponding closed thickening. -/
theorem tsupport_bump_convolution_subset {f : E → ℝ}
    (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : φ.rOut ≤ r) :
    tsupport (convolution f (φ.normed μ) (lsmul ℝ ℝ) μ) ⊆
      cthickening r (tsupport f) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (lsmul ℝ ℝ) hx
  rw [φ.support_normed_eq] at hb
  apply closedBall_subset_cthickening (subset_tsupport f ha) r
  simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using
    (show ‖b‖ ≤ r from (by simpa only [mem_ball, dist_zero_right] using hb : ‖b‖ < φ.rOut).le.trans hr)

/-- Every compact C1 test in an open domain has actual smooth approximants
with common compact support there, converging in L2 in all first directions. -/
theorem exists_approx {φ : E → ℝ} {U : Set E}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hU : IsOpen U) (hφU : tsupport φ ⊆ U) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ tsupport φ ⊆ K ∧
      ∃ s : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ ∞ (s n) ∧ tsupport (s n) ⊆ K) ∧
        Tendsto (fun n ↦ eLpNorm (fun x ↦ s n x - φ x) 2 μ) atTop (𝓝 0) ∧
        ∀ v : E, Tendsto (fun n ↦ eLpNorm
          (fun x ↦ fderiv ℝ (s n) x v - fderiv ℝ φ x v) 2 μ) atTop (𝓝 0) := by
  obtain ⟨r, hr, hrU⟩ := hφc.exists_cthickening_subset_open hU hφU
  let ψ : ℕ → ContDiffBump (0 : E) := fun n ↦
    Mollify.stdBump ⟨r / ((n : ℝ) + 1), show 0 < r / ((n : ℝ) + 1) by positivity⟩
  have hψr (n : ℕ) : (ψ n).rOut ≤ r := by
    change r / ((n : ℝ) + 1) ≤ r
    exact div_le_self hr.le (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hψlim : Tendsto (fun n ↦ (ψ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 1)) atTop (𝓝 0)
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r
  have hf := hφ.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2) hφc
  let s : ℕ → E → ℝ := fun n ↦ convolution φ ((ψ n).normed μ) (lsmul ℝ ℝ) μ
  refine ⟨cthickening r (tsupport φ), hφc.cthickening, hrU,
    self_subset_cthickening (tsupport φ), s, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(ψ n).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ)
      (hf.locallyIntegrable one_le_two) (ψ n).contDiff_normed,
      tsupport_bump_convolution_subset μ (ψ n) (hψr n)⟩
  · have ht := Mollify.tendsto_eLpNorm_bump_convolution_sub hψlim hf
    simpa only [s, ← convolution_comm_real φ, Pi.sub_def] using ht
  · intro v
    have hd : Continuous (fun x ↦ fderiv ℝ φ x v) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hw := hasWeakLineDerivAt_of_differentiable (μ := μ) v
      (hφ.differentiable one_ne_zero) hφ.continuous hd
    have ht := tendsto_eLpNorm_fderiv_bump_convolution hψlim
      (hf.locallyIntegrable one_le_two) hw
      (hd.memLp_of_hasCompactSupport (hasCompactSupport_fderiv_apply hφc v))
    simpa only [s, Pi.sub_def] using ht

end SteklovLean.WeakC1TestApprox

/-- info: 'SteklovLean.WeakC1TestApprox.tsupport_bump_convolution_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1TestApprox.tsupport_bump_convolution_subset

/-- info: 'SteklovLean.WeakC1TestApprox.exists_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1TestApprox.exists_approx
