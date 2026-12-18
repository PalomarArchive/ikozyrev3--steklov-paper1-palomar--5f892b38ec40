module

public import SteklovLean.AnalyticRemainderExtension

@[expose] public section

/-! # Quantitative bounds from actual vanishing analytic jets

Compactness bounds the genuine derivative. The mean value inequality on
actual closed balls then converts vanishing values and differentials into
linear and quadratic norm bounds, including at the center.
-/
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace SteklovLean.AnalyticZeroJetBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An analytic map vanishing at zero obeys a linear bound on every strictly
smaller positive closed disk, with a constant obtained from its true derivative. -/
theorem exists_linear_bound {f : ℂ → E} {R ρ : ℝ}
    (hf : AnalyticOnNhd ℝ f (ball 0 R)) (hf0 : f 0 = 0) (hρ : 0 < ρ) (hρR : ρ < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall 0 ρ, ‖f z‖ ≤ C * ‖z‖ := by
  have hfa := hf.fderiv_of_isOpen isOpen_ball
  have hc : ContinuousOn (fderiv ℝ f) (closedBall 0 ρ) := fun z hz ↦
    (hfa z (closedBall_subset_ball hρR hz)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hc
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hd (z : ℂ) (hz : z ∈ closedBall 0 ρ) : ‖fderiv ℝ f z‖ ≤ C :=
    (hB z hz).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro z hz
  have h := (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hf w (closedBall_subset_ball hρR hw)).differentiableAt) hd
    (mem_closedBall_self hρ.le) hz
  simpa only [hf0, sub_zero] using h

/-- An actual zero first jet yields a quadratic value bound and a linear
bound for the genuine first differential on a fixed smaller closed disk. -/
theorem exists_quadratic_bound {f : ℂ → E} {R ρ : ℝ}
    (hf : AnalyticOnNhd ℝ f (ball 0 R)) (hf0 : f 0 = 0)
    (hd0 : fderiv ℝ f 0 = 0) (hρ : 0 < ρ) (hρR : ρ < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall 0 ρ,
      ‖f z‖ ≤ C * ‖z‖ ^ 2 ∧ ‖fderiv ℝ f z‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC, hd⟩ := exists_linear_bound (hf.fderiv_of_isOpen isOpen_ball) hd0 hρ hρR
  refine ⟨C, hC, ?_⟩
  intro z hz
  have hzρ : ‖z‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hsub : closedBall (0 : ℂ) ‖z‖ ⊆ closedBall 0 ρ := closedBall_subset_closedBall hzρ
  have hbound (w : ℂ) (hw : w ∈ closedBall 0 ‖z‖) : ‖fderiv ℝ f w‖ ≤ C * ‖z‖ :=
    (hd w (hsub hw)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall, dist_zero_right] using hw) hC)
  have h := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hf w (closedBall_subset_ball hρR (hsub hw))).differentiableAt)
    hbound (mem_closedBall_self (norm_nonneg z)) (by simp : z ∈ closedBall 0 ‖z‖)
  refine ⟨?_, hd z hz⟩
  simpa only [hf0, sub_zero, pow_two, mul_assoc] using h

/-- An actual vanishing zero, first and second jet yields a cubic value bound
and a quadratic bound for the genuine first differential on a fixed smaller
closed disk. The extra hypothesis `hd20` is a genuine second-order condition:
it is not implied by `hf0` and `hd0` alone, and is not established for every
analytic zero-jet map appearing in this project (in particular it remains
open for the physical chart correction in `RegularEndPhysicalAsymptotics`;
see the accompanying agent report). -/
theorem exists_cubic_bound {f : ℂ → E} {R ρ : ℝ}
    (hf : AnalyticOnNhd ℝ f (ball 0 R)) (hf0 : f 0 = 0)
    (hd0 : fderiv ℝ f 0 = 0) (hd20 : fderiv ℝ (fderiv ℝ f) 0 = 0)
    (hρ : 0 < ρ) (hρR : ρ < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall 0 ρ,
      ‖f z‖ ≤ C * ‖z‖ ^ 3 ∧ ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨C, hC, hd⟩ :=
    exists_quadratic_bound (hf.fderiv_of_isOpen isOpen_ball) hd0 hd20 hρ hρR
  refine ⟨C, hC, ?_⟩
  intro z hz
  have hzρ : ‖z‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hsub : closedBall (0 : ℂ) ‖z‖ ⊆ closedBall 0 ρ := closedBall_subset_closedBall hzρ
  have hbound (w : ℂ) (hw : w ∈ closedBall 0 ‖z‖) : ‖fderiv ℝ f w‖ ≤ C * ‖z‖ ^ 2 :=
    (hd w (hsub hw)).1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [mem_closedBall, dist_zero_right] using hw) 2) hC)
  have h := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hf w (closedBall_subset_ball hρR (hsub hw))).differentiableAt)
    hbound (mem_closedBall_self (norm_nonneg z)) (by simp : z ∈ closedBall 0 ‖z‖)
  refine ⟨?_, (hd z hz).1⟩
  simpa only [hf0, sub_zero, pow_succ, mul_assoc] using h

end SteklovLean.AnalyticZeroJetBounds

/-- info: 'SteklovLean.AnalyticZeroJetBounds.exists_linear_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AnalyticZeroJetBounds.exists_linear_bound

/-- info: 'SteklovLean.AnalyticZeroJetBounds.exists_quadratic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AnalyticZeroJetBounds.exists_quadratic_bound

/-- info: 'SteklovLean.AnalyticZeroJetBounds.exists_cubic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AnalyticZeroJetBounds.exists_cubic_bound
