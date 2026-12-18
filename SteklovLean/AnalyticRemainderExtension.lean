module

public import SteklovLean.HarmonicPoleRemainder

@[expose] public section

/-! # The actual zero remainder is regular across the puncture

The constructed holomorphic primitive identifies the zero extension with
a real-linear image of its real part. This proves real analyticity and
harmonicity at the puncture and bounds every real derivative on smaller disks.
-/
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace SteklovLean.AnalyticRemainderExtension

/-- The original zero extension itself, including its center value, is real
analytic and harmonic when recovered by the normalized holomorphic primitive. -/
theorem regular_zero_extension {r ψ : ℂ → ℂ} {R : ℝ}
    (hψ : AnalyticOnNhd ℂ ψ (ball 0 R)) (hzero : ψ 0 = 0)
    (hpure : ∀ z ∈ ball 0 R \ {0}, (r z).re = 0)
    (hre : ∀ z ∈ ball 0 R \ {0}, (ψ z).re = (r z).im) :
    AnalyticOnNhd ℝ (Function.update r 0 0) (ball 0 R) ∧
      HarmonicOnNhd (Function.update r 0 0) (ball 0 R) := by
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let f := L ∘ Complex.reCLM ∘ ψ
  have heq : (ball 0 R).EqOn f (Function.update r 0 0) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      simp [f, L, hzero]
    · change Complex.I * (ψ z).re = Function.update r 0 0 z
      rw [Function.update_of_ne hz0, hre z ⟨hz, hz0⟩]
      apply Complex.ext <;> simp [hpure z ⟨hz, hz0⟩]
  have ha : AnalyticOnNhd ℝ f (ball 0 R) := by
    intro z hz
    exact (L.analyticAt _).comp ((Complex.reCLM.analyticAt _).comp ((hψ z hz).restrictScalars (𝕜 := ℝ)))
  refine ⟨ha.congr isOpen_ball heq, ?_⟩
  intro z hz
  have hh : HarmonicAt f z := ((hψ z hz).harmonicAt.comp_CLM Complex.reCLM).comp_CLM L
  exact (harmonicAt_congr_nhds (by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact heq hw)).mp hh

/-- Every actual real derivative of a function real analytic on a disk is
uniformly bounded on any strictly smaller closed disk. -/
theorem exists_derivative_bound {f : ℂ → ℂ} {R ρ : ℝ}
    (hf : AnalyticOnNhd ℝ f (ball 0 R)) (hρ : ρ < R) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall 0 ρ, ‖iteratedFDeriv ℝ n f z‖ ≤ C := by
  have hc : ContinuousOn (iteratedFDeriv ℝ n f) (closedBall 0 ρ) := by
    intro z hz
    have hzR : z ∈ ball 0 R := closedBall_subset_ball hρ hz
    exact ((hf z hzR).contDiffAt (n := n)).continuousAt_iteratedFDeriv le_rfl |>.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hc
  exact ⟨max C 0, le_max_right _ _, fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩

end SteklovLean.AnalyticRemainderExtension

/-- info: 'SteklovLean.AnalyticRemainderExtension.regular_zero_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AnalyticRemainderExtension.regular_zero_extension

/-- info: 'SteklovLean.AnalyticRemainderExtension.exists_derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AnalyticRemainderExtension.exists_derivative_bound
