module

public import SteklovLean.AnalyticZeroJetBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-! # The actual logarithm of the relative coordinate correction

The original correction is small on a proved disk. Its literal complex
logarithm is real analytic there, has a zero first jet, and gives quantitative
radius and phase errors without choosing a global angle on the end.
-/
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace SteklovLean.LogarithmicCorrection

/-- Literal logarithm of the relative multiplier. -/
def correction (Q : ℂ → ℂ) (ξ : ℂ) : ℂ := Complex.log (1 + Q ξ)

/-- The logarithmic correction inherits the actual zero first jet. -/
theorem zero_jet {Q : ℂ → ℂ} (hQ : AnalyticAt ℝ Q 0) (hQ0 : Q 0 = 0)
    (hd : HasFDerivAt Q (0 : ℂ →L[ℝ] ℂ) 0) :
    AnalyticAt ℝ (correction Q) 0 ∧ correction Q 0 = 0 ∧
      HasFDerivAt (correction Q) (0 : ℂ →L[ℝ] ℂ) 0 := by
  have hs : 1 + Q 0 ∈ Complex.slitPlane := by simp [hQ0]
  have ha : AnalyticAt ℝ Complex.log (1 + Q 0) := (analyticAt_clog hs).restrictScalars
  have hi : AnalyticAt ℝ (fun ξ ↦ (1 : ℂ) + Q ξ) 0 := analyticAt_const.add hQ
  refine ⟨ha.comp (f := fun ξ ↦ (1 : ℂ) + Q ξ) hi, by simp [correction, hQ0], ?_⟩
  have hh := (Complex.hasStrictFDerivAt_log_real hs).hasFDerivAt.comp 0 (hd.const_add 1)
  convert! hh using 1
  simp

/-- A positive disk is constructed on which the literal logarithm is analytic
and exponentiates to the original multiplier, with genuine jet bounds. -/
theorem exists_disk {Q : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hQ : AnalyticOnNhd ℝ Q (ball 0 R)) (hQ0 : Q 0 = 0)
    (hd : HasFDerivAt Q (0 : ℂ →L[ℝ] ℂ) 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧
      (∀ ξ ∈ ball 0 ρ, ‖Q ξ‖ < 1 / 2 ∧ 1 + Q ξ ∈ Complex.slitPlane ∧
        Complex.exp (correction Q ξ) = 1 + Q ξ) ∧
      AnalyticOnNhd ℝ (correction Q) (ball 0 ρ) ∧
      correction Q 0 = 0 ∧ HasFDerivAt (correction Q) (0 : ℂ →L[ℝ] ℂ) 0 ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ closedBall 0 (ρ / 2),
        ‖correction Q ξ‖ ≤ C * ‖ξ‖ ^ 2 ∧ ‖fderiv ℝ (correction Q) ξ‖ ≤ C * ‖ξ‖) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ closedBall 0 (ρ / 2),
        ‖iteratedFDeriv ℝ n (correction Q) ξ‖ ≤ C := by
  have h0 : (0 : ℂ) ∈ ball 0 R := by simpa using hR
  have hsmall : ∀ᶠ ξ in 𝓝 (0 : ℂ), Q ξ ∈ ball 0 (1 / 2 : ℝ) :=
    (hQ 0 h0).continuousAt.preimage_mem_nhds (by rw [hQ0]; exact ball_mem_nhds _ (by norm_num))
  obtain ⟨η, hη, hh⟩ := Metric.mem_nhds_iff.mp hsmall
  let ρ := min η (R / 2)
  have hρ : 0 < ρ := lt_min hη (half_pos hR)
  have hρR : ρ < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hdata (ξ : ℂ) (hξ : ξ ∈ ball 0 ρ) :
      ‖Q ξ‖ < 1 / 2 ∧ 1 + Q ξ ∈ Complex.slitPlane ∧
        Complex.exp (correction Q ξ) = 1 + Q ξ := by
    have hn : ‖Q ξ‖ < 1 / 2 := by
      simpa only [mem_ofPred_eq, mem_preimage, mem_ball, dist_zero_right] using
        hh (ball_subset_ball (min_le_left _ _) hξ)
    have hs := Complex.mem_slitPlane_of_norm_lt_one (hn.trans (by norm_num))
    exact ⟨hn, hs, Complex.exp_log (Complex.slitPlane_ne_zero hs)⟩
  have hL : AnalyticOnNhd ℝ (correction Q) (ball 0 ρ) := by
    intro ξ hξ
    have hi : AnalyticAt ℝ (fun z ↦ (1 : ℂ) + Q z) ξ :=
      analyticAt_const.add (hQ ξ (ball_subset_ball hρR.le hξ))
    exact ((analyticAt_clog (hdata ξ hξ).2.1).restrictScalars (𝕜 := ℝ)).comp (f := fun z ↦ (1 : ℂ) + Q z)
      hi
  have hj := zero_jet (hQ 0 h0) hQ0 hd
  refine ⟨ρ, hρ, hρR, hdata, hL, hj.2.1, hj.2.2,
    AnalyticZeroJetBounds.exists_quadratic_bound hL hj.2.1 hj.2.2.fderiv
      (half_pos hρ) (half_lt_self hρ), ?_⟩
  intro n
  exact AnalyticRemainderExtension.exists_derivative_bound hL (half_lt_self hρ) n

/-- The real part of the literal correction is exactly the logarithmic
radius error whenever the original multiplicative factorization holds. -/
theorem radius_identity {Q : ℂ → ℂ} {ξ z : ℂ} (hξ : ξ ≠ 0)
    (hs : 1 + Q ξ ∈ Complex.slitPlane) (hz : z = ξ * (1 + Q ξ)) :
    -Real.log ‖z‖ = -Real.log ‖ξ‖ - (correction Q ξ).re := by
  rw [hz, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hξ)
    (norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero hs))]
  rw [correction, Complex.log_re]
  ring

end SteklovLean.LogarithmicCorrection

/-- info: 'SteklovLean.LogarithmicCorrection.correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LogarithmicCorrection.correction

/-- info: 'SteklovLean.LogarithmicCorrection.zero_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LogarithmicCorrection.zero_jet

/-- info: 'SteklovLean.LogarithmicCorrection.exists_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LogarithmicCorrection.exists_disk

/-- info: 'SteklovLean.LogarithmicCorrection.radius_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LogarithmicCorrection.radius_identity
