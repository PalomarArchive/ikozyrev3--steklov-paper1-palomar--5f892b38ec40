module

public import SteklovLean.ProductCollarPoissonCutoffResidual
public import SteklovLean.BoundarySobolevInclusion

@[expose] public section

/-!
# Lower-order estimate for the cut-off Poisson residual

The exact cancellation in `ProductCollarPoissonCutoffResidual` is converted
here into a pointwise estimate that costs only one power of the Fourier
frequency.  This is the quantitative input for summing the forcing against an
`H¹` boundary norm.
-/

noncomputable section

open MeasureTheory

namespace SteklovLean.ProductCollarPoissonResidualEstimate

open BoundaryCircle
open BoundaryCircle.ActualBoundarySobolevScale
open ProductCollarPoissonCutoff
open ProductCollarPoissonCutoffJet
open ProductCollarPoissonCutoffResidual
open ProductCollarFinitePoissonField

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- After the principal second-order cancellation, the flat forcing costs
only one Poisson rate. -/
theorem norm_cutoffPoissonCoeff_flatLaplacian_residual_le
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (n : ℤ) (t : ℝ) :
    ‖deriv (deriv (cutoffPoissonCoeff ha f k n)) t -
        ((n : ℝ) ^ 2 : ℝ) • cutoffPoissonCoeff ha f k n t‖ ≤
      4 * C * poissonRate n * ‖poissonCoeff f k n t‖ := by
  have hr : 1 ≤ poissonRate n := by
    have hs := poissonRate_sq n
    have hp := poissonRate_pos n
    nlinarith [sq_nonneg (n : ℝ)]
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  rw [cutoffPoissonCoeff_flatLaplacian_residual]
  calc
    ‖(collarCutoffSecondDeriv ha t : ℂ) * poissonCoeff f k n t +
          2 * (collarCutoffDeriv ha t : ℂ) *
            ((-poissonRate n : ℝ) • poissonCoeff f k n t) +
          cutoffPoissonCoeff ha f k n t‖ ≤
        ‖(collarCutoffSecondDeriv ha t : ℂ) * poissonCoeff f k n t‖ +
          ‖2 * (collarCutoffDeriv ha t : ℂ) *
            ((-poissonRate n : ℝ) • poissonCoeff f k n t)‖ +
          ‖cutoffPoissonCoeff ha f k n t‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = |collarCutoffSecondDeriv ha t| * ‖poissonCoeff f k n t‖ +
          2 * |collarCutoffDeriv ha t| *
            (poissonRate n * ‖poissonCoeff f k n t‖) +
          |collarCutoff ha t| * ‖poissonCoeff f k n t‖ := by
      rw [cutoffPoissonCoeff]
      simp only [norm_mul, Complex.norm_real, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (poissonRate_pos n)]
      norm_num
    _ ≤ C * ‖poissonCoeff f k n t‖ +
          2 * C * (poissonRate n * ‖poissonCoeff f k n t‖) +
          C * ‖poissonCoeff f k n t‖ := by
      have h0 := mul_le_mul_of_nonneg_right (hjet t).2.2
        (norm_nonneg (poissonCoeff f k n t))
      have h1 : 2 * |collarCutoffDeriv ha t| *
            (poissonRate n * ‖poissonCoeff f k n t‖) ≤
          2 * C * (poissonRate n * ‖poissonCoeff f k n t‖) := by
        have h := mul_le_mul_of_nonneg_right (hjet t).2.1
          (mul_nonneg (poissonRate_pos n).le
            (norm_nonneg (poissonCoeff f k n t)))
        nlinarith
      have h2 := mul_le_mul_of_nonneg_right (hjet t).1
        (norm_nonneg (poissonCoeff f k n t))
      exact add_le_add (add_le_add h0 h1) h2
    _ ≤ 4 * C * poissonRate n * ‖poissonCoeff f k n t‖ := by
      have hu := norm_nonneg (poissonCoeff f k n t)
      have hlow : C * ‖poissonCoeff f k n t‖ ≤
          C * (poissonRate n * ‖poissonCoeff f k n t‖) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu hr) hC0
      calc
        C * ‖poissonCoeff f k n t‖ +
              2 * C * (poissonRate n * ‖poissonCoeff f k n t‖) +
              C * ‖poissonCoeff f k n t‖ ≤
            C * (poissonRate n * ‖poissonCoeff f k n t‖) +
              2 * C * (poissonRate n * ‖poissonCoeff f k n t‖) +
              C * (poissonRate n * ‖poissonCoeff f k n t‖) := by
          gcongr
        _ = 4 * C * poissonRate n * ‖poissonCoeff f k n t‖ := by ring

/-- Squared form of the lower-order pointwise residual estimate. -/
theorem norm_cutoffPoissonCoeff_flatLaplacian_residual_sq_le
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (n : ℤ) (t : ℝ) :
    ‖deriv (deriv (cutoffPoissonCoeff ha f k n)) t -
        ((n : ℝ) ^ 2 : ℝ) • cutoffPoissonCoeff ha f k n t‖ ^ 2 ≤
      16 * C ^ 2 * poissonRate n ^ 2 * ‖poissonCoeff f k n t‖ ^ 2 := by
  have h := norm_cutoffPoissonCoeff_flatLaplacian_residual_le
    ha hC hjet f k n t
  have hl := norm_nonneg (deriv (deriv (cutoffPoissonCoeff ha f k n)) t -
    ((n : ℝ) ^ 2 : ℝ) • cutoffPoissonCoeff ha f k n t)
  have hr : 0 ≤ 4 * C * poissonRate n * ‖poissonCoeff f k n t‖ :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hC))
        (poissonRate_pos n).le)
      (norm_nonneg _)
  nlinarith

/-- On the physical half-collar the exponential profile is contractive, so
the residual bound is uniform in the normal variable and has exactly the
order-one boundary weight. -/
theorem norm_cutoffPoissonCoeff_flatLaplacian_residual_sq_le_boundary
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (n : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    ‖deriv (deriv (cutoffPoissonCoeff ha f k n)) t -
        ((n : ℝ) ^ 2 : ℝ) • cutoffPoissonCoeff ha f k n t‖ ^ 2 ≤
      16 * C ^ 2 * poissonRate n ^ 2 * ‖f.1 (k, n)‖ ^ 2 := by
  have hmode : ‖poissonCoeff f k n t‖ ≤ ‖f.1 (k, n)‖ := by
    unfold poissonCoeff poissonMode
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-poissonRate n * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (poissonRate_pos n).le) ht)
    calc
      Real.exp (-poissonRate n * t) * ‖f.1 (k, n)‖ ≤
          1 * ‖f.1 (k, n)‖ :=
        mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ = ‖f.1 (k, n)‖ := one_mul _
  have hsq : ‖poissonCoeff f k n t‖ ^ 2 ≤ ‖f.1 (k, n)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hmode
  calc
    ‖deriv (deriv (cutoffPoissonCoeff ha f k n)) t -
          ((n : ℝ) ^ 2 : ℝ) • cutoffPoissonCoeff ha f k n t‖ ^ 2 ≤
        16 * C ^ 2 * poissonRate n ^ 2 * ‖poissonCoeff f k n t‖ ^ 2 :=
      norm_cutoffPoissonCoeff_flatLaplacian_residual_sq_le
        ha hC hjet f k n t
    _ ≤ 16 * C ^ 2 * poissonRate n ^ 2 * ‖f.1 (k, n)‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left hsq (by positivity)

set_option maxHeartbeats 800000 in
/-- Integrated one-mode forcing estimate.  Its right-hand side carries the
`H¹` Fourier weight `1+n²` (written as `poissonRate²`) rather than the
`H³/²` weight required by the full two-jet. -/
theorem integral_norm_cutoffPoissonCoeff_flatLaplacian_residual_sq_le_boundary
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (n : ℤ) :
    (∫ t in (0 : ℝ)..a,
      ‖deriv (deriv (cutoffPoissonCoeff ha f k n)) t -
        ((n : ℝ) ^ 2 : ℝ) • cutoffPoissonCoeff ha f k n t‖ ^ 2) ≤
      a * (16 * C ^ 2 * poissonRate n ^ 2 * ‖f.1 (k, n)‖ ^ 2) := by
  let u := cutoffPoissonCoeff ha f k n
  have hu : ContDiff ℝ 2 u := cutoffPoissonCoeff_contDiff_two ha f k n
  have hu2 : Continuous (deriv (deriv u)) := by
    simpa [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ] using
      hu.continuous_iteratedDeriv 2 (by norm_num)
  have hscalar : Continuous (fun t : ℝ ↦
      ((n : ℝ) ^ 2 : ℝ) • u t) :=
    (continuous_const : Continuous (fun _ : ℝ ↦ ((n : ℝ) ^ 2 : ℝ))).smul
      hu.continuous
  have hres : Continuous (fun t : ℝ ↦
      ‖deriv (deriv u) t - ((n : ℝ) ^ 2 : ℝ) • u t‖ ^ 2) :=
    (hu2.sub hscalar).norm.pow 2
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ha.le
    (hres.intervalIntegrable 0 a)
    ((continuous_const : Continuous (fun _ : ℝ ↦
      16 * C ^ 2 * poissonRate n ^ 2 * ‖f.1 (k, n)‖ ^ 2)).intervalIntegrable 0 a)
    (fun t ht ↦ norm_cutoffPoissonCoeff_flatLaplacian_residual_sq_le_boundary
      ha hC hjet f k n ht.1)
  simpa only [u, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono

/-- One Fourier mode of the flat forcing energy of the cut-off lift. -/
def cutoffPoissonResidualModeEnergy
    {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (n : ℤ) : ℝ :=
  ∫ t in (0 : ℝ)..a,
    ‖deriv (deriv (cutoffPoissonCoeff ha f k n)) t -
      ((n : ℝ) ^ 2 : ℝ) • cutoffPoissonCoeff ha f k n t‖ ^ 2

/-- Each forcing mode is controlled by the exact order-one Sobolev weight. -/
theorem cutoffPoissonResidualModeEnergy_le_boundaryH1Weight
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (n : ℤ) :
    cutoffPoissonResidualModeEnergy ha f k n ≤
      16 * a * C ^ 2 *
        ((1 + (n : ℝ) ^ 2) ^ (1 : ℝ) * ‖f.1 (k, n)‖ ^ 2) := by
  have h := integral_norm_cutoffPoissonCoeff_flatLaplacian_residual_sq_le_boundary
    ha hC hjet f k n
  rw [poissonRate_sq] at h
  simpa only [cutoffPoissonResidualModeEnergy, Real.rpow_one] using
    h.trans_eq (by ring)

/-- The forcing energies are summable over every finite union of boundary
circles.  The summability is read from the coefficient-preserving
`H³/² → H¹` inclusion. -/
theorem summable_cutoffPoissonResidualModeEnergy
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) :
    Summable (fun p : κ × ℤ ↦ cutoffPoissonResidualModeEnergy ha f p.1 p.2) := by
  let f1 := conjugateSymmetricFiniteHsInclusion
    (κ := κ) (by norm_num : (1 : ℝ) ≤ 3 / 2) f
  have hs : Summable (fun p : κ × ℤ ↦
      16 * a * C ^ 2 *
        ((1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖f1.1 p‖ ^ 2)) :=
    (summable_finiteHs_weight f1.1).mul_left (16 * a * C ^ 2)
  have hs' : Summable (fun p : κ × ℤ ↦
      16 * a * C ^ 2 *
        ((1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖f.1 p‖ ^ 2)) := by
    simpa only [f1, conjugateSymmetricFiniteHsInclusion_apply_coeff] using hs
  exact hs'.of_nonneg_of_le
    (fun p ↦ intervalIntegral.integral_nonneg ha.le (fun _ _ ↦ sq_nonneg _))
    (fun p ↦ cutoffPoissonResidualModeEnergy_le_boundaryH1Weight
      ha hC hjet f p.1 p.2)

/-- The total flat forcing is bounded by the genuine lower `H¹` norm of the
same coefficient family.  This is the uniform estimate needed to extend the
construction from the dense `H³/²` core to all boundary `H¹` data. -/
theorem tsum_cutoffPoissonResidualModeEnergy_le_boundaryH1Norm
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) :
    (∑' p : κ × ℤ, cutoffPoissonResidualModeEnergy ha f p.1 p.2) ≤
      16 * a * C ^ 2 *
        ‖conjugateSymmetricFiniteHsInclusion
          (κ := κ) (by norm_num : (1 : ℝ) ≤ 3 / 2) f‖ ^ 2 := by
  let f1 := conjugateSymmetricFiniteHsInclusion
    (κ := κ) (by norm_num : (1 : ℝ) ≤ 3 / 2) f
  have hleft := summable_cutoffPoissonResidualModeEnergy ha hC hjet f
  have hright : Summable (fun p : κ × ℤ ↦
      16 * a * C ^ 2 *
        ((1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖f.1 p‖ ^ 2)) := by
    have hs := (summable_finiteHs_weight f1.1).mul_left (16 * a * C ^ 2)
    simpa only [f1, conjugateSymmetricFiniteHsInclusion_apply_coeff] using hs
  calc
    (∑' p : κ × ℤ, cutoffPoissonResidualModeEnergy ha f p.1 p.2) ≤
        ∑' p : κ × ℤ, 16 * a * C ^ 2 *
          ((1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖f.1 p‖ ^ 2) :=
      Summable.tsum_le_tsum
        (fun p ↦ cutoffPoissonResidualModeEnergy_le_boundaryH1Weight
          ha hC hjet f p.1 p.2) hleft hright
    _ = 16 * a * C ^ 2 * ∑' p : κ × ℤ,
          ((1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖f1.1 p‖ ^ 2) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro p
      rw [conjugateSymmetricFiniteHsInclusion_apply_coeff]
    _ = 16 * a * C ^ 2 * ‖f1‖ ^ 2 := by
      rw [show ‖f1‖ = ‖f1.1‖ from rfl, finiteHs_norm_sq_eq_tsum]
    _ = 16 * a * C ^ 2 *
        ‖conjugateSymmetricFiniteHsInclusion
          (κ := κ) (by norm_num : (1 : ℝ) ≤ 3 / 2) f‖ ^ 2 := rfl

end SteklovLean.ProductCollarPoissonResidualEstimate

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarPoissonResidualEstimate.norm_cutoffPoissonCoeff_flatLaplacian_residual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonResidualEstimate.norm_cutoffPoissonCoeff_flatLaplacian_residual_le

/-- info: 'SteklovLean.ProductCollarPoissonResidualEstimate.norm_cutoffPoissonCoeff_flatLaplacian_residual_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonResidualEstimate.norm_cutoffPoissonCoeff_flatLaplacian_residual_sq_le

/-- info: 'SteklovLean.ProductCollarPoissonResidualEstimate.norm_cutoffPoissonCoeff_flatLaplacian_residual_sq_le_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonResidualEstimate.norm_cutoffPoissonCoeff_flatLaplacian_residual_sq_le_boundary

/-- info: 'SteklovLean.ProductCollarPoissonResidualEstimate.integral_norm_cutoffPoissonCoeff_flatLaplacian_residual_sq_le_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonResidualEstimate.integral_norm_cutoffPoissonCoeff_flatLaplacian_residual_sq_le_boundary

/-- info: 'SteklovLean.ProductCollarPoissonResidualEstimate.summable_cutoffPoissonResidualModeEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonResidualEstimate.summable_cutoffPoissonResidualModeEnergy

/-- info: 'SteklovLean.ProductCollarPoissonResidualEstimate.tsum_cutoffPoissonResidualModeEnergy_le_boundaryH1Norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonResidualEstimate.tsum_cutoffPoissonResidualModeEnergy_le_boundaryH1Norm

end AxiomCheck
