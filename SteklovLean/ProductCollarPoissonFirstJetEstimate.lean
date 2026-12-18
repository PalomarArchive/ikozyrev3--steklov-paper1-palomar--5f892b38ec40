module

public import SteklovLean.ProductCollarPoissonResidualEstimate

@[expose] public section

/-!
# First-jet energy of the cut-off collar Poisson lift

The plateau Laplacian remainder uses only the value and first derivatives of
the Poisson field.  This file proves that their integrated coefficient energy
is bounded at exactly the boundary `H¹` scale.
-/

noncomputable section

open MeasureTheory

namespace SteklovLean.ProductCollarPoissonFirstJetEstimate

open BoundaryCircle
open BoundaryCircle.ActualBoundarySobolevScale
open ProductCollarPoissonCutoff
open ProductCollarPoissonCutoffJet
open ProductCollarFinitePoissonField
open ProductCollarFiniteCutoffPhysicalEnergy

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- Value, tangential derivative, and normal derivative energy of one Fourier
mode on the collar. -/
def firstJetModeEnergy (a : ℝ) (c : ℤ → ℝ → ℂ) (n : ℤ) : ℝ :=
  ∫ t in (0 : ℝ)..a,
    (1 + (n : ℝ) ^ 2) * ‖c n t‖ ^ 2 + ‖deriv (c n) t‖ ^ 2

private theorem norm_poissonCoeff_le_boundary
    (f : B32 κ) (k : κ) (n : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    ‖poissonCoeff f k n t‖ ≤ ‖f.1 (k, n)‖ := by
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

/-- Pointwise first-jet density of the cut-off lift has only the order-one
Fourier weight. -/
theorem cutoffPoissonCoeff_firstJetDensity_le
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (n : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + (n : ℝ) ^ 2) * ‖cutoffPoissonCoeff ha f k n t‖ ^ 2 +
        ‖deriv (cutoffPoissonCoeff ha f k n) t‖ ^ 2 ≤
      5 * C ^ 2 * (1 + (n : ℝ) ^ 2) * ‖f.1 (k, n)‖ ^ 2 := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hv := norm_cutoffPoissonCoeff_le ha hC0 (fun s ↦ (hjet s).1) f k n t
  have hv2 : ‖cutoffPoissonCoeff ha f k n t‖ ^ 2 ≤
      C ^ 2 * ‖poissonCoeff f k n t‖ ^ 2 := by
    have := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hC0 (norm_nonneg _))).2 hv
    simpa only [mul_pow] using this
  have hd := norm_cutoffPoissonCoeff_deriv_le ha hC0
    (fun s ↦ (hjet s).1) (fun s ↦ (hjet s).2.1) f k n t
  have hd2 : ‖deriv (cutoffPoissonCoeff ha f k n) t‖ ^ 2 ≤
      4 * C ^ 2 * poissonRate n ^ 2 * ‖poissonCoeff f k n t‖ ^ 2 := by
    have hr : 0 ≤ 2 * C * poissonRate n * ‖poissonCoeff f k n t‖ :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hC0) (poissonRate_pos n).le)
        (norm_nonneg _)
    have := (sq_le_sq₀ (norm_nonneg _) hr).2 hd
    nlinarith
  have hb := norm_poissonCoeff_le_boundary f k n ht
  have hb2 : ‖poissonCoeff f k n t‖ ^ 2 ≤ ‖f.1 (k, n)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hb
  rw [← poissonRate_sq]
  calc
    poissonRate n ^ 2 * ‖cutoffPoissonCoeff ha f k n t‖ ^ 2 +
        ‖deriv (cutoffPoissonCoeff ha f k n) t‖ ^ 2 ≤
      poissonRate n ^ 2 * (C ^ 2 * ‖poissonCoeff f k n t‖ ^ 2) +
        4 * C ^ 2 * poissonRate n ^ 2 * ‖poissonCoeff f k n t‖ ^ 2 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hv2 (sq_nonneg _)) hd2
    _ = 5 * C ^ 2 * poissonRate n ^ 2 * ‖poissonCoeff f k n t‖ ^ 2 := by ring
    _ ≤ 5 * C ^ 2 * poissonRate n ^ 2 * ‖f.1 (k, n)‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left hb2 (by positivity)

/-- Integrated one-mode first-jet estimate. -/
theorem firstJetModeEnergy_cutoffPoissonCoeff_le
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (n : ℤ) :
    firstJetModeEnergy a (cutoffPoissonCoeff ha f k) n ≤
      5 * a * C ^ 2 *
        ((1 + (n : ℝ) ^ 2) ^ (1 : ℝ) * ‖f.1 (k, n)‖ ^ 2) := by
  let c := cutoffPoissonCoeff ha f k n
  have hc : ContDiff ℝ 2 c := cutoffPoissonCoeff_contDiff_two ha f k n
  have hleft : Continuous (fun t : ℝ ↦
      (1 + (n : ℝ) ^ 2) * ‖c t‖ ^ 2 + ‖deriv c t‖ ^ 2) :=
    (continuous_const.mul (hc.continuous.norm.pow 2)).add
      ((hc.continuous_deriv (by norm_num)).norm.pow 2)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ha.le
    (hleft.intervalIntegrable 0 a)
    ((continuous_const : Continuous (fun _ : ℝ ↦
      5 * C ^ 2 * (1 + (n : ℝ) ^ 2) * ‖f.1 (k, n)‖ ^ 2)).intervalIntegrable 0 a)
    (fun t ht ↦ cutoffPoissonCoeff_firstJetDensity_le ha hC hjet f k n ht.1)
  rw [intervalIntegral.integral_const] at hmono
  change firstJetModeEnergy a (cutoffPoissonCoeff ha f k) n ≤ _
  calc
    firstJetModeEnergy a (cutoffPoissonCoeff ha f k) n ≤
        a * (5 * C ^ 2 * (1 + (n : ℝ) ^ 2) * ‖f.1 (k, n)‖ ^ 2) := by
      simpa only [firstJetModeEnergy, c, sub_zero, smul_eq_mul] using hmono
    _ = 5 * a * C ^ 2 *
        ((1 + (n : ℝ) ^ 2) ^ (1 : ℝ) * ‖f.1 (k, n)‖ ^ 2) := by
      rw [Real.rpow_one]
      ring

/-- Finite Fourier truncation can only decrease the first-jet mode energy. -/
theorem firstJetModeEnergy_finiteCutoffPoissonCoeff_le
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (N : ℕ) (n : ℤ) :
    firstJetModeEnergy a (finiteCutoffPoissonCoeff ha f k N) n ≤
      5 * a * C ^ 2 *
        ((1 + (n : ℝ) ^ 2) ^ (1 : ℝ) * ‖f.1 (k, n)‖ ^ 2) := by
  by_cases hn : n ∈ frequencyWindow N
  · have heq : finiteCutoffPoissonCoeff ha f k N n = cutoffPoissonCoeff ha f k n := by
      funext t
      simp [finiteCutoffPoissonCoeff, hn]
    rw [firstJetModeEnergy, heq]
    exact firstJetModeEnergy_cutoffPoissonCoeff_le ha hC hjet f k n
  · have heq : finiteCutoffPoissonCoeff ha f k N n = fun _ ↦ (0 : ℂ) := by
      funext t
      simp [finiteCutoffPoissonCoeff, hn]
    rw [firstJetModeEnergy, heq]
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    simp
    positivity

theorem firstJetModeEnergy_nonneg {a : ℝ} (ha : 0 ≤ a)
    (c : ℤ → ℝ → ℂ) (n : ℤ) :
    0 ≤ firstJetModeEnergy a c n := by
  exact intervalIntegral.integral_nonneg ha (fun _ _ ↦ by positivity)

/-- The total first-jet energy of every finite Poisson approximant is bounded
uniformly by the lower `H¹` norm of the original datum. -/
theorem tsum_firstJetModeEnergy_finiteCutoffPoissonCoeff_le_boundaryH1Norm
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (N : ℕ) :
    (∑' p : κ × ℤ,
      firstJetModeEnergy a (finiteCutoffPoissonCoeff ha f p.1 N) p.2) ≤
      5 * a * C ^ 2 *
        ‖conjugateSymmetricFiniteHsInclusion
          (κ := κ) (by norm_num : (1 : ℝ) ≤ 3 / 2) f‖ ^ 2 := by
  let f1 := conjugateSymmetricFiniteHsInclusion
    (κ := κ) (by norm_num : (1 : ℝ) ≤ 3 / 2) f
  have hright : Summable (fun p : κ × ℤ ↦
      5 * a * C ^ 2 *
        ((1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖f.1 p‖ ^ 2)) := by
    have hs := (summable_finiteHs_weight f1.1).mul_left (5 * a * C ^ 2)
    simpa only [f1, conjugateSymmetricFiniteHsInclusion_apply_coeff] using hs
  have hleft : Summable (fun p : κ × ℤ ↦
      firstJetModeEnergy a (finiteCutoffPoissonCoeff ha f p.1 N) p.2) :=
    hright.of_nonneg_of_le
      (fun p ↦ firstJetModeEnergy_nonneg ha.le _ _)
      (fun p ↦ firstJetModeEnergy_finiteCutoffPoissonCoeff_le
        ha hC hjet f p.1 N p.2)
  calc
    (∑' p : κ × ℤ,
        firstJetModeEnergy a (finiteCutoffPoissonCoeff ha f p.1 N) p.2) ≤
      ∑' p : κ × ℤ, 5 * a * C ^ 2 *
        ((1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖f.1 p‖ ^ 2) :=
      Summable.tsum_le_tsum
        (fun p ↦ firstJetModeEnergy_finiteCutoffPoissonCoeff_le
          ha hC hjet f p.1 N p.2) hleft hright
    _ = 5 * a * C ^ 2 * ∑' p : κ × ℤ,
        ((1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖f1.1 p‖ ^ 2) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro p
      rw [conjugateSymmetricFiniteHsInclusion_apply_coeff]
    _ = 5 * a * C ^ 2 * ‖f1‖ ^ 2 := by
      rw [show ‖f1‖ = ‖f1.1‖ from rfl, finiteHs_norm_sq_eq_tsum]
    _ = 5 * a * C ^ 2 *
        ‖conjugateSymmetricFiniteHsInclusion
          (κ := κ) (by norm_num : (1 : ℝ) ≤ 3 / 2) f‖ ^ 2 := rfl

end SteklovLean.ProductCollarPoissonFirstJetEstimate

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarPoissonFirstJetEstimate.cutoffPoissonCoeff_firstJetDensity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonFirstJetEstimate.cutoffPoissonCoeff_firstJetDensity_le

/-- info: 'SteklovLean.ProductCollarPoissonFirstJetEstimate.firstJetModeEnergy_cutoffPoissonCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonFirstJetEstimate.firstJetModeEnergy_cutoffPoissonCoeff_le

/-- info: 'SteklovLean.ProductCollarPoissonFirstJetEstimate.firstJetModeEnergy_finiteCutoffPoissonCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonFirstJetEstimate.firstJetModeEnergy_finiteCutoffPoissonCoeff_le

/-- info: 'SteklovLean.ProductCollarPoissonFirstJetEstimate.tsum_firstJetModeEnergy_finiteCutoffPoissonCoeff_le_boundaryH1Norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonFirstJetEstimate.tsum_firstJetModeEnergy_finiteCutoffPoissonCoeff_le_boundaryH1Norm

end AxiomCheck
