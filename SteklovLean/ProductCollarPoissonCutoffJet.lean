module

public import SteklovLean.ProductCollarPoissonCutoff

@[expose] public section

/-!
# Fourier jet of the cut-off finite Poisson lift

This file expresses the inner-edge cutoff directly at the coefficient level and identifies its
first radial derivative.  It is the coefficient jet used to compare the smooth physical cutoff
fields with the flat product-collar `W²,²` energy.
-/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal Topology

noncomputable section

namespace SteklovLean.ProductCollarPoissonCutoffJet

open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale
open SteklovLean.ProductCollarFinitePoissonField
open SteklovLean.ProductCollarPoissonCutoff

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- Coefficient profile of the radially cut-off Poisson extension. -/
def cutoffPoissonCoeff {a : ℝ} (ha : 0 < a) (f : B32 κ)
    (k : κ) (n : ℤ) (t : ℝ) : ℂ :=
  (collarCutoff ha t : ℂ) * poissonCoeff f k n t

/-- Ordinary real derivative of the fixed radial collar cutoff. -/
def collarCutoffDeriv {a : ℝ} (ha : 0 < a) (t : ℝ) : ℝ :=
  deriv (fun s : ℝ => collarCutoff ha s) t

/-- Ordinary second real derivative of the fixed radial collar cutoff. -/
def collarCutoffSecondDeriv {a : ℝ} (ha : 0 < a) (t : ℝ) : ℝ :=
  deriv (collarCutoffDeriv ha) t

/-- The cutoff and its first two derivatives admit one uniform bound.  Recording a single
constant is convenient in the modewise energy estimate: the constant depends only on the fixed
collar width, never on the boundary datum or Fourier frequency. -/
theorem exists_collarCutoff_jet_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ,
      |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧
      |collarCutoffSecondDeriv ha t| ≤ C := by
  have hχs : HasCompactSupport (fun t : ℝ => collarCutoff ha t) :=
    (collarCutoff ha).hasCompactSupport
  have hχc : Continuous (fun t : ℝ => collarCutoff ha t) :=
    ((collarCutoff ha).contDiff (n := 0)).continuous
  have hχdc : Continuous (collarCutoffDeriv ha) := by
    exact ((collarCutoff ha).contDiff (n := 1)).continuous_deriv (by simp)
  have hχ2c : Continuous (collarCutoffSecondDeriv ha) := by
    have hd : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (collarCutoffDeriv ha) := by
      rw [show collarCutoffDeriv ha =
        (fun x : ℝ => fderiv ℝ (fun t : ℝ => collarCutoff ha t) x (1 : ℝ)) by rfl]
      exact SteklovLean.EuclideanClosable.contDiff_fderiv_apply
        ((collarCutoff ha).contDiff (n := (⊤ : ℕ∞))) (1 : ℝ)
    exact hd.continuous_deriv (by simp)
  have hχds : HasCompactSupport (collarCutoffDeriv ha) := by
    change HasCompactSupport (deriv (fun t : ℝ => collarCutoff ha t))
    exact hχs.deriv
  have hχ2s : HasCompactSupport (collarCutoffSecondDeriv ha) := by
    change HasCompactSupport (deriv (collarCutoffDeriv ha))
    exact hχds.deriv
  obtain ⟨C0, hC0⟩ := (hχc.abs).exists_forall_ge_of_hasCompactSupport hχs.abs
  obtain ⟨C1, hC1⟩ := (hχdc.abs).exists_forall_ge_of_hasCompactSupport hχds.abs
  obtain ⟨C2, hC2⟩ := (hχ2c.abs).exists_forall_ge_of_hasCompactSupport hχ2s.abs
  refine ⟨max 1 (max |collarCutoff ha C0|
    (max |collarCutoffDeriv ha C1| |collarCutoffSecondDeriv ha C2|)),
    le_max_left _ _, fun t => ?_⟩
  refine ⟨(hC0 t).trans ?_, (hC1 t).trans ?_, (hC2 t).trans ?_⟩
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

@[simp] theorem cutoffPoissonCoeff_zero {a : ℝ} (ha : 0 < a) (f : B32 κ)
    (k : κ) (n : ℤ) :
    cutoffPoissonCoeff ha f k n 0 = f.1 (k, n) := by
  simp [cutoffPoissonCoeff]

theorem cutoffPoissonCoeff_reality {a : ℝ} (ha : 0 < a) (f : B32 κ)
    (k : κ) (n : ℤ) (t : ℝ) :
    cutoffPoissonCoeff ha f k (-n) t = conj (cutoffPoissonCoeff ha f k n t) := by
  unfold cutoffPoissonCoeff
  rw [poissonCoeff_reality]
  simp

/-- The cut-off profiles have the two classical radial derivatives required by full collar
`H²` energy. -/
theorem cutoffPoissonCoeff_contDiff_two {a : ℝ} (ha : 0 < a) (f : B32 κ)
    (k : κ) (n : ℤ) :
    ContDiff ℝ 2 (cutoffPoissonCoeff ha f k n) := by
  unfold cutoffPoissonCoeff poissonCoeff poissonMode
  exact (Complex.ofRealCLM.contDiff.comp (collarCutoff ha).contDiff).mul
    ((Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul contDiff_const)

/-- Exact first radial Leibniz formula for the cut-off Poisson coefficient. -/
theorem cutoffPoissonCoeff_deriv {a : ℝ} (ha : 0 < a) (f : B32 κ)
    (k : κ) (n : ℤ) :
    deriv (cutoffPoissonCoeff ha f k n) = fun t =>
      (collarCutoffDeriv ha t : ℂ) * poissonCoeff f k n t +
        (collarCutoff ha t : ℂ) * ((-poissonRate n : ℝ) • poissonCoeff f k n t) := by
  funext t
  have hχcd : ContDiff ℝ 1 (fun s : ℝ => collarCutoff ha s) :=
    (collarCutoff ha).contDiff
  have hχ : HasDerivAt (fun s : ℝ => (collarCutoff ha s : ℂ))
      (collarCutoffDeriv ha t : ℂ) t := by
    simpa only [collarCutoffDeriv] using
      ((hχcd.differentiable (by norm_num) t).hasDerivAt.ofReal_comp)
  have hp := poissonMode_hasDerivAt n (f.1 (k, n)) t
  exact (hχ.mul hp).deriv

/-- Exact second radial Leibniz formula.  It exposes all three cutoff multipliers needed for the
full six-slot `H²` bound. -/
theorem cutoffPoissonCoeff_second_deriv {a : ℝ} (ha : 0 < a) (f : B32 κ)
    (k : κ) (n : ℤ) :
    deriv (deriv (cutoffPoissonCoeff ha f k n)) = fun t =>
      (collarCutoffSecondDeriv ha t : ℂ) * poissonCoeff f k n t +
        (collarCutoffDeriv ha t : ℂ) * ((-poissonRate n : ℝ) • poissonCoeff f k n t) +
        ((collarCutoffDeriv ha t : ℂ) * ((-poissonRate n : ℝ) • poissonCoeff f k n t) +
          (collarCutoff ha t : ℂ) *
            ((-poissonRate n : ℝ) •
              ((-poissonRate n : ℝ) • poissonCoeff f k n t))) := by
  rw [cutoffPoissonCoeff_deriv]
  funext t
  have hχcd : ContDiff ℝ 2 (fun s : ℝ => collarCutoff ha s) :=
    (collarCutoff ha).contDiff
  have hχ : HasDerivAt (fun s : ℝ => (collarCutoff ha s : ℂ))
      (collarCutoffDeriv ha t : ℂ) t := by
    simpa only [collarCutoffDeriv] using
      ((hχcd.differentiable (by norm_num) t).hasDerivAt.ofReal_comp)
  have hχdReal : HasDerivAt (collarCutoffDeriv ha)
      (collarCutoffSecondDeriv ha t) t := by
    exact (hχcd.differentiable_deriv_two t).hasDerivAt
  have hχd : HasDerivAt (fun s : ℝ => (collarCutoffDeriv ha s : ℂ))
      (collarCutoffSecondDeriv ha t : ℂ) t := hχdReal.ofReal_comp
  have hp := poissonMode_hasDerivAt n (f.1 (k, n)) t
  have hp' : HasDerivAt (poissonCoeff f k n)
      ((-poissonRate n : ℝ) • poissonCoeff f k n t) t := hp
  have hq := hp'.const_smul (-poissonRate n)
  exact (((hχd.mul hp).add (hχ.mul hq))).deriv

theorem norm_cutoffPoissonCoeff_le {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hχ : ∀ t : ℝ, |collarCutoff ha t| ≤ C) (f : B32 κ)
    (k : κ) (n : ℤ) (t : ℝ) :
    ‖cutoffPoissonCoeff ha f k n t‖ ≤ C * ‖poissonCoeff f k n t‖ := by
  rw [cutoffPoissonCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hχ t) (norm_nonneg _)

theorem norm_cutoffPoissonCoeff_deriv_le {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hχ : ∀ t : ℝ, |collarCutoff ha t| ≤ C)
    (hχd : ∀ t : ℝ, |collarCutoffDeriv ha t| ≤ C) (f : B32 κ)
    (k : κ) (n : ℤ) (t : ℝ) :
    ‖deriv (cutoffPoissonCoeff ha f k n) t‖ ≤
      2 * C * poissonRate n * ‖poissonCoeff f k n t‖ := by
  have hr : 1 ≤ poissonRate n := by
    have hs := poissonRate_sq n
    have hp := poissonRate_pos n
    nlinarith [sq_nonneg (n : ℝ)]
  rw [cutoffPoissonCoeff_deriv]
  calc
    ‖(collarCutoffDeriv ha t : ℂ) * poissonCoeff f k n t +
        (collarCutoff ha t : ℂ) *
          ((-poissonRate n : ℝ) • poissonCoeff f k n t)‖ ≤
        ‖(collarCutoffDeriv ha t : ℂ) * poissonCoeff f k n t‖ +
          ‖(collarCutoff ha t : ℂ) *
            ((-poissonRate n : ℝ) • poissonCoeff f k n t)‖ := norm_add_le _ _
    _ = |collarCutoffDeriv ha t| * ‖poissonCoeff f k n t‖ +
        |collarCutoff ha t| *
          (poissonRate n * ‖poissonCoeff f k n t‖) := by
      simp only [norm_mul, Complex.norm_real, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (poissonRate_pos n)]
    _ ≤ C * ‖poissonCoeff f k n t‖ +
        C * (poissonRate n * ‖poissonCoeff f k n t‖) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hχd t) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hχ t)
          (mul_nonneg (poissonRate_pos n).le (norm_nonneg _)))
    _ ≤ 2 * C * poissonRate n * ‖poissonCoeff f k n t‖ := by
      have hn := norm_nonneg (poissonCoeff f k n t)
      have hbase : C * ‖poissonCoeff f k n t‖ ≤
          C * (poissonRate n * ‖poissonCoeff f k n t‖) := by
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hn hr) hC
      calc
        C * ‖poissonCoeff f k n t‖ +
            C * (poissonRate n * ‖poissonCoeff f k n t‖) ≤
            C * (poissonRate n * ‖poissonCoeff f k n t‖) +
              C * (poissonRate n * ‖poissonCoeff f k n t‖) :=
          add_le_add hbase le_rfl
        _ = 2 * C * poissonRate n * ‖poissonCoeff f k n t‖ := by ring

theorem norm_cutoffPoissonCoeff_second_deriv_le {a C : ℝ} (ha : 0 < a)
    (hC : 0 ≤ C) (hχ : ∀ t : ℝ, |collarCutoff ha t| ≤ C)
    (hχd : ∀ t : ℝ, |collarCutoffDeriv ha t| ≤ C)
    (hχ2 : ∀ t : ℝ, |collarCutoffSecondDeriv ha t| ≤ C) (f : B32 κ)
    (k : κ) (n : ℤ) (t : ℝ) :
    ‖deriv (deriv (cutoffPoissonCoeff ha f k n)) t‖ ≤
      4 * C * poissonRate n ^ 2 * ‖poissonCoeff f k n t‖ := by
  have hr : 1 ≤ poissonRate n := by
    have hs := poissonRate_sq n
    have hp := poissonRate_pos n
    nlinarith [sq_nonneg (n : ℝ)]
  rw [cutoffPoissonCoeff_second_deriv]
  calc
    ‖(collarCutoffSecondDeriv ha t : ℂ) * poissonCoeff f k n t +
          (collarCutoffDeriv ha t : ℂ) *
            ((-poissonRate n : ℝ) • poissonCoeff f k n t) +
        ((collarCutoffDeriv ha t : ℂ) *
            ((-poissonRate n : ℝ) • poissonCoeff f k n t) +
          (collarCutoff ha t : ℂ) *
            ((-poissonRate n : ℝ) •
              ((-poissonRate n : ℝ) • poissonCoeff f k n t)))‖ ≤
        (‖(collarCutoffSecondDeriv ha t : ℂ) * poissonCoeff f k n t‖ +
          ‖(collarCutoffDeriv ha t : ℂ) *
            ((-poissonRate n : ℝ) • poissonCoeff f k n t)‖) +
        (‖(collarCutoffDeriv ha t : ℂ) *
            ((-poissonRate n : ℝ) • poissonCoeff f k n t)‖ +
          ‖(collarCutoff ha t : ℂ) *
            ((-poissonRate n : ℝ) •
              ((-poissonRate n : ℝ) • poissonCoeff f k n t))‖) := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ = (|collarCutoffSecondDeriv ha t| * ‖poissonCoeff f k n t‖ +
          |collarCutoffDeriv ha t| *
            (poissonRate n * ‖poissonCoeff f k n t‖)) +
        (|collarCutoffDeriv ha t| *
            (poissonRate n * ‖poissonCoeff f k n t‖) +
          |collarCutoff ha t| *
            (poissonRate n * (poissonRate n * ‖poissonCoeff f k n t‖))) := by
      simp only [norm_mul, Complex.norm_real, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (poissonRate_pos n)]
    _ ≤ (C * ‖poissonCoeff f k n t‖ +
          C * (poissonRate n * ‖poissonCoeff f k n t‖)) +
        (C * (poissonRate n * ‖poissonCoeff f k n t‖) +
          C * (poissonRate n * (poissonRate n * ‖poissonCoeff f k n t‖))) := by
      exact add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_right (hχ2 t) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hχd t)
            (mul_nonneg (poissonRate_pos n).le (norm_nonneg _))))
        (add_le_add
          (mul_le_mul_of_nonneg_right (hχd t)
            (mul_nonneg (poissonRate_pos n).le (norm_nonneg _)))
          (mul_le_mul_of_nonneg_right (hχ t)
            (mul_nonneg (poissonRate_pos n).le
              (mul_nonneg (poissonRate_pos n).le (norm_nonneg _)))))
    _ ≤ 4 * C * poissonRate n ^ 2 * ‖poissonCoeff f k n t‖ := by
      have hn := norm_nonneg (poissonCoeff f k n t)
      have hr0 : 0 ≤ poissonRate n := (poissonRate_pos n).le
      have h1 : C * ‖poissonCoeff f k n t‖ ≤
          C * (poissonRate n * (poissonRate n * ‖poissonCoeff f k n t‖)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact (le_mul_of_one_le_left hn hr).trans
          (le_mul_of_one_le_left (mul_nonneg hr0 hn) hr)
      have h2 : C * (poissonRate n * ‖poissonCoeff f k n t‖) ≤
          C * (poissonRate n * (poissonRate n * ‖poissonCoeff f k n t‖)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hn hr) hr0
      calc
        (C * ‖poissonCoeff f k n t‖ +
            C * (poissonRate n * ‖poissonCoeff f k n t‖)) +
          (C * (poissonRate n * ‖poissonCoeff f k n t‖) +
            C * (poissonRate n * (poissonRate n * ‖poissonCoeff f k n t‖))) ≤
          (C * (poissonRate n * (poissonRate n * ‖poissonCoeff f k n t‖)) +
            C * (poissonRate n * (poissonRate n * ‖poissonCoeff f k n t‖))) +
          (C * (poissonRate n * (poissonRate n * ‖poissonCoeff f k n t‖)) +
            C * (poissonRate n * (poissonRate n * ‖poissonCoeff f k n t‖))) := by
          exact add_le_add (add_le_add h1 h2) (add_le_add h2 le_rfl)
        _ = 4 * C * poissonRate n ^ 2 * ‖poissonCoeff f k n t‖ := by ring

theorem cutoff_first_sq_le {a : ℝ} (ha : 0 < a) (C : ℝ) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (n : ℤ) (t : ℝ) :
    ‖deriv (cutoffPoissonCoeff ha f k n) t‖ ^ 2 ≤
      2 * C^2 * (‖poissonCoeff f k n t‖^2 + ‖deriv (poissonCoeff f k n) t‖^2) := by
  rw [congrFun (cutoffPoissonCoeff_deriv ha f k n) t]
  let u := poissonCoeff f k n t
  let du := deriv (poissonCoeff f k n) t
  have hdu : ((-poissonRate n : ℝ) • poissonCoeff f k n t) = du := by
    symm
    exact poissonMode_hasDerivAt n (f.1 (k,n)) t |>.deriv
  rw [hdu]
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hA : ‖(collarCutoffDeriv ha t : ℂ) * u‖ ≤ C * ‖u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hjet t).2.1 (norm_nonneg _)
  have hB : ‖(collarCutoff ha t : ℂ) * du‖ ≤ C * ‖du‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hjet t).1 (norm_nonneg _)
  have hAsq : ‖(collarCutoffDeriv ha t : ℂ) * u‖^2 ≤ (C*‖u‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).2 hA
  have hBsq : ‖(collarCutoff ha t : ℂ) * du‖^2 ≤ (C*‖du‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).2 hB
  calc
    ‖(collarCutoffDeriv ha t : ℂ) * u + (collarCutoff ha t : ℂ) * du‖^2
        ≤ (‖(collarCutoffDeriv ha t : ℂ) * u‖ + ‖(collarCutoff ha t : ℂ) * du‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
        (norm_add_le _ _)
    _ ≤ 2 * (‖(collarCutoffDeriv ha t : ℂ) * u‖^2 +
        ‖(collarCutoff ha t : ℂ) * du‖^2) := add_sq_le
    _ ≤ 2 * C^2 * (‖u‖^2 + ‖du‖^2) := by nlinarith
theorem cutoff_second_sq_le {a : ℝ} (ha : 0 < a) (C : ℝ) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (n : ℤ) (t : ℝ) :
    ‖deriv (deriv (cutoffPoissonCoeff ha f k n)) t‖ ^ 2 ≤
      4 * C^2 * (‖poissonCoeff f k n t‖^2 +
        2 * ‖deriv (poissonCoeff f k n) t‖^2 +
        ‖deriv (deriv (poissonCoeff f k n)) t‖^2) := by
  rw [congrFun (cutoffPoissonCoeff_second_deriv ha f k n) t]
  let u := poissonCoeff f k n t
  let du := deriv (poissonCoeff f k n) t
  let ddu := deriv (deriv (poissonCoeff f k n)) t
  have hdu : ((-poissonRate n : ℝ) • poissonCoeff f k n t) = du := by
    symm
    exact poissonMode_hasDerivAt n (f.1 (k,n)) t |>.deriv
  have hddu : ((-poissonRate n : ℝ) •
      ((-poissonRate n : ℝ) • poissonCoeff f k n t)) = ddu := by
    symm
    dsimp [ddu]
    rw [show deriv (deriv (poissonCoeff f k n)) t =
      (poissonRate n ^ 2 : ℝ) • poissonCoeff f k n t by
        exact congrFun (poissonMode_second_deriv n (f.1 (k,n))) t]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [hddu, hdu]
  let A := (collarCutoffSecondDeriv ha t : ℂ) * u
  let B := (collarCutoffDeriv ha t : ℂ) * du
  let D := (collarCutoff ha t : ℂ) * ddu
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hA : ‖A‖ ≤ C * ‖u‖ := by
    dsimp [A]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hjet t).2.2 (norm_nonneg _)
  have hB : ‖B‖ ≤ C * ‖du‖ := by
    dsimp [B]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hjet t).2.1 (norm_nonneg _)
  have hD : ‖D‖ ≤ C * ‖ddu‖ := by
    dsimp [D]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hjet t).1 (norm_nonneg _)
  have hAsq : ‖A‖^2 ≤ (C*‖u‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).2 hA
  have hBsq : ‖B‖^2 ≤ (C*‖du‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).2 hB
  have hDsq : ‖D‖^2 ≤ (C*‖ddu‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).2 hD
  have hAB : ‖A+B‖^2 ≤ 2*(‖A‖^2+‖B‖^2) := calc
    ‖A+B‖^2 ≤ (‖A‖+‖B‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
        (norm_add_le _ _)
    _ ≤ 2*(‖A‖^2+‖B‖^2) := add_sq_le
  have hBD : ‖B+D‖^2 ≤ 2*(‖B‖^2+‖D‖^2) := calc
    ‖B+D‖^2 ≤ (‖B‖+‖D‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
        (norm_add_le _ _)
    _ ≤ 2*(‖B‖^2+‖D‖^2) := add_sq_le
  calc
    ‖A+B+(B+D)‖^2 ≤ (‖A+B‖+‖B+D‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
        (norm_add_le _ _)
    _ ≤ 2*(‖A+B‖^2+‖B+D‖^2) := add_sq_le
    _ ≤ 4*C^2*(‖u‖^2+2*‖du‖^2+‖ddu‖^2) := by nlinarith
theorem fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_le_of_jet_bound {a : ℝ} (ha : 0 < a) (C : ℝ) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (n : ℤ) :
    fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f k) n ≤
      10 * C^2 * fullProductCollarH2ModeEnergy a (poissonCoeff f k) n := by
  let u := poissonCoeff f k n
  let cu := cutoffPoissonCoeff ha f k n
  have hu : ContDiff ℝ 2 u := by
    dsimp [u]
    unfold poissonCoeff poissonMode
    exact ((Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul contDiff_const)
  have hcu : ContDiff ℝ 2 cu := cutoffPoissonCoeff_contDiff_two ha f k n
  have hu0i : IntervalIntegrable (fun t => ‖u t‖^2) volume 0 a :=
    (hu.continuous.norm.pow 2).intervalIntegrable _ _
  have hu1i : IntervalIntegrable (fun t => ‖deriv u t‖^2) volume 0 a :=
    ((hu.continuous_deriv (by norm_num)).norm.pow 2).intervalIntegrable _ _
  have hu2c : Continuous (deriv (deriv u)) :=
    by
      simpa [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ] using
        hu.continuous_iteratedDeriv 2 (by norm_num)
  have hu2i : IntervalIntegrable (fun t => ‖deriv (deriv u) t‖^2) volume 0 a :=
    (hu2c.norm.pow 2).intervalIntegrable _ _
  have hcu0i : IntervalIntegrable (fun t => ‖cu t‖^2) volume 0 a :=
    (hcu.continuous.norm.pow 2).intervalIntegrable _ _
  have hcu1i : IntervalIntegrable (fun t => ‖deriv cu t‖^2) volume 0 a :=
    ((hcu.continuous_deriv (by norm_num)).norm.pow 2).intervalIntegrable _ _
  have hcu2c : Continuous (deriv (deriv cu)) :=
    by
      simpa [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ] using
        hcu.continuous_iteratedDeriv 2 (by norm_num)
  have hcu2i : IntervalIntegrable (fun t => ‖deriv (deriv cu) t‖^2) volume 0 a :=
    (hcu2c.norm.pow 2).intervalIntegrable _ _
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hvalue (t : ℝ) : ‖cu t‖^2 ≤ C^2 * ‖u t‖^2 := by
    have hn : ‖cu t‖ ≤ C * ‖u t‖ := by
      dsimp [cu, u]
      rw [cutoffPoissonCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hjet t).1 (norm_nonneg _)
    have := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).2 hn
    nlinarith
  have hfirst (t : ℝ) : ‖deriv cu t‖^2 ≤
      2*C^2*(‖u t‖^2+‖deriv u t‖^2) := by
    dsimp [cu, u]
    exact cutoff_first_sq_le ha C hC hjet f k n t
  have hsecond (t : ℝ) : ‖deriv (deriv cu) t‖^2 ≤
      4*C^2*(‖u t‖^2+2*‖deriv u t‖^2+‖deriv (deriv u) t‖^2) := by
    dsimp [cu, u]
    exact cutoff_second_sq_le ha C hC hjet f k n t
  have hI0 := intervalIntegral.integral_mono_on ha.le hcu0i
    ((hu0i.const_mul (C^2))) (fun t _ => hvalue t)
  rw [intervalIntegral.integral_const_mul] at hI0
  have hright1 : IntervalIntegrable
      (fun t => 2*C^2*(‖u t‖^2+‖deriv u t‖^2)) volume 0 a :=
    (hu0i.add hu1i).const_mul _
  have hI1 := intervalIntegral.integral_mono_on ha.le hcu1i hright1
    (fun t _ => hfirst t)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hu0i hu1i] at hI1
  have h2u1i : IntervalIntegrable (fun t => 2*‖deriv u t‖^2) volume 0 a :=
    hu1i.const_mul _
  have hright2 : IntervalIntegrable
      (fun t => 4*C^2*(‖u t‖^2+2*‖deriv u t‖^2+‖deriv (deriv u) t‖^2)) volume 0 a :=
    ((hu0i.add h2u1i).add hu2i).const_mul _
  have hI2 := intervalIntegral.integral_mono_on ha.le hcu2i hright2
    (fun t _ => hsecond t)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hu0i.add h2u1i) hu2i,
    intervalIntegral.integral_add hu0i h2u1i,
    intervalIntegral.integral_const_mul] at hI2
  have h0 : 0 ≤ ∫ t in (0:ℝ)..a, ‖u t‖^2 :=
    intervalIntegral.integral_nonneg ha.le (fun _ _ => sq_nonneg _)
  have h1 : 0 ≤ ∫ t in (0:ℝ)..a, ‖deriv u t‖^2 :=
    intervalIntegral.integral_nonneg ha.le (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ ∫ t in (0:ℝ)..a, ‖deriv (deriv u) t‖^2 :=
    intervalIntegral.integral_nonneg ha.le (fun _ _ => sq_nonneg _)
  have hc0 : 0 ≤ ∫ t in (0:ℝ)..a, ‖cu t‖^2 :=
    intervalIntegral.integral_nonneg ha.le (fun _ _ => sq_nonneg _)
  have hc1 : 0 ≤ ∫ t in (0:ℝ)..a, ‖deriv cu t‖^2 :=
    intervalIntegral.integral_nonneg ha.le (fun _ _ => sq_nonneg _)
  have hc2 : 0 ≤ ∫ t in (0:ℝ)..a, ‖deriv (deriv cu) t‖^2 :=
    intervalIntegral.integral_nonneg ha.le (fun _ _ => sq_nonneg _)
  let W : ℝ := 1 + (n:ℝ)^2
  have hW : 1 ≤ W := by dsimp [W]; nlinarith [sq_nonneg (n:ℝ)]
  have hW0 : 0 ≤ W := le_trans (by norm_num) hW
  have hW2 : 0 ≤ W^2 := sq_nonneg W
  have hI0' := mul_le_mul_of_nonneg_left hI0 hW2
  have hI1' := mul_le_mul_of_nonneg_left hI1 hW0
  dsimp [cu, u] at hI0 hI1 hI2 hc0 hc1 hc2 hI0' hI1'
  have hWW : W ≤ W^2 := by nlinarith [mul_nonneg hW0 (sub_nonneg.mpr hW)]
  have hOneW2 : 1 ≤ W^2 := le_trans hW hWW
  have hWI0 : W * (∫ t in (0:ℝ)..a, ‖poissonCoeff f k n t‖^2) ≤
      W^2 * (∫ t in (0:ℝ)..a, ‖poissonCoeff f k n t‖^2) :=
    mul_le_mul_of_nonneg_right hWW h0
  have hI0W2 : (∫ t in (0:ℝ)..a, ‖poissonCoeff f k n t‖^2) ≤
      W^2 * (∫ t in (0:ℝ)..a, ‖poissonCoeff f k n t‖^2) :=
    by simpa using mul_le_mul_of_nonneg_right hOneW2 h0
  have hI1W : (∫ t in (0:ℝ)..a, ‖deriv (poissonCoeff f k n) t‖^2) ≤
      W * (∫ t in (0:ℝ)..a, ‖deriv (poissonCoeff f k n) t‖^2) :=
    by simpa using mul_le_mul_of_nonneg_right hW h1
  have hcut :
      W^2 * (∫ t in (0:ℝ)..a, ‖cutoffPoissonCoeff ha f k n t‖^2) +
        W * (∫ t in (0:ℝ)..a, ‖deriv (cutoffPoissonCoeff ha f k n) t‖^2) +
        (∫ t in (0:ℝ)..a, ‖deriv (deriv (cutoffPoissonCoeff ha f k n)) t‖^2) ≤
      W^2 * (C^2 * (∫ t in (0:ℝ)..a, ‖poissonCoeff f k n t‖^2)) +
        W * (2*C^2*((∫ t in (0:ℝ)..a, ‖poissonCoeff f k n t‖^2) +
          (∫ t in (0:ℝ)..a, ‖deriv (poissonCoeff f k n) t‖^2))) +
        4*C^2*((∫ t in (0:ℝ)..a, ‖poissonCoeff f k n t‖^2) +
          2*(∫ t in (0:ℝ)..a, ‖deriv (poissonCoeff f k n) t‖^2) +
          (∫ t in (0:ℝ)..a, ‖deriv (deriv (poissonCoeff f k n)) t‖^2)) := by
    linarith
  unfold fullProductCollarH2ModeEnergy productCollarH2ModeEnergy
  change W^2 * _ + W * _ + _ ≤ 10*C^2*(W^2 * _ + W * _ + _)
  calc
    _ ≤ W^2 * (C^2 * (∫ t in (0:ℝ)..a, ‖poissonCoeff f k n t‖^2)) +
        W * (2*C^2*((∫ t in (0:ℝ)..a, ‖poissonCoeff f k n t‖^2) +
          (∫ t in (0:ℝ)..a, ‖deriv (poissonCoeff f k n) t‖^2))) +
        4*C^2*((∫ t in (0:ℝ)..a, ‖poissonCoeff f k n t‖^2) +
          2*(∫ t in (0:ℝ)..a, ‖deriv (poissonCoeff f k n) t‖^2) +
          (∫ t in (0:ℝ)..a, ‖deriv (deriv (poissonCoeff f k n)) t‖^2)) := hcut
    _ ≤ 10*C^2*(W^2 * (∫ t in (0:ℝ)..a, ‖poissonCoeff f k n t‖^2) +
        W * (∫ t in (0:ℝ)..a, ‖deriv (poissonCoeff f k n) t‖^2) +
        (∫ t in (0:ℝ)..a, ‖deriv (deriv (poissonCoeff f k n)) t‖^2)) := by
      nlinarith [sq_nonneg C]

/-- The cutoff Poisson mode is bounded directly by its boundary `H^(3/2)` coefficient. -/
theorem fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_le_boundary
    {a : ℝ} (ha : 0 < a) (C : ℝ) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (n : ℤ) :
    fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f k) n ≤
      15 * C ^ 2 * (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖f.1 (k, n)‖ ^ 2 := by
  calc
    fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f k) n ≤
        10 * C ^ 2 * fullProductCollarH2ModeEnergy a (poissonCoeff f k) n :=
      fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_le_of_jet_bound
        ha C hC hjet f k n
    _ ≤ 10 * C ^ 2 *
        ((3 / 2 : ℝ) * (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) *
          ‖f.1 (k, n)‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (fullProductCollarH2ModeEnergy_poissonCoeff_le ha.le f (k, n))
        (by positivity)
    _ = 15 * C ^ 2 * (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) *
        ‖f.1 (k, n)‖ ^ 2 := by ring

theorem summable_fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_of_jet_bound
    {a : ℝ} (ha : 0 < a) (C : ℝ) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) :
    Summable fun p : κ × ℤ =>
      fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f p.1) p.2 := by
  have hs : Summable fun p : κ × ℤ =>
      15 * C ^ 2 *
        ((1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖f.1 p‖ ^ 2) :=
    (summable_finiteHs_weight (s := (3 / 2 : ℝ)) f.1).mul_left (15 * C ^ 2)
  exact hs.of_nonneg_of_le
    (fun p => fullProductCollarH2ModeEnergy_nonneg ha.le
      (cutoffPoissonCoeff ha f p.1) p.2)
    (fun p => by
      simpa only [mul_assoc] using
        fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_le_boundary
          ha C hC hjet f p.1 p.2)

/-- The entire cut-off lift has finite full product-collar `H²` energy, uniformly in the boundary
datum.  The existential constant depends only on the chosen collar width. -/
theorem exists_cutoffPoissonCoeff_fullEnergy_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : B32 κ,
      Summable (fun p : κ × ℤ =>
        fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f p.1) p.2) ∧
      (∑' p : κ × ℤ,
        fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f p.1) p.2) ≤
          15 * C ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨C, hC, hjet⟩ := exists_collarCutoff_jet_bound ha
  refine ⟨C, hC, fun f => ?_⟩
  have hs := summable_fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_of_jet_bound
    ha C hC hjet f
  refine ⟨hs, ?_⟩
  change _ ≤ 15 * C ^ 2 * ‖f.1‖ ^ 2
  rw [finiteHs_norm_sq_eq_tsum]
  calc
    _ ≤ ∑' p : κ × ℤ, 15 * C ^ 2 *
        ((1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖f.1 p‖ ^ 2) :=
      Summable.tsum_le_tsum
        (fun p => by
          simpa only [mul_assoc] using
            fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_le_boundary
              ha C hC hjet f p.1 p.2)
        hs
        ((summable_finiteHs_weight (s := (3 / 2 : ℝ)) f.1).mul_left (15 * C ^ 2))
    _ = 15 * C ^ 2 * ∑' p : κ × ℤ,
        (1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖f.1 p‖ ^ 2 := by
      rw [← tsum_mul_left]
    _ = 15 * C ^ 2 * ∑' p : κ × ℤ,
        (1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖f.1 p‖ ^ 2 := rfl

/-- Symmetric finite cutoff Poisson lifts are Cauchy in the complete six-slot collar energy. -/
theorem tendsto_fullEnergy_cutoffPoissonTrunc_error [Nonempty κ]
    {a : ℝ} (ha : 0 < a)
    (f : B32 κ) :
    Tendsto (fun N => ∑' p : κ × ℤ,
      fullProductCollarH2ModeEnergy a
        (cutoffPoissonCoeff ha
          (f - SteklovLean.ProductCollarH32PoissonApproximation.poissonTrunc f N) p.1) p.2)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_cutoffPoissonCoeff_fullEnergy_bound
    (κ := κ) ha
  apply squeeze_zero
  · intro N
    exact tsum_nonneg fun p => fullProductCollarH2ModeEnergy_nonneg ha.le _ _
  · intro N
    exact (hbound
      (f - SteklovLean.ProductCollarH32PoissonApproximation.poissonTrunc f N)).2
  · have hd : Tendsto (fun N =>
        f - SteklovLean.ProductCollarH32PoissonApproximation.poissonTrunc f N)
        atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => f) atTop (𝓝 f) := tendsto_const_nhds
      simpa using hc.sub
        (SteklovLean.ProductCollarH32PoissonApproximation.tendsto_poissonTrunc f)
    simpa using hd.norm.pow 2 |>.const_mul (15 * C ^ 2)

theorem cutoffPoissonCoeff_eq_zero_of_abs_ge {a t : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (n : ℤ) (ht : a / 2 ≤ |t|) :
    cutoffPoissonCoeff ha f k n t = 0 := by
  rw [cutoffPoissonCoeff, collarCutoff_eq_zero_of_abs_ge ha ht]
  simp

/-- Cutting off after the genuine `B32` Fourier truncation is exactly the finite cutoff
coefficient family used by the physical representative. -/
theorem cutoffPoissonCoeff_poissonTrunc [Nonempty κ] {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (N : ℕ) (k : κ) (n : ℤ) (t : ℝ) :
    cutoffPoissonCoeff ha
        (SteklovLean.ProductCollarH32PoissonApproximation.poissonTrunc f N) k n t =
      if n ∈ frequencyWindow N then cutoffPoissonCoeff ha f k n t else 0 := by
  unfold cutoffPoissonCoeff poissonCoeff poissonMode
  rw [SteklovLean.ProductCollarH32PoissonApproximation.poissonTrunc_coeff]
  have hm : (k, n) ∈ SteklovLean.DenseI32FiniteTruncation.boxSet (κ := κ) N ↔
      n ∈ frequencyWindow N := by
    rw [SteklovLean.DenseI32FiniteTruncation.mem_boxSet]
    rfl
  by_cases hn : n ∈ frequencyWindow N
  · simp only [if_pos hn, if_pos (hm.mpr hn)]
  · simp only [if_neg hn, if_neg (fun h => hn (hm.mp h)), mul_zero]

/-- The Fourier coefficients of the cut-off physical finite field are exactly the cut-off
coefficient profiles inside the symmetric frequency window. -/
theorem fourierCoeff_cutoffPoissonRealField {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (t : ℝ) (m : ℤ) :
    fourierCoeff (fun θ => (cutoffPoissonRealField ha f k N t θ : ℂ)) m =
      if m ∈ frequencyWindow N then cutoffPoissonCoeff ha f k m t else 0 := by
  unfold cutoffPoissonRealField cutoffPoissonCoeff
  rw [show (fun θ : AddCircle (2 * Real.pi) =>
      ((collarCutoff ha t * finitePoissonRealField f k N t θ : ℝ) : ℂ)) =
      fun θ => (collarCutoff ha t : ℂ) * (finitePoissonRealField f k N t θ : ℂ) by
    funext θ
    push_cast
    rfl]
  rw [fourierCoeff.const_mul, fourierCoeff_finitePoissonRealField]
  split_ifs <;> simp_all

/-- The actual smooth finite scalar has precisely the coefficient family obtained by first
truncating in the genuine boundary Sobolev carrier and then applying the cutoff lift. -/
theorem fourierCoeff_cutoffPoissonRealField_eq_poissonTrunc [Nonempty κ]
    {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ) (t : ℝ) (m : ℤ) :
    fourierCoeff (fun θ => (cutoffPoissonRealField ha f k N t θ : ℂ)) m =
      cutoffPoissonCoeff ha
        (SteklovLean.ProductCollarH32PoissonApproximation.poissonTrunc f N) k m t := by
  rw [fourierCoeff_cutoffPoissonRealField,
    cutoffPoissonCoeff_poissonTrunc ha f N k m t]

end SteklovLean.ProductCollarPoissonCutoffJet

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarPoissonCutoffJet.exists_collarCutoff_jet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffJet.exists_collarCutoff_jet_bound

/-- info: 'SteklovLean.ProductCollarPoissonCutoffJet.cutoffPoissonCoeff_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffJet.cutoffPoissonCoeff_deriv

/-- info: 'SteklovLean.ProductCollarPoissonCutoffJet.cutoffPoissonCoeff_second_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffJet.cutoffPoissonCoeff_second_deriv

/-- info: 'SteklovLean.ProductCollarPoissonCutoffJet.norm_cutoffPoissonCoeff_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffJet.norm_cutoffPoissonCoeff_deriv_le

/-- info: 'SteklovLean.ProductCollarPoissonCutoffJet.norm_cutoffPoissonCoeff_second_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffJet.norm_cutoffPoissonCoeff_second_deriv_le

/-- info: 'SteklovLean.ProductCollarPoissonCutoffJet.fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_le_of_jet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffJet.fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_le_of_jet_bound

/-- info: 'SteklovLean.ProductCollarPoissonCutoffJet.fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_le_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffJet.fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_le_boundary

/-- info: 'SteklovLean.ProductCollarPoissonCutoffJet.exists_cutoffPoissonCoeff_fullEnergy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffJet.exists_cutoffPoissonCoeff_fullEnergy_bound

/-- info: 'SteklovLean.ProductCollarPoissonCutoffJet.tendsto_fullEnergy_cutoffPoissonTrunc_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffJet.tendsto_fullEnergy_cutoffPoissonTrunc_error

/-- info: 'SteklovLean.ProductCollarPoissonCutoffJet.cutoffPoissonCoeff_poissonTrunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffJet.cutoffPoissonCoeff_poissonTrunc

/-- info: 'SteklovLean.ProductCollarPoissonCutoffJet.fourierCoeff_cutoffPoissonRealField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffJet.fourierCoeff_cutoffPoissonRealField

/-- info: 'SteklovLean.ProductCollarPoissonCutoffJet.fourierCoeff_cutoffPoissonRealField_eq_poissonTrunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffJet.fourierCoeff_cutoffPoissonRealField_eq_poissonTrunc

end AxiomCheck
