module

public import SteklovLean.ConformalRegularCoefficientExtraction
public import SteklovLean.PuncturedDiskPrimitive
public import SteklovLean.CatenoidCutFluxInfiniteTail
public import SteklovLean.FourierPuncturePowers
public import SteklovLean.ConformalVariableOrderCutFlux
public import SteklovLean.ConformalArticleAsymptoticExtraction
public import SteklovLean.ConformalVariableOrderCutFluxTail
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Taylor series of a harmonic regular part

This module starts the last local analytic bridge in the conformal cut-flux
calculation.  A harmonic function on a filled disk is recovered as the real
part of a normalized holomorphic primitive of its canonical complex partial.
The Taylor coefficients of that primitive are then identified with the
article's already-defined `regularJet`s, including the essential division by
the frequency.
-/

open Complex InnerProductSpace Metric Set Filter
open scoped ENNReal NNReal Manifold ContDiff

noncomputable section

namespace SteklovLean.ConformalHarmonicTaylorTail

open SteklovLean.ConformalRegularCoefficientExtraction
open SteklovLean.PuncturedDiskPrimitive
open SteklovLean.CatenoidCutFluxInfiniteTail
open SteklovLean.CatenoidCutFluxRepIndependence
open SteklovLean.FourierPuncturePowers
open SteklovLean.ConformalVariableOrderCutFlux
open SteklovLean.ConformalArticleAsymptoticExtraction
open SteklovLean.ConformalGlobalAdmissibleSpace
open SteklovLean.ConformalVariableOrderCutFluxTail
open SteklovLean.CatenoidCutFlux
open SteklovLean.ConformalVariableOrderAsymptoticData

/-- The canonical complex Taylor coefficient of a harmonic regular part.
The positive-frequency coefficient is the article's `regularJet` divided by
the frequency; its real and imaginary parts are therefore exactly the
coefficients used by `regularTaylorHead`. -/
def regularTaylorCoeff (v : ℂ → ℝ) : ℕ → ℂ
  | 0 => v 0
  | n + 1 => regularJet n v / (n + 1 : ℕ)

@[simp] theorem regularTaylorCoeff_succ_re (v : ℂ → ℝ) (n : ℕ) :
    (regularTaylorCoeff v (n + 1)).re =
      (regularJet n v).re / (n + 1 : ℕ) := by
  change (regularJet n v / (n + 1 : ℕ)).re = _
  rw [Complex.div_natCast_re]

@[simp] theorem regularTaylorCoeff_succ_im (v : ℂ → ℝ) (n : ℕ) :
    (regularTaylorCoeff v (n + 1)).im =
      (regularJet n v).im / (n + 1 : ℕ) := by
  change (regularJet n v / (n + 1 : ℕ)).im = _
  rw [Complex.div_natCast_im]

/-- A harmonic function on a disk has a holomorphic primitive normalized by
`F 0 = v 0`, whose derivative is the canonical complex partial and whose real
part is the original function on the whole disk. -/
theorem exists_normalized_analyticPrimitive {v : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) (hv : HarmonicOnNhd v (ball 0 R)) :
    ∃ F : ℂ → ℂ,
      F 0 = (v 0 : ℂ) ∧
      AnalyticOnNhd ℂ F (ball 0 R) ∧
      (∀ z ∈ ball 0 R, HasDerivAt F (complexPartial v z) z) ∧
      (ball 0 R).EqOn (fun z => (F z).re) v := by
  have hg : DifferentiableOn ℂ (complexPartial v) (ball 0 R) :=
    fun z hz => (HarmonicAt.differentiableAt_complex_partial (hv z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hFd⟩ := hg.isExactOn_ball.with_val_at 0 (v 0 : ℂ)
  have hFdiff : DifferentiableOn ℂ F (ball 0 R) :=
    fun z hz => (hFd z hz).differentiableAt.differentiableWithinAt
  have hFa : AnalyticOnNhd ℂ F (ball 0 R) :=
    hFdiff.analyticOnNhd isOpen_ball
  have hre : (ball 0 R).EqOn (fun z => (F z).re) v := by
    rw [(by aesop : (fun z => (F z).re) = Complex.reCLM ∘ F)]
    intro x hx
    apply (convex_ball (0 : ℂ) R).eqOn_of_fderivWithin_eq (𝕜 := ℝ) (x := 0)
    · exact Complex.reCLM.differentiable.comp_differentiableOn
        (hFdiff.restrictScalars (𝕜 := ℝ) (𝕜' := ℂ))
    · exact fun z hz =>
        ((hv z hz).1.differentiableAt (by norm_num)).differentiableWithinAt
    · exact isOpen_ball.uniqueDiffOn
    · intro z hz
      rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hz)
        (Complex.reCLM.differentiableAt.comp z
          ((hFd z hz).differentiableAt.restrictScalars (𝕜 := ℝ))),
        fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hz)
          ((hv z hz).1.differentiableAt (by norm_num))]
      exact fderiv_re_eq (hFd z hz)
    all_goals simp_all
  exact ⟨F, hF0, hFa, hFd, hre⟩

/-- Successive derivatives of the normalized primitive are the derivatives
of the canonical complex partial. -/
theorem iteratedDeriv_succ_analyticPrimitive {v : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) {F : ℂ → ℂ}
    (hFd : ∀ z ∈ ball 0 R, HasDerivAt F (complexPartial v z) z)
    (n : ℕ) :
    iteratedDeriv (n + 1) F 0 = iteratedDeriv n (complexPartial v) 0 := by
  have heq : deriv F =ᶠ[nhds 0] complexPartial v := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hR] with z hz
    exact (hFd z hz).deriv
  rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq n heq]

/-- The positive Taylor coefficient of the normalized primitive is exactly
`regularJet n v / (n+1)`. -/
theorem analyticPrimitive_taylorCoeff_succ {v : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) {F : ℂ → ℂ}
    (hFd : ∀ z ∈ ball 0 R, HasDerivAt F (complexPartial v z) z)
    (n : ℕ) :
    iteratedDeriv (n + 1) F 0 / ((n + 1).factorial : ℂ) =
      regularJet n v / (n + 1 : ℕ) := by
  rw [iteratedDeriv_succ_analyticPrimitive hR hFd]
  unfold regularJet
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- The Taylor series of the normalized primitive uses exactly the canonical
coefficients extracted from the harmonic function. -/
theorem normalized_analyticPrimitive_hasFPowerSeriesAt {v : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) {F : ℂ → ℂ}
    (hF0 : F 0 = (v 0 : ℂ))
    (hFa : AnalyticOnNhd ℂ F (ball 0 R))
    (hFd : ∀ z ∈ ball 0 R, HasDerivAt F (complexPartial v z) z) :
    HasFPowerSeriesAt F
      (FormalMultilinearSeries.ofScalars ℂ (regularTaylorCoeff v)) 0 := by
  have hA : AnalyticAt ℂ F 0 := hFa 0 (by simpa using hR)
  have hcoeff : regularTaylorCoeff v =
      fun n => iteratedDeriv n F 0 / (n.factorial : ℂ) := by
    funext n
    cases n with
    | zero => simp [regularTaylorCoeff, hF0]
    | succ n => exact (analyticPrimitive_taylorCoeff_succ hR hFd n).symm
  rw [hcoeff]
  exact hA.hasFPowerSeriesAt

/-- Consequently every harmonic regular part has a normalized holomorphic
primitive whose actual power series is the coefficient sequence used by the
conformal asymptotic data. -/
theorem exists_normalized_analyticPrimitive_hasFPowerSeriesAt
    {v : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hv : HarmonicOnNhd v (ball 0 R)) :
    ∃ F : ℂ → ℂ,
      F 0 = (v 0 : ℂ) ∧
      AnalyticOnNhd ℂ F (ball 0 R) ∧
      (∀ z ∈ ball 0 R, HasDerivAt F (complexPartial v z) z) ∧
      (ball 0 R).EqOn (fun z => (F z).re) v ∧
      HasFPowerSeriesAt F
        (FormalMultilinearSeries.ofScalars ℂ (regularTaylorCoeff v)) 0 := by
  obtain ⟨F, hF0, hFa, hFd, hre⟩ :=
    exists_normalized_analyticPrimitive hR hv
  exact ⟨F, hF0, hFa, hFd, hre,
    normalized_analyticPrimitive_hasFPowerSeriesAt hR hF0 hFa hFd⟩

/-! ## Weighted summability of the canonical high Taylor coefficients -/

/-- A shifted frequency times a geometric factor is summable. -/
theorem summable_shifted_frequency_half (K : ℕ) :
    Summable fun j : ℕ => ((j + K : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + K) := by
  have hhalf : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hlin : Summable fun j : ℕ => (j : ℝ) * (1 / 2 : ℝ) ^ j := by
    simpa [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hhalf)
  have hgeo : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_norm_lt_one hhalf
  have hbase : Summable fun j : ℕ =>
      (1 / 2 : ℝ) ^ K *
        ((j : ℝ) * (1 / 2 : ℝ) ^ j + K * (1 / 2 : ℝ) ^ j) :=
    (hlin.add (hgeo.mul_left (K : ℝ))).mul_left ((1 / 2 : ℝ) ^ K)
  refine hbase.congr (fun j => ?_)
  rw [pow_add]
  push_cast
  ring

/-- The convergence margin associated to a positive radius `r`.  Its
exponential is `r/2`, leaving a strict factor-two gap inside the analytic
radius for the frequency-weighted summability estimate. -/
def tailSigma (r : ℝ≥0) : ℝ := -Real.log ((r : ℝ) / 2)

theorem exp_neg_nat_mul_tailSigma (r : ℝ≥0) (hr : 0 < r) (k : ℕ) :
    Real.exp (-(k : ℝ) * tailSigma r) = ((r : ℝ) / 2) ^ k := by
  unfold tailSigma
  rw [show -(k : ℝ) * -Real.log ((r : ℝ) / 2) =
      (k : ℝ) * Real.log ((r : ℝ) / 2) by ring,
    Real.exp_nat_mul, Real.exp_log]
  positivity

/-- At the margin `tailSigma r`, the canonical Taylor coefficients above an
arbitrary retained order satisfy precisely `AdmissibleTail.hsum`. -/
theorem summable_regularTaylorCoeff_tail
    (N : ℕ) (v : ℂ → ℝ) (r : ℝ≥0) (hr : 0 < r)
    (hrad : (r : ℝ≥0∞) <
      (FormalMultilinearSeries.ofScalars ℂ (regularTaylorCoeff v)).radius) :
    Summable fun j : ℕ =>
      (((N + j + 1 : ℕ) : ℤ) : ℝ) *
        Real.exp (-(((N + j + 1 : ℕ) : ℤ) : ℝ) * tailSigma r) *
        (|(regularTaylorCoeff v (N + j + 1)).re| +
          |(regularTaylorCoeff v (N + j + 1)).im|) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (regularTaylorCoeff v)
  obtain ⟨C, hC, hbound⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hr hrad
  have hdom : Summable fun j : ℕ =>
      2 * C * (((N + j + 1 : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ (N + j + 1)) :=
    (summable_shifted_frequency_half (N + 1)).congr (fun j => by
      congr 2 <;> ring) |>.mul_left (2 * C)
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hdom
  let k : ℕ := N + j + 1
  have hk0 : 0 < (k : ℝ) := by positivity
  have hcoeff : ‖regularTaylorCoeff v k‖ ≤ C / (r : ℝ) ^ k := by
    simpa only [p, FormalMultilinearSeries.ofScalars_norm] using hbound k
  have hre : |(regularTaylorCoeff v k).re| ≤ ‖regularTaylorCoeff v k‖ :=
    Complex.abs_re_le_norm _
  have him : |(regularTaylorCoeff v k).im| ≤ ‖regularTaylorCoeff v k‖ :=
    Complex.abs_im_le_norm _
  have hri : |(regularTaylorCoeff v k).re| +
      |(regularTaylorCoeff v k).im| ≤ 2 * ‖regularTaylorCoeff v k‖ := by
    linarith
  simp only [Int.cast_natCast]
  rw [exp_neg_nat_mul_tailSigma r hr]
  change (k : ℝ) * ((r : ℝ) / 2) ^ k *
      (|(regularTaylorCoeff v k).re| + |(regularTaylorCoeff v k).im|) ≤
    2 * C * ((k : ℝ) * (1 / 2 : ℝ) ^ k)
  calc
    (k : ℝ) * ((r : ℝ) / 2) ^ k *
        (|(regularTaylorCoeff v k).re| + |(regularTaylorCoeff v k).im|) ≤
      (k : ℝ) * ((r : ℝ) / 2) ^ k *
        (2 * ‖regularTaylorCoeff v k‖) := by
          gcongr
    _ ≤ (k : ℝ) * ((r : ℝ) / 2) ^ k *
        (2 * (C / (r : ℝ) ^ k)) := by
          gcongr
    _ = 2 * C * ((k : ℝ) * (1 / 2 : ℝ) ^ k) := by
      have hr0 : (r : ℝ) ≠ 0 := ne_of_gt (by positivity)
      rw [div_pow]
      field_simp
      rw [← mul_pow]
      norm_num

/-- The canonical higher Taylor coefficients define an `AdmissibleTail`.
The retained order is assumed positive exactly as in the conformal article,
so every omitted frequency is at least two. -/
def regularTaylorTail (N : ℕ) (v : ℂ → ℝ) (r : ℝ≥0)
    (hN : 1 ≤ N) (hr : 0 < r)
    (hrad : (r : ℝ≥0∞) <
      (FormalMultilinearSeries.ofScalars ℂ (regularTaylorCoeff v)).radius) :
    AdmissibleTail where
  k j := (N + j + 1 : ℕ)
  α j := (regularTaylorCoeff v (N + j + 1)).re
  β j := (regularTaylorCoeff v (N + j + 1)).im
  σ₀ := tailSigma r
  hk j := by omega
  hsum := summable_regularTaylorCoeff_tail N v r hr hrad

@[simp] theorem regularTaylorTail_frequency (N : ℕ) (v : ℂ → ℝ) (r : ℝ≥0)
    (hN : 1 ≤ N) (hr : 0 < r)
    (hrad : (r : ℝ≥0∞) <
      (FormalMultilinearSeries.ofScalars ℂ (regularTaylorCoeff v)).radius)
    (j : ℕ) :
    (regularTaylorTail N v r hN hr hrad).k j = (N + j + 1 : ℕ) := rfl

theorem regularTaylorTail_frequency_high (N : ℕ) (v : ℂ → ℝ) (r : ℝ≥0)
    (hN : 1 ≤ N) (hr : 0 < r)
    (hrad : (r : ℝ≥0∞) <
      (FormalMultilinearSeries.ofScalars ℂ (regularTaylorCoeff v)).radius) :
    ∀ j, (N : ℤ) < (regularTaylorTail N v r hN hr hrad).k j := by
  intro j
  simp only [regularTaylorTail_frequency]
  omega

/-! ## Identification with the actual Taylor-series remainder -/

/-- A complex Taylor monomial read in the puncture coordinate is exactly the
real decaying cosine--sine mode with the real and imaginary parts of its
coefficient. -/
theorem decayMode_nat_eq_re (a : ℂ) (k : ℕ) (t θ : ℝ) :
    decayMode (k : ℤ) a.re a.im t θ =
      (a * Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I) ^ k).re := by
  rw [← Complex.exp_nat_mul]
  have hexp : (k : ℂ) * (-(t : ℂ) - (θ : ℂ) * Complex.I) =
      ((-(k : ℝ) * t : ℝ) : ℂ) + ((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_ofReal_mul_I]
  simp only [decayMode, Int.cast_natCast, Complex.mul_re, Complex.exp_ofReal_re,
    Complex.exp_ofReal_im, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
    Complex.ofReal_im, Complex.I_re, mul_zero, sub_zero, Complex.add_im,
    Complex.I_im, mul_one, zero_add]
  simp only [add_zero, zero_mul, sub_zero]
  rw [show -(k : ℝ) * θ = -((k : ℝ) * θ) by ring]
  rw [Real.cos_neg, Real.sin_neg]
  ring

/-- Dropping the constant and the first `N` Taylor modes from the actual
power series leaves a `HasSum` whose real terms are exactly the canonical
decaying tail modes. -/
theorem hasSum_regularTaylorTail_modes
    (N : ℕ) (v : ℂ → ℝ) (r : ℝ≥0) (hN : 1 ≤ N) (hr : 0 < r)
    {F : ℂ → ℂ} {s : ℝ≥0∞}
    (hseries : HasFPowerSeriesOnBall F
      (FormalMultilinearSeries.ofScalars ℂ (regularTaylorCoeff v)) 0 s)
    (hrs : (r : ℝ≥0∞) < s)
    {t θ : ℝ} (ht : tailSigma r < t) :
    HasSum
      (fun j => decayMode
        ((regularTaylorTail N v r hN hr
          (hrs.trans_le hseries.r_le)).k j)
        ((regularTaylorTail N v r hN hr
          (hrs.trans_le hseries.r_le)).α j)
        ((regularTaylorTail N v r hN hr
          (hrs.trans_le hseries.r_le)).β j) t θ)
      ((F (Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I)) -
        ∑ i ∈ Finset.range (N + 1),
          regularTaylorCoeff v i *
            Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I) ^ i).re) := by
  let z : ℂ := Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I)
  have hq : 0 < (r : ℝ) / 2 := by positivity
  have hzq : ‖z‖ < (r : ℝ) / 2 := by
    rw [show ‖z‖ = Real.exp (-t) by simp [z, Complex.norm_exp]]
    rw [← Real.exp_log hq]
    exact Real.exp_lt_exp.mpr (by
      unfold tailSigma at ht
      linarith)
  have hzs : z ∈ Metric.eball (0 : ℂ) s := by
    apply Metric.eball_subset_eball hrs.le
    rw [Metric.eball_coe, mem_ball, dist_zero_right]
    exact hzq.trans (half_lt_self (NNReal.coe_pos.2 hr))
  have hs := hseries.hasSum hzs
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] at hs
  have htail := (hasSum_nat_add_iff' (N + 1)).2 hs
  have hre := Complex.hasSum_re htail
  convert hre using 1
  · funext j
    simp only [regularTaylorTail, z]
    rw [decayMode_nat_eq_re]
    congr 3 <;> omega

/-- The finite Taylor polynomial of the normalized primitive is literally the
`regularTaylorHead` already used in the cut-flux computation. -/
theorem re_taylorPolynomial_eq_regularTaylorHead
    (N : ℕ) (v : ℂ → ℝ) (t θ : ℝ) :
    (∑ i ∈ Finset.range (N + 1),
      regularTaylorCoeff v i *
        Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I) ^ i).re =
      regularTaylorHead N (regularCoefficients N v) t θ := by
  rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
  simp only [Complex.add_re]
  unfold regularTaylorHead
  rw [regularCoefficients_zero]
  congr 1
  · simp [regularTaylorCoeff]
  · rw [← Complex.reCLM_apply, map_sum]
    simp only [Complex.reCLM_apply]
    apply Finset.sum_congr rfl
    intro j _
    change (regularTaylorCoeff v (j.1 + 1) *
      Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I) ^ (j.1 + 1)).re = _
    rw [← decayMode_nat_eq_re (regularTaylorCoeff v (j.1 + 1)) (j.1 + 1) t θ]
    simp only [decayMode, Int.cast_natCast,
      regularTaylorCoeff_succ_re, regularTaylorCoeff_succ_im,
      regularCoefficients_real, regularCoefficients_imaginary, frequency]
    norm_cast
    ring

/-- On every cut beyond the convergence margin, the actual summed tail is
the original harmonic regular part minus its retained Taylor head. -/
theorem tailField_regularTaylorTail_eq
    (N : ℕ) (v : ℂ → ℝ) (r : ℝ≥0) (hN : 1 ≤ N) (hr : 0 < r)
    {F : ℂ → ℂ} {s : ℝ≥0∞}
    (hseries : HasFPowerSeriesOnBall F
      (FormalMultilinearSeries.ofScalars ℂ (regularTaylorCoeff v)) 0 s)
    (hrs : (r : ℝ≥0∞) < s)
    (hre : (ball (0 : ℂ) (r : ℝ)).EqOn (fun z => (F z).re) v)
    {t : ℝ} (ht : tailSigma r < t) (θ : ℝ) :
    tailField (regularTaylorTail N v r hN hr (hrs.trans_le hseries.r_le)) t θ =
      v (Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I)) -
        regularTaylorHead N (regularCoefficients N v) t θ := by
  let z : ℂ := Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I)
  have hq : 0 < (r : ℝ) / 2 := by positivity
  have hzq : ‖z‖ < (r : ℝ) / 2 := by
    rw [show ‖z‖ = Real.exp (-t) by simp [z, Complex.norm_exp]]
    rw [← Real.exp_log hq]
    exact Real.exp_lt_exp.mpr (by
      unfold tailSigma at ht
      linarith)
  have hzr : z ∈ ball (0 : ℂ) (r : ℝ) := by
    rw [mem_ball, dist_zero_right]
    exact hzq.trans (half_lt_self (NNReal.coe_pos.2 hr))
  have hs := hasSum_regularTaylorTail_modes N v r hN hr hseries hrs ht (θ := θ)
  have hrez : (F (Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I))).re =
      v (Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I)) := by
    exact hre (by simpa only [z] using hzr)
  change (∑' j, decayMode
      ((regularTaylorTail N v r hN hr (hrs.trans_le hseries.r_le)).k j)
      ((regularTaylorTail N v r hN hr (hrs.trans_le hseries.r_le)).α j)
      ((regularTaylorTail N v r hN hr (hrs.trans_le hseries.r_le)).β j) t θ) = _
  rw [hs.tsum_eq, Complex.sub_re, hrez]
  change v z -
      (∑ i ∈ Finset.range (N + 1),
        regularTaylorCoeff v i * z ^ i).re = _
  rw [re_taylorPolynomial_eq_regularTaylorHead]

/-- Every harmonic regular part on a filled disk produces an actual
`AdmissibleTail` above any positive retained order, and this tail is exactly
the analytic remainder after the article's finite Taylor head. -/
theorem exists_regularTaylorTail_eq_remainder
    (N : ℕ) (hN : 1 ≤ N) {v : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) (hv : HarmonicOnNhd v (ball 0 R)) :
    ∃ T : AdmissibleTail,
      (∀ j, (N : ℤ) < T.k j) ∧
      (∀ t, T.σ₀ < t → ∀ θ : ℝ,
        Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I) ∈
          ball (0 : ℂ) R \ {0}) ∧
      ∀ t, T.σ₀ < t → ∀ θ,
        tailField T t θ =
          v (Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I)) -
            regularTaylorHead N (regularCoefficients N v) t θ := by
  obtain ⟨F, hF0, hFa, hFd, hre, hfps⟩ :=
    exists_normalized_analyticPrimitive_hasFPowerSeriesAt hR hv
  obtain ⟨s, hseries⟩ := hfps
  have hRenn : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr hR
  have hmin : 0 < min s (ENNReal.ofReal R) :=
    lt_min hseries.r_pos hRenn
  obtain ⟨r, hr0, hrmin⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hmin
  have hr : 0 < r := by simpa using hr0
  have hrs : (r : ℝ≥0∞) < s := hrmin.trans_le (min_le_left _ _)
  have hrRenn : (r : ℝ≥0∞) < ENNReal.ofReal R :=
    hrmin.trans_le (min_le_right _ _)
  have hrR : (r : ℝ) < R := by simpa using hrRenn
  let T := regularTaylorTail N v r hN hr (hrs.trans_le hseries.r_le)
  refine ⟨T, regularTaylorTail_frequency_high N v r hN hr
    (hrs.trans_le hseries.r_le), ?_, ?_⟩
  · intro t ht θ
    constructor
    · rw [mem_ball, dist_zero_right, Complex.norm_exp]
      have hq : 0 < (r : ℝ) / 2 := by positivity
      have hzq : Real.exp (-t) < (r : ℝ) / 2 := by
        rw [← Real.exp_log hq]
        exact Real.exp_lt_exp.mpr (by
          change tailSigma r < t at ht
          unfold tailSigma at ht
          linarith)
      simpa using hzq.trans (half_lt_self (NNReal.coe_pos.2 hr) |>.trans hrR)
    · exact Complex.exp_ne_zero _
  intro t ht θ
  apply tailField_regularTaylorTail_eq N v r hN hr hseries hrs
  · intro z hz
    apply hre
    rw [mem_ball, dist_zero_right] at hz ⊢
    exact hz.trans hrR
  · exact ht

/-- The same tail representation identifies the actual longitudinal
derivative, because the value identity holds on an open half-line of cut
parameters. -/
theorem exists_regularTaylorTail_eq_remainder_with_deriv
    (N : ℕ) (hN : 1 ≤ N) {v : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) (hv : HarmonicOnNhd v (ball 0 R)) :
    ∃ T : AdmissibleTail,
      (∀ j, (N : ℤ) < T.k j) ∧
      (∀ t, T.σ₀ < t → ∀ θ : ℝ,
        Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I) ∈
          ball (0 : ℂ) R \ {0}) ∧
      (∀ t, T.σ₀ < t → ∀ θ,
        tailField T t θ =
          v (Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I)) -
            regularTaylorHead N (regularCoefficients N v) t θ) ∧
      ∀ t, T.σ₀ < t → ∀ θ,
        deriv (fun σ => tailField T σ θ) t =
          deriv (fun σ : ℝ =>
            v (Complex.exp (-(σ : ℂ) - (θ : ℂ) * Complex.I)) -
              regularTaylorHead N (regularCoefficients N v) σ θ) t := by
  obtain ⟨T, hhigh, hmem, heq⟩ :=
    exists_regularTaylorTail_eq_remainder N hN hR hv
  refine ⟨T, hhigh, hmem, heq, ?_⟩
  intro t ht θ
  have hev : (fun σ => tailField T σ θ) =ᶠ[nhds t]
      (fun σ : ℝ =>
        v (Complex.exp (-(σ : ℂ) - (θ : ℂ) * Complex.I)) -
          regularTaylorHead N (regularCoefficients N v) σ θ) := by
    filter_upwards [Ioi_mem_nhds ht] with σ hσ
    exact heq σ hσ θ
  exact hev.deriv_eq

/-! ## The literal physical cylinder reading at an article end -/

/-- Read a literal article function in the filled puncture chart along the
standard cylinder cover. -/
def physicalCylinderReading {M J : Type*}
    [TopologicalSpace M] [Fintype J]
    (p : J → OpenPartialHomeomorph M ℂ) (u : M → ℝ) (l : J) :
    ℝ → ℝ → ℝ := fun t θ =>
  chartReadings p u l
    (Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I))

/-- Every physical regular-part family gives, at each positive-order end, a
literal head-plus-`AdmissibleTail` representation of the actual chart
reading.  Both the value and its longitudinal derivative are identified on
the whole sufficiently far cylinder tail. -/
theorem RegularPartFamily.exists_physicalCylinderReading_tail
    {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [Fintype J] {order : J → ℕ}
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    {G : Geometry p R} {u : HarmonicSpace order G}
    (V : RegularPartFamily order G u) (l : J) (horder : 1 ≤ order l) :
    ∃ T : AdmissibleTail,
      (∀ j, (order l : ℤ) < T.k j) ∧
      (∀ t, T.σ₀ < t → ∀ θ,
        physicalCylinderReading p u.1 l t θ =
          conformalHead (order l)
            (principalCoefficientMap order G u l)
            (regularCoefficientMap order G u l) t θ + tailField T t θ) ∧
      ∀ t, T.σ₀ < t → ∀ θ,
        deriv (fun σ => physicalCylinderReading p u.1 l σ θ) t =
          deriv (fun σ =>
            conformalHead (order l)
              (principalCoefficientMap order G u l)
              (regularCoefficientMap order G u l) σ θ + tailField T σ θ) t := by
  obtain ⟨T, hhigh, hmem, htail, _⟩ :=
    exists_regularTaylorTail_eq_remainder_with_deriv
      (order l) horder (G.standing.radius_pos l) (V.harmonic l)
  have hd : regularCoefficientMap order G u l =
      regularCoefficients (order l) (V.toFun l) := by
    exact congrFun (regularCoefficientMap_eq_of_family order G u V) l
  have hvalue : ∀ t, T.σ₀ < t → ∀ θ,
      physicalCylinderReading p u.1 l t θ =
        conformalHead (order l)
          (principalCoefficientMap order G u l)
          (regularCoefficientMap order G u l) t θ + tailField T t θ := by
    intro t ht θ
    let z : ℂ := Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I)
    have hz := hmem t ht θ
    have hagree := V.agrees l hz
    have hT := htail t ht θ
    have hzcoord : z = HuberOssermanBridge.punctureExp
        (PuncturePrincipalParts.cylinderPoint t θ) := by
      unfold z HuberOssermanBridge.punctureExp PuncturePrincipalParts.cylinderPoint
      congr 1
      ring
    rw [conformalHead_eq_principalPart_add_regularTaylorHead]
    rw [← hzcoord, hd]
    unfold physicalCylinderReading
    change chartReadings p u.1 l z = _
    change V.toFun l z = chartReadings p u.1 l z -
      HigherOrderPuncturePrincipalParts.principalPart (order l)
        (principalCoefficientMap order G u l) z at hagree
    change tailField T t θ = V.toFun l z -
      regularTaylorHead (order l)
        (regularCoefficients (order l) (V.toFun l)) t θ at hT
    rw [hT, hagree]
    ring
  refine ⟨T, hhigh, hvalue, ?_⟩
  intro t ht θ
  have hev : (fun σ => physicalCylinderReading p u.1 l σ θ) =ᶠ[nhds t]
      (fun σ =>
        conformalHead (order l)
          (principalCoefficientMap order G u l)
          (regularCoefficientMap order G u l) σ θ + tailField T σ θ) := by
    filter_upwards [Ioi_mem_nhds ht] with σ hσ
    exact hvalue σ hσ θ
  exact hev.deriv_eq

/-- The cut-flux depends only on the germs in the longitudinal variable at
the chosen cut, pointwise in the angular variable. -/
theorem catenoidCutFlux_congr_germ
    {U U' V V' : ℝ → ℝ → ℝ} {S : ℝ}
    (hU : ∀ θ, (fun σ => U σ θ) =ᶠ[nhds S] fun σ => U' σ θ)
    (hV : ∀ θ, (fun σ => V σ θ) =ᶠ[nhds S] fun σ => V' σ θ) :
    catenoidCutFlux U V S = catenoidCutFlux U' V' S := by
  unfold catenoidCutFlux
  congr 1
  funext θ
  rw [(hU θ).eq_of_nhds, (hV θ).eq_of_nhds,
    (hU θ).deriv_eq, (hV θ).deriv_eq]

/-- For two literal article functions, the physical cut-flux of their actual
cylinder readings equals the canonical coefficient pairing at every
sufficiently far cut.  The tails and their convergence margins are produced
from the genuine harmonic regular parts. -/
theorem exists_physicalCylinderCutFlux_eq
    {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [Fintype J] {order : J → ℕ}
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G)
    (l : J) (horder : 1 ≤ order l) :
    ∃ T T' : AdmissibleTail,
      (∀ j, (order l : ℤ) < T.k j) ∧
      (∀ j, (order l : ℤ) < T'.k j) ∧
      ∀ S, max T.σ₀ T'.σ₀ < S →
        catenoidCutFlux
          (physicalCylinderReading p u.1 l)
          (physicalCylinderReading p v.1 l) S =
        2 * Real.pi *
          (dotProduct (principalCoefficientMap order G u l)
              (regularCoefficientMap order G v l) -
            dotProduct (regularCoefficientMap order G u l)
              (principalCoefficientMap order G v l)) := by
  obtain ⟨T, hhigh, hU, _⟩ :=
    RegularPartFamily.exists_physicalCylinderReading_tail
      (chosenRegularPartFamily order G u) l horder
  obtain ⟨T', hhigh', hV, _⟩ :=
    RegularPartFamily.exists_physicalCylinderReading_tail
      (chosenRegularPartFamily order G v) l horder
  refine ⟨T, T', hhigh, hhigh', ?_⟩
  intro S hS
  have hST : T.σ₀ < S := lt_of_le_of_lt (le_max_left _ _) hS
  have hST' : T'.σ₀ < S := lt_of_le_of_lt (le_max_right _ _) hS
  calc
    catenoidCutFlux
        (physicalCylinderReading p u.1 l)
        (physicalCylinderReading p v.1 l) S =
      catenoidCutFlux
        (fun σ θ => conformalHead (order l)
          (principalCoefficientMap order G u l)
          (regularCoefficientMap order G u l) σ θ + tailField T σ θ)
        (fun σ θ => conformalHead (order l)
          (principalCoefficientMap order G v l)
          (regularCoefficientMap order G v l) σ θ + tailField T' σ θ) S := by
      apply catenoidCutFlux_congr_germ
      · intro θ
        filter_upwards [Ioi_mem_nhds hST] with σ hσ
        exact hU σ hσ θ
      · intro θ
        filter_upwards [Ioi_mem_nhds hST'] with σ hσ
        exact hV σ hσ θ
    _ = _ := catenoidCutFlux_conformalHead_with_tails_eq
      (order l)
      (principalCoefficientMap order G u l)
      (regularCoefficientMap order G u l)
      (principalCoefficientMap order G v l)
      (regularCoefficientMap order G v l)
      T T' hhigh hhigh' hST hST'

/-- Sum of the actual physical cylinder cut-fluxes of two article functions
over all ends. -/
def totalPhysicalCylinderCutFlux
    {M J : Type*} [TopologicalSpace M] [Fintype J]
    (p : J → OpenPartialHomeomorph M ℂ) (u v : M → ℝ)
    (S : J → ℝ) : ℝ :=
  ∑ l, catenoidCutFlux
    (physicalCylinderReading p u l) (physicalCylinderReading p v l) (S l)

/-- **Physical representative independence for all conformal ends.**  For
arbitrary literal article functions, every sufficiently far family of cuts
has total physical cylinder flux equal to the article's symplectic form on
their canonical asymptotic data.  The threshold is constructed endwise from
the genuine analytic regular parts. -/
theorem exists_totalPhysicalCylinderCutFlux_eq_omega
    {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [Fintype J] (order : J → ℕ) (horder : ∀ l, 1 ≤ order l)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) :
    ∃ S₀ : J → ℝ, ∀ S : J → ℝ, (∀ l, S₀ l < S l) →
      totalPhysicalCylinderCutFlux p u.1 v.1 S =
        omega J order (asymptoticDataMap order G u)
          (asymptoticDataMap order G v) := by
  have hex (l : J) := exists_physicalCylinderCutFlux_eq G u v l (horder l)
  choose T T' hhigh hhigh' hflux using hex
  let S₀ : J → ℝ := fun l => max (T l).σ₀ (T' l).σ₀
  refine ⟨S₀, ?_⟩
  intro S hS
  calc
    totalPhysicalCylinderCutFlux p u.1 v.1 S =
        ∑ l, 2 * Real.pi *
          (dotProduct (principalCoefficientMap order G u l)
              (regularCoefficientMap order G v l) -
            dotProduct (regularCoefficientMap order G u l)
              (principalCoefficientMap order G v l)) := by
      unfold totalPhysicalCylinderCutFlux
      apply Finset.sum_congr rfl
      intro l _
      exact hflux l (S l) (hS l)
    _ = omega J order (asymptoticDataMap order G u)
          (asymptoticDataMap order G v) := by
      simp only [omega_apply, pairing, asymptoticDataMap_fst,
        asymptoticDataMap_snd]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]

end SteklovLean.ConformalHarmonicTaylorTail

section AxiomCheck

open SteklovLean.ConformalHarmonicTaylorTail

/-- info: 'SteklovLean.ConformalHarmonicTaylorTail.exists_normalized_analyticPrimitive_hasFPowerSeriesAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_normalized_analyticPrimitive_hasFPowerSeriesAt

/-- info: 'SteklovLean.ConformalHarmonicTaylorTail.summable_regularTaylorCoeff_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_regularTaylorCoeff_tail

/-- info: 'SteklovLean.ConformalHarmonicTaylorTail.exists_regularTaylorTail_eq_remainder_with_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_regularTaylorTail_eq_remainder_with_deriv

/-- info: 'SteklovLean.ConformalHarmonicTaylorTail.RegularPartFamily.exists_physicalCylinderReading_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RegularPartFamily.exists_physicalCylinderReading_tail

/-- info: 'SteklovLean.ConformalHarmonicTaylorTail.exists_totalPhysicalCylinderCutFlux_eq_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_totalPhysicalCylinderCutFlux_eq_omega

end AxiomCheck
