module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import SteklovLean.Indicial

@[expose] public section

/-!
# The genuine L2 Fourier bridge on the round circle

Mathlib's AddCircle Fourier basis identifies actual complex L2 functions on the round circle
with square-summable integer coefficient sequences. This module records that bridge explicitly
for the period 2*pi used by the Paper 1 cylindrical end.

This is only the L2 bridge. It neither constructs the weighted Sobolev scales on the paper
surface nor proves that a harmonic function on a regular end admits the needed differentiated
Fourier expansion.
-/

open MeasureTheory
open scoped ComplexConjugate
open scoped Interval

noncomputable section

namespace SteklovLean.CircleFourierL2

instance circleFact : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The Mathlib Fourier Hilbert-basis equivalence for actual L2 functions on the period-2*pi circle. -/
noncomputable def circleFourierEquiv :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ≃ₗᵢ[ℂ]
      lp (fun _ : ℤ ↦ ℂ) 2 :=
  fourierBasis.repr

/-- The coordinates of the actual-circle Fourier equivalence are the usual Fourier coefficients. -/
theorem circleFourierEquiv_apply
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (n : ℤ) :
    circleFourierEquiv f n = fourierCoeff f n :=
  fourierBasis_repr f n

/-- A real-valued circle field has conjugate-symmetric complex Fourier coefficients.  This is the
elementary two-sided frequency relation needed before the real cosine/sine tail can be linked to
the paper's expansion; it says nothing about harmonicity or decay. -/
theorem fourierCoeff_neg_eq_conj_of_real
    (f : AddCircle (2 * Real.pi) → ℝ) (n : ℤ) :
    fourierCoeff (fun x ↦ (f x : ℂ)) (-n) =
      conj (fourierCoeff (fun x ↦ (f x : ℂ)) n) := by
  rw [fourierCoeff, fourierCoeff, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [smul_eq_mul]

/-- If the negative partner of a real field's Fourier mode vanishes, so does the positive mode.
Thus a hypothesis which removes every negative frequency cannot model a nontrivial real
cosine/sine tail. -/
theorem fourierCoeff_eq_zero_of_real_of_neg_eq_zero
    (f : AddCircle (2 * Real.pi) → ℝ) (n : ℤ)
    (hneg : fourierCoeff (fun x ↦ (f x : ℂ)) (-n) = 0) :
    fourierCoeff (fun x ↦ (f x : ℂ)) n = 0 := by
  rw [fourierCoeff_neg_eq_conj_of_real] at hneg
  simpa using congrArg conj hneg



/-- Each actual circle Fourier coefficient is bounded by the L2 norm of the function. -/
theorem norm_fourierCoeff_le_norm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ ‖f‖ := by
  rw [← circleFourierEquiv_apply]
  calc
    ‖circleFourierEquiv f n‖ ≤ ‖circleFourierEquiv f‖ :=
      lp.norm_apply_le_norm (by norm_num) (circleFourierEquiv f) n
    _ = ‖f‖ := (circleFourierEquiv).norm_map f


/-- Positive-time damping makes the actual positive Fourier tail absolutely summable. This is only coefficient-level smoothing; no series-to-solution or derivative claim is made here. -/
theorem summable_damped_positiveTail_fourierCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦
      ‖(Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ)‖ := by
  have hgeom : Summable fun k : ℕ ↦
      Real.exp (-t * ((k + 2 : ℕ) : ℝ)) := by
    simpa using Real.summable_exp_nat_mul_of_ge (c := -t) (by linarith)
      (f := fun k : ℕ ↦ k + 2) (fun k ↦ by exact_mod_cast Nat.le_add_right k 2)
  refine (hgeom.mul_left ‖f‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _)]
  have h := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
  calc
    Real.exp (-((k + 2 : ℕ) : ℝ) * t) * ‖fourierCoeff f (↑(k + 2 : ℕ) : ℤ)‖
        ≤ Real.exp (-((k + 2 : ℕ) : ℝ) * t) * ‖f‖ :=
          mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = ‖f‖ * Real.exp (-t * ((k + 2 : ℕ) : ℝ)) := by ring


/-- The damped positive Fourier series is summable in the actual circle L2 space. This is the series object required before a later synthesis-identification proof. -/
theorem summable_damped_positiveTail_fourierSeries
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ)) • @fourierLp (2 * Real.pi) inferInstance 2 inferInstance (↑(k + 2) : ℤ) := by
  apply Summable.of_norm
  simpa [norm_smul, orthonormal_fourier.norm_eq_one] using
    summable_damped_positiveTail_fourierCoeff f ht


/-- The Fourier isometry sends a basis mode to its single coefficient sequence. -/
theorem circleFourierEquiv_fourierLp (m n : ℤ) :
    circleFourierEquiv (@fourierLp (2 * Real.pi) inferInstance 2 inferInstance m) n =
      ((Pi.single m (1 : ℂ) : ℤ → ℂ) n) := by
  rw [circleFourierEquiv_apply,
    fourierCoeff_congr_ae (coeFn_fourierLp 2 m), fourierCoeff_fourier]
/-- Synthesize an actual `L²` circle function from a square-summable complex coefficient
sequence. -/
noncomputable def circleSynthesize
    (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  circleFourierEquiv.symm a

/-- The canonical L² Fourier synthesis of the actual Fourier-coordinate vector recovers the
original circle slice exactly.  This is the Hilbert-basis inverse identity, hence an equality in
the actual `L²` space rather than a pointwise Fourier-series statement; it has no cylinder PDE or
regular-end content. -/
@[simp] theorem circleSynthesize_circleFourierEquiv
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) :
    circleSynthesize (circleFourierEquiv f) = f := by
  simp [circleSynthesize]

/-- Fourier analysis after synthesis returns the input coefficient sequence. -/
@[simp] theorem circleFourierEquiv_circleSynthesize (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    circleFourierEquiv (circleSynthesize a) = a := by
  simp [circleSynthesize]

/-- The coefficients of the synthesized circle function are exactly the input sequence. -/
@[simp] theorem fourierCoeff_circleSynthesize (a : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    fourierCoeff (circleSynthesize a) n = a n := by
  rw [← circleFourierEquiv_apply]
  simp

/-- Fourier synthesis of a square-summable sequence converges in the actual `L²` circle space.

This is the reverse direction of the Fourier bridge.  It remains only an `L²` statement: it
does not provide pointwise convergence, a Sobolev trace, or a harmonic cylinder extension. -/
theorem hasSum_circleSynthesize_fourier_series_L2 (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    HasSum (fun n ↦ a n • fourierLp 2 n) (circleSynthesize a) := by
  simpa using hasSum_fourier_series_L2 (circleSynthesize a)

/-- Fourier synthesis converges to every actual L2 circle function in the L2 topology. -/
theorem hasSum_circle_fourier_series_L2
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) :
    HasSum (fun n ↦ fourierCoeff f n • fourierLp 2 n) f :=
  hasSum_fourier_series_L2 f

/-- Parseval for actual L2 functions on the period-2*pi circle. -/
theorem tsum_sq_circle_fourierCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) :
    ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 =
      ∫ x : AddCircle (2 * Real.pi), ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle :=
  tsum_sq_fourierCoeff f

/-- The genuine Fourier coefficients of an `L²` circle function are square-summable.

This is the sequence-level form of Parseval needed before the decaying tail of a cylinder
solution can be assembled.  It does not yet identify a cylinder slice with a Sobolev trace or
justify differentiating its Fourier series. -/
theorem summable_sq_circle_fourierCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) :
    Summable fun n : ℤ ↦ ‖fourierCoeff f n‖ ^ (2 : ℕ) := by
  have h := (lp.memℓp (circleFourierEquiv f)).summable
    (by norm_num : 0 < ((2 : ENNReal).toReal))
  simpa [circleFourierEquiv_apply, Real.rpow_two] using h

/-- The positive Fourier tail from angular frequency two onward is square-summable.

The omission of frequencies zero and one matches the `O(e^{-2t})` tail of the Paper 1 harmonic
end expansion.  This is a coefficient bridge only, not an equality between a Fourier synthesis
and a harmonic function on the geometric end. -/
theorem summable_sq_circle_fourierCoeff_positiveTail
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) :
    Summable fun k : ℕ ↦ ‖fourierCoeff f (↑(k + 2) : ℤ)‖ ^ (2 : ℕ) := by
  have hnat : Summable fun n : ℕ ↦ ‖fourierCoeff f (n : ℤ)‖ ^ (2 : ℕ) :=
    (summable_int_iff_summable_nat_and_neg.mp (summable_sq_circle_fourierCoeff f)).1
  simpa using (summable_nat_add_iff 2).mpr hnat


/-- The positive complex Fourier tail from frequency two onward, with the lower and negative
frequencies set to zero. -/
def positiveTailCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (n : ℤ) : ℂ :=
  if (2 : ℤ) ≤ n then fourierCoeff f n else 0

/-- The positive Fourier tail remains square-summable, hence is an honest `lp` coefficient
object. -/
noncomputable def positiveTailLp
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) :
    lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨(positiveTailCoeff f : PreLp (fun _ : ℤ ↦ ℂ)), by
    change Memℓp (positiveTailCoeff f) 2
    have hmem : Memℓp (fun n : ℤ ↦ fourierCoeff f n) 2 := by
      simpa only [← circleFourierEquiv_apply] using lp.memℓp (circleFourierEquiv f)
    apply hmem.mono'
    intro n
    by_cases h : (2 : ℤ) ≤ n
    · simp [positiveTailCoeff, h]
    · simp [positiveTailCoeff, h]⟩

/-- The actual L2 circle function synthesized from the positive Fourier tail. -/
noncomputable def positiveTailSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  circleSynthesize (positiveTailLp f)

/-- The synthesized positive tail has exactly the retained positive Fourier coefficients. -/
@[simp] theorem fourierCoeff_positiveTailSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (n : ℤ) :
    fourierCoeff (positiveTailSynthesize f) n =
      if (2 : ℤ) ≤ n then fourierCoeff f n else 0 := by
  simp [positiveTailSynthesize, positiveTailLp, positiveTailCoeff]

/-- Differentiability of a coefficient curve transfers through the actual-circle Fourier synthesis isometry. -/
theorem hasDerivAt_circleSynthesize
    {g : ℝ → lp (fun _ : ℤ ↦ ℂ) 2} {dg : lp (fun _ : ℤ ↦ ℂ) 2} {t : ℝ}
    (h : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ circleSynthesize (g s)) (circleSynthesize dg) t := by
  have hlin := (circleFourierEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt (x := g t)
  have hcomp := hlin.comp t h.hasFDerivAt
  have hfun : (fun s ↦ circleSynthesize (g s)) =
      (circleFourierEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘ g := by
    funext s
    rfl
  have hval :
      ((circleFourierEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘SL
        ContinuousLinearMap.toSpanSingleton ℝ dg) 1 = circleSynthesize dg := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rfl
  rw [hfun, ← hval]
  exact hcomp.hasDerivAt

end SteklovLean.CircleFourierL2

namespace SteklovLean.CircleFourierL2

/-- The positive Fourier tail with the flat-cylinder decaying multiplier at time `t`. -/
def positiveTailDampedCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (t : ℝ) (n : ℤ) : ℂ :=
  if (2 : ℤ) ≤ n then (Real.exp (-(n : ℝ) * t) : ℂ) * fourierCoeff f n else 0

/-- The `k`-th positive damped Fourier mode, now as an actual vector of the circle `L²` space. -/
def positiveTailDampedFourierTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (k : ℕ) (t : ℝ) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ)) •
    @fourierLp (2 * Real.pi) inferInstance 2 inferInstance (↑(k + 2) : ℤ)

/-- The longitudinal derivative of one positive damped Fourier mode. -/
def positiveTailDampedFourierDerivTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (k : ℕ) (t : ℝ) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  (-((k + 2 : ℕ) : ℂ) *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ))) •
    @fourierLp (2 * Real.pi) inferInstance 2 inferInstance (↑(k + 2) : ℤ)

/-- The second longitudinal derivative of one positive damped Fourier mode. -/
def positiveTailDampedFourierSecondDerivTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (k : ℕ) (t : ℝ) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  (((k + 2 : ℕ) : ℂ) ^ 2 *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ))) •
    @fourierLp (2 * Real.pi) inferInstance 2 inferInstance (↑(k + 2) : ℤ)

/-- Every positive damped Fourier mode is differentiable as an actual circle `L²` vector. -/
theorem hasDerivAt_positiveTailDampedFourierTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (k : ℕ) (t : ℝ) :
    HasDerivAt (𝕜 := ℝ) (positiveTailDampedFourierTerm f k)
      (positiveTailDampedFourierDerivTerm f k t) t := by
  have hscalar :=
    ((Indicial.hasDerivAt_exp_mul (-((k + 2 : ℕ) : ℝ)) t).ofReal_comp).mul_const
      (fourierCoeff f (↑(k + 2) : ℤ))
  let b : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
    @fourierLp (2 * Real.pi) inferInstance 2 inferInstance (↑(k + 2) : ℤ)
  let a : ℝ → ℂ := fun s ↦
    (Real.exp (-((k + 2 : ℕ) : ℝ) * s) : ℂ) * fourierCoeff f (↑(k + 2) : ℤ)
  let da : ℂ := -((k + 2 : ℕ) : ℂ) * a t
  change HasDerivAt (𝕜 := ℝ) (fun s ↦ (a s • b)) (da • b) t
  have ha : HasDerivAt (𝕜 := ℝ) a da t := by
    have hda : da =
        (↑(-((k + 2 : ℕ) : ℝ) * Real.exp (-((k + 2 : ℕ) : ℝ) * t)) : ℂ) *
          fourierCoeff f (↑(k + 2) : ℤ) := by
      dsimp only [da, a]
      push_cast
      ring
    dsimp only [a]
    rw [hda]
    exact hscalar
  exact ha.smul_const b

/-- Every derivative Fourier mode is differentiable once more as an actual circle `L²` vector. -/
theorem hasDerivAt_positiveTailDampedFourierDerivTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (k : ℕ) (t : ℝ) :
    HasDerivAt (𝕜 := ℝ) (positiveTailDampedFourierDerivTerm f k)
      (positiveTailDampedFourierSecondDerivTerm f k t) t := by
  have hscalar :=
    (((Indicial.hasDerivAt_exp_mul (-((k + 2 : ℕ) : ℝ)) t).ofReal_comp).mul_const
      (fourierCoeff f (↑(k + 2) : ℤ))).const_mul (-((k + 2 : ℕ) : ℂ))
  let b : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
    @fourierLp (2 * Real.pi) inferInstance 2 inferInstance (↑(k + 2) : ℤ)
  let a : ℝ → ℂ := fun s ↦ -((k + 2 : ℕ) : ℂ) *
    ((Real.exp (-((k + 2 : ℕ) : ℝ) * s) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ))
  let da : ℂ := ((k + 2 : ℕ) : ℂ) ^ 2 *
    ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ))
  change HasDerivAt (𝕜 := ℝ) (fun s ↦ (a s • b)) (da • b) t
  have ha : HasDerivAt (𝕜 := ℝ) a da t := by
    have hda : da = -((k + 2 : ℕ) : ℂ) *
        ((↑(-((k + 2 : ℕ) : ℝ) * Real.exp (-((k + 2 : ℕ) : ℝ) * t)) : ℂ) *
          fourierCoeff f (↑(k + 2) : ℤ)) := by
      dsimp only [da]
      push_cast
      ring
    dsimp only [a]
    rw [hda]
    exact hscalar
  exact ha.smul_const b

/-- On every positive half-line, the derivatives of the damped positive Fourier modes
have a summable `L²` majorant. -/
theorem norm_positiveTailDampedFourierDerivTerm_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t s : ℝ} (hs : t / 2 < s) (k : ℕ) :
    ‖positiveTailDampedFourierDerivTerm f k s‖ ≤
      ‖f‖ * (((k + 2 : ℕ) : ℝ) *
        Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ))) := by
  have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
  have harg : -((k + 2 : ℕ) : ℝ) * s ≤
      -((k + 2 : ℕ) : ℝ) * (t / 2) := by
    nlinarith
  have hexp : Real.exp (-((k + 2 : ℕ) : ℝ) * s) ≤
      Real.exp (-((k + 2 : ℕ) : ℝ) * (t / 2)) :=
    Real.exp_le_exp.mpr harg
  have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
  rw [positiveTailDampedFourierDerivTerm, norm_smul,
    orthonormal_fourier.norm_eq_one, mul_one, norm_mul, norm_neg,
    Complex.norm_natCast, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _)]
  calc
    ((k + 2 : ℕ) : ℝ) *
        (Real.exp (-((k + 2 : ℕ) : ℝ) * s) *
          ‖fourierCoeff f (↑(k + 2) : ℤ)‖)
      ≤ ((k + 2 : ℕ) : ℝ) *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * s) * ‖f‖) := by
        gcongr
    _ ≤ ((k + 2 : ℕ) : ℝ) *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * (t / 2)) * ‖f‖) := by
        gcongr
    _ = ‖f‖ * (((k + 2 : ℕ) : ℝ) *
          Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ))) := by ring

/-- On every positive half-line, the second derivatives of the damped positive Fourier modes
have a summable `L²` majorant. -/
theorem norm_positiveTailDampedFourierSecondDerivTerm_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t s : ℝ} (hs : t / 2 < s) (k : ℕ) :
    ‖positiveTailDampedFourierSecondDerivTerm f k s‖ ≤
      ‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
        Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ))) := by
  have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
  have harg : -((k + 2 : ℕ) : ℝ) * s ≤
      -((k + 2 : ℕ) : ℝ) * (t / 2) := by
    nlinarith
  have hexp : Real.exp (-((k + 2 : ℕ) : ℝ) * s) ≤
      Real.exp (-((k + 2 : ℕ) : ℝ) * (t / 2)) :=
    Real.exp_le_exp.mpr harg
  have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
  rw [positiveTailDampedFourierSecondDerivTerm, norm_smul,
    orthonormal_fourier.norm_eq_one, mul_one, norm_mul, norm_pow,
    Complex.norm_natCast, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _)]
  calc
    ((k + 2 : ℕ) : ℝ) ^ 2 *
        (Real.exp (-((k + 2 : ℕ) : ℝ) * s) *
          ‖fourierCoeff f (↑(k + 2) : ℤ)‖)
      ≤ ((k + 2 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * s) * ‖f‖) := by
        gcongr
    _ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-((k + 2 : ℕ) : ℝ) * (t / 2)) * ‖f‖) := by
        gcongr
    _ = ‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
          Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ))) := by ring

/-- The natural positive Fourier series of first derivative terms is summable at every
strictly positive cylinder time. -/
theorem summable_positiveTailDampedFourierDerivTerms
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦ positiveTailDampedFourierDerivTerm f k t := by
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * (((k + 2 : ℕ) : ℝ) *
    Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 1 * Real.exp (-(t / 2) * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 (by linarith)
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)) := by
    simpa [pow_one] using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  apply Summable.of_norm
  refine hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  exact norm_positiveTailDampedFourierDerivTerm_le f (by linarith) k

/-- The natural positive Fourier series of second derivative terms is summable at every
strictly positive cylinder time.  This is an `L²` statement on the actual circle. -/
theorem summable_positiveTailDampedFourierSecondDerivTerms
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦ positiveTailDampedFourierSecondDerivTerm f k t := by
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
    Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-(t / 2) * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 (by linarith)
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)) := by
    simpa using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  apply Summable.of_norm
  refine hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  exact norm_positiveTailDampedFourierSecondDerivTerm_le f (by linarith) k

/-- Fourier coordinates of one second longitudinal derivative mode. -/
theorem circleFourierEquiv_positiveTailDampedFourierSecondDerivTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (k : ℕ) (t : ℝ) (n : ℤ) :
    circleFourierEquiv (positiveTailDampedFourierSecondDerivTerm f k t) n =
      (((k + 2 : ℕ) : ℂ) ^ 2 *
        ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
          fourierCoeff f (↑(k + 2) : ℤ)) *
        ((Pi.single (↑(k + 2) : ℤ) (1 : ℂ) : ℤ → ℂ) n)) := by
  rw [positiveTailDampedFourierSecondDerivTerm]
  rw [map_smul]
  change (((k + 2 : ℕ) : ℂ) ^ 2 *
      ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ)) *
      circleFourierEquiv (@fourierLp (2 * Real.pi) inferInstance 2 inferInstance
        (↑(k + 2) : ℤ)) n) = _
  rw [circleFourierEquiv_fourierLp]

/-- The actual `L²` positive Fourier series can be differentiated termwise at every
positive cylinder time.  This establishes longitudinal regularity of the Fourier model,
but does not yet identify the series with a geometric harmonic end. -/
theorem hasDerivAt_tsum_positiveTailDampedFourierTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (𝕜 := ℝ)
      (fun s ↦ ∑' k : ℕ, positiveTailDampedFourierTerm f k s)
      (∑' k : ℕ, positiveTailDampedFourierDerivTerm f k t) t := by
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * (((k + 2 : ℕ) : ℝ) *
    Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 1 * Real.exp (-(t / 2) * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 (by linarith)
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)) := by
    simpa [pow_one] using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := by
    exact htail.mul_left ‖f‖
  have ht_mem : t ∈ Set.Ioi (t / 2) := by
    change t / 2 < t
    linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (t / 2)) (y₀ := t) (y := t) hu
    isOpen_Ioi isPreconnected_Ioi
    (fun k s hs ↦ hasDerivAt_positiveTailDampedFourierTerm f k s)
    (fun k s hs ↦ ?_) ht_mem ?_ ht_mem
  · exact norm_positiveTailDampedFourierDerivTerm_le f hs k
  · simpa [positiveTailDampedFourierTerm] using
      summable_damped_positiveTail_fourierSeries f ht

/-- The first-derivative Fourier series can be differentiated termwise at every positive
cylinder time.  Its derivative is the `L²` sum of the second derivative mode terms. -/
theorem hasDerivAt_tsum_positiveTailDampedFourierDerivTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (𝕜 := ℝ)
      (fun s ↦ ∑' k : ℕ, positiveTailDampedFourierDerivTerm f k s)
      (∑' k : ℕ, positiveTailDampedFourierSecondDerivTerm f k t) t := by
  let u : ℕ → ℝ := fun k ↦ ‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
    Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-(t / 2) * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 (by linarith)
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(t / 2) * ((k + 2 : ℕ) : ℝ)) := by
    simpa using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  have ht_mem : t ∈ Set.Ioi (t / 2) := by
    change t / 2 < t
    linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (t / 2)) (y₀ := t) (y := t) hu
    isOpen_Ioi isPreconnected_Ioi
    (fun k s hs ↦ hasDerivAt_positiveTailDampedFourierDerivTerm f k s)
    (fun k s hs ↦ ?_) ht_mem ?_ ht_mem
  · exact norm_positiveTailDampedFourierSecondDerivTerm_le f hs k
  · exact summable_positiveTailDampedFourierDerivTerms f ht

/-- At nonnegative time, the exponentially damped positive tail is still square-summable. -/
noncomputable def positiveTailDampedLp
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 ≤ t) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨(positiveTailDampedCoeff f t : PreLp (fun _ : ℤ ↦ ℂ)), by
    change Memℓp (positiveTailDampedCoeff f t) 2
    have hmem : Memℓp (fun n : ℤ ↦ fourierCoeff f n) 2 := by
      simpa only [← circleFourierEquiv_apply] using lp.memℓp (circleFourierEquiv f)
    apply hmem.mono'
    intro n
    by_cases h : (2 : ℤ) ≤ n
    · have hn : (0 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show (0 : ℤ) ≤ n by omega)
      have hexp : Real.exp (-(n : ℝ) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hnorm : ‖(Real.exp (-(n : ℝ) * t) : ℂ)‖ = Real.exp (-(n : ℝ) * t) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      calc
        ‖positiveTailDampedCoeff f t n‖ = Real.exp (-(n : ℝ) * t) * ‖fourierCoeff f n‖ := by
          rw [positiveTailDampedCoeff, ite_eq_left h, norm_mul, hnorm]
        _ ≤ 1 * ‖fourierCoeff f n‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
        _ = ‖fourierCoeff f n‖ := by ring
    · simp [positiveTailDampedCoeff, h]⟩

/-- The full two-sided high Fourier tail, with both signs of every frequency `|n| ≥ 2` damped
by the flat-cylinder factor.  Unlike `positiveTailDampedCoeff`, this does not discard the
negative half of a real cosine/sine mode. -/
def twoSidedTailDampedCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (t : ℝ) (n : ℤ) : ℂ :=
  if 2 ≤ n.natAbs then
    (Real.exp (-((n.natAbs : ℕ) : ℝ) * t) : ℂ) * fourierCoeff f n
  else 0

/-- Each signed high Fourier term has its exact longitudinal derivative as a continuous circle
section.  Frequencies below two are identically zero.  This is a one-term flat calculation; it
does not yet justify differentiation of the two-sided infinite series. -/
theorem hasDerivAt_twoSidedTailDampedFourierContinuousTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (n : ℤ) (t : ℝ) :
    HasDerivAt (𝕜 := ℝ)
      (fun s ↦ twoSidedTailDampedCoeff f s n • @fourier (2 * Real.pi) n)
      ((-((n.natAbs : ℕ) : ℂ) * twoSidedTailDampedCoeff f t n) •
        @fourier (2 * Real.pi) n) t := by
  by_cases hn : 2 ≤ n.natAbs
  · have hscalar :=
      ((Indicial.hasDerivAt_exp_mul (-((n.natAbs : ℕ) : ℝ)) t).ofReal_comp).mul_const
        (fourierCoeff f n)
    simp only [twoSidedTailDampedCoeff, ite_eq_left hn]
    let b : C(AddCircle (2 * Real.pi), ℂ) := @fourier (2 * Real.pi) n
    let a : ℝ → ℂ := fun s ↦
      (Real.exp (-((n.natAbs : ℕ) : ℝ) * s) : ℂ) * fourierCoeff f n
    let da : ℂ := -((n.natAbs : ℕ) : ℂ) * a t
    change HasDerivAt (𝕜 := ℝ) (fun s ↦ a s • b) (da • b) t
    have ha : HasDerivAt (𝕜 := ℝ) a da t := by
      have hda : da =
          (↑(-((n.natAbs : ℕ) : ℝ) * Real.exp (-((n.natAbs : ℕ) : ℝ) * t)) : ℂ) *
            fourierCoeff f n := by
        dsimp only [da, a]
        push_cast
        ring
      dsimp only [a]
      rw [hda]
      exact hscalar
    exact ha.smul_const b
  · simpa only [twoSidedTailDampedCoeff, ite_eq_right hn, neg_mul, mul_zero, zero_smul] using
      (hasDerivAt_const t (0 : C(AddCircle (2 * Real.pi), ℂ)))

/-- A positive-time neighbourhood gives an explicit uniform norm majorant for each signed
longitudinal-derivative term.  It is a term estimate only, retained separately so that a later
termwise differentiation theorem has an auditable local domination hypothesis. -/
theorem norm_twoSidedTailDampedFourierDerivContinuousTerm_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s t : ℝ} (hs : t / 2 < s) (n : ℤ) :
    ‖(-((n.natAbs : ℕ) : ℂ) * twoSidedTailDampedCoeff f s n) •
        @fourier (2 * Real.pi) n‖ ≤
      ‖f‖ * ((n.natAbs : ℝ) * Real.exp (-(t / 2) * (n.natAbs : ℝ))) := by
  rw [norm_smul, fourier_norm, mul_one]
  by_cases hn : 2 ≤ n.natAbs
  · rw [twoSidedTailDampedCoeff, ite_eq_left hn, norm_mul, norm_neg,
      Complex.norm_natCast, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    have hcoeff := norm_fourierCoeff_le_norm f n
    have hnatAbs : 0 ≤ (n.natAbs : ℝ) := by positivity
    have harg : -(n.natAbs : ℝ) * s ≤ -(t / 2) * (n.natAbs : ℝ) := by nlinarith
    have hexp : Real.exp (-(n.natAbs : ℝ) * s) ≤
        Real.exp (-(t / 2) * (n.natAbs : ℝ)) := Real.exp_le_exp.mpr harg
    calc
      (n.natAbs : ℝ) *
          (Real.exp (-(n.natAbs : ℝ) * s) * ‖fourierCoeff f n‖) ≤
          (n.natAbs : ℝ) * (Real.exp (-(n.natAbs : ℝ) * s) * ‖f‖) := by gcongr
      _ ≤ (n.natAbs : ℝ) *
          (Real.exp (-(t / 2) * (n.natAbs : ℝ)) * ‖f‖) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)) hnatAbs
      _ = ‖f‖ * ((n.natAbs : ℝ) *
          Real.exp (-(t / 2) * (n.natAbs : ℝ))) := by ring
  · simp [twoSidedTailDampedCoeff, hn]
    positivity

/-- At every positive cylinder time, the signed longitudinal-derivative terms of the two-sided
high Fourier tail are absolutely summable as continuous circle functions.  This is the uniform
majorant needed for a later termwise-derivative theorem; it does not yet differentiate the
infinite series or identify it with a geometric regular end. -/
theorem summable_twoSidedTailDampedFourierDerivContinuousTerms
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ ↦
      (-((n.natAbs : ℕ) : ℂ) * twoSidedTailDampedCoeff f t n) •
        @fourier (2 * Real.pi) n) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · let u : ℕ → ℝ := fun n ↦ ‖f‖ * ((n : ℝ) *
      Real.exp (-(t / 2) * (n : ℝ)))
    have hbase : Summable fun n : ℕ ↦
        (n : ℝ) ^ 1 * Real.exp (-(t / 2) * (n : ℝ)) :=
      Real.summable_pow_mul_exp_neg_nat_mul 1 (by linarith)
    have hu : Summable u := by
      simpa [u, pow_one] using hbase.mul_left ‖f‖
    apply Summable.of_norm_bounded hu
    intro n
    rw [norm_smul, fourier_norm, mul_one]
    by_cases hn : 2 ≤ n
    · have hnatAbs : ((n : ℤ).natAbs) = n := by simp
      rw [twoSidedTailDampedCoeff, ite_eq_left (by simpa using hn), hnatAbs, norm_mul,
        norm_neg, Complex.norm_natCast, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      have hcoeff := norm_fourierCoeff_le_norm f (n : ℤ)
      have hnreal : 0 ≤ (n : ℝ) := by positivity
      have harg : -(n : ℝ) * t ≤ -(t / 2) * (n : ℝ) := by nlinarith
      have hexp : Real.exp (-(n : ℝ) * t) ≤
          Real.exp (-(t / 2) * (n : ℝ)) := Real.exp_le_exp.mpr harg
      calc
        (n : ℝ) * (Real.exp (-(n : ℝ) * t) * ‖fourierCoeff f (n : ℤ)‖) ≤
            (n : ℝ) * (Real.exp (-(n : ℝ) * t) * ‖f‖) := by gcongr
        _ ≤ (n : ℝ) * (Real.exp (-(t / 2) * (n : ℝ)) * ‖f‖) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)) hnreal
        _ = u n := by dsimp [u]; ring
    · simp [twoSidedTailDampedCoeff, hn]
      positivity
  · let u : ℕ → ℝ := fun n ↦ ‖f‖ * ((n : ℝ) *
      Real.exp (-(t / 2) * (n : ℝ)))
    have hbase : Summable fun n : ℕ ↦
        (n : ℝ) ^ 1 * Real.exp (-(t / 2) * (n : ℝ)) :=
      Real.summable_pow_mul_exp_neg_nat_mul 1 (by linarith)
    have hu : Summable u := by
      simpa [u, pow_one] using hbase.mul_left ‖f‖
    apply Summable.of_norm_bounded hu
    intro n
    rw [norm_smul, fourier_norm, mul_one]
    by_cases hn : 2 ≤ n
    · have hnatAbs : (-(n : ℤ)).natAbs = n := by simp
      rw [twoSidedTailDampedCoeff, ite_eq_left (by simpa using hn), hnatAbs,
        norm_mul, norm_neg, Complex.norm_natCast, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      have hcoeff := norm_fourierCoeff_le_norm f (-(n : ℤ))
      have hnreal : 0 ≤ (n : ℝ) := by positivity
      have harg : -(n : ℝ) * t ≤ -(t / 2) * (n : ℝ) := by nlinarith
      have hexp : Real.exp (-(n : ℝ) * t) ≤
          Real.exp (-(t / 2) * (n : ℝ)) := Real.exp_le_exp.mpr harg
      calc
        (n : ℝ) * (Real.exp (-(n : ℝ) * t) * ‖fourierCoeff f (-(n : ℤ))‖) ≤
            (n : ℝ) * (Real.exp (-(n : ℝ) * t) * ‖f‖) := by gcongr
        _ ≤ (n : ℝ) * (Real.exp (-(t / 2) * (n : ℝ)) * ‖f‖) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)) hnreal
        _ = u n := by dsimp [u]; ring
    · simp [twoSidedTailDampedCoeff, hn]
      positivity

/-- Each signed high Fourier term has its second longitudinal derivative as a continuous circle
section.  This remains a one-term flat calculation; it neither asserts a weak derivative nor
identifies the signed series with a geometric regular-end field. -/
theorem hasDerivAt_twoSidedTailDampedFourierDerivContinuousTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (n : ℤ) (t : ℝ) :
    HasDerivAt (𝕜 := ℝ)
      (fun s ↦ (-((n.natAbs : ℕ) : ℂ) * twoSidedTailDampedCoeff f s n) •
        @fourier (2 * Real.pi) n)
      ((((n.natAbs : ℕ) : ℂ) * (((n.natAbs : ℕ) : ℂ) *
        twoSidedTailDampedCoeff f t n)) • @fourier (2 * Real.pi) n) t := by
  by_cases hn : 2 ≤ n.natAbs
  · have hscalar :=
      ((Indicial.hasDerivAt_exp_mul (-((n.natAbs : ℕ) : ℝ)) t).ofReal_comp).mul_const
        (fourierCoeff f n)
    simp only [twoSidedTailDampedCoeff, ite_eq_left hn]
    let b : C(AddCircle (2 * Real.pi), ℂ) := @fourier (2 * Real.pi) n
    let a : ℝ → ℂ := fun s ↦
      (Real.exp (-((n.natAbs : ℕ) : ℝ) * s) : ℂ) * fourierCoeff f n
    let da : ℂ := -((n.natAbs : ℕ) : ℂ) * a t
    change HasDerivAt (𝕜 := ℝ) (fun s ↦ (-((n.natAbs : ℕ) : ℂ) * a s) • b)
      ((((n.natAbs : ℕ) : ℂ) * (((n.natAbs : ℕ) : ℂ) * a t)) • b) t
    have ha : HasDerivAt (𝕜 := ℝ) a da t := by
      have hda : da =
          (↑(-((n.natAbs : ℕ) : ℝ) * Real.exp (-((n.natAbs : ℕ) : ℝ) * t)) : ℂ) *
            fourierCoeff f n := by
        dsimp only [da, a]
        push_cast
        ring
      dsimp only [a]
      rw [hda]
      exact hscalar
    have hsecond : ((n.natAbs : ℕ) : ℂ) * (((n.natAbs : ℕ) : ℂ) * a t) =
        -((n.natAbs : ℕ) : ℂ) * da := by
      dsimp only [da]
      ring
    rw [hsecond]
    exact (ha.const_mul (-((n.natAbs : ℕ) : ℂ))).smul_const b
  · simpa [twoSidedTailDampedCoeff, hn] using
      (hasDerivAt_const t (0 : C(AddCircle (2 * Real.pi), ℂ)))

/-- A positive-time neighbourhood gives an explicit uniform norm majorant for every signed
second-longitudinal term of the two-sided tail.  It is only the domination needed for a later
termwise second-derivative theorem. -/
theorem norm_twoSidedTailDampedFourierSecondDerivContinuousTerm_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s t : ℝ} (hs : t / 2 < s) (n : ℤ) :
    ‖(((n.natAbs : ℕ) : ℂ) * (((n.natAbs : ℕ) : ℂ) *
      twoSidedTailDampedCoeff f s n)) • @fourier (2 * Real.pi) n‖ ≤
      ‖f‖ * ((n.natAbs : ℝ) ^ 2 * Real.exp (-(t / 2) * (n.natAbs : ℝ))) := by
  rw [norm_smul, fourier_norm, mul_one]
  by_cases hn : 2 ≤ n.natAbs
  · rw [twoSidedTailDampedCoeff, ite_eq_left hn, norm_mul, Complex.norm_natCast,
      norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    have hcoeff := norm_fourierCoeff_le_norm f n
    have hnatAbs : 0 ≤ (n.natAbs : ℝ) := by positivity
    have harg : -(n.natAbs : ℝ) * s ≤ -(t / 2) * (n.natAbs : ℝ) := by nlinarith
    have hexp : Real.exp (-(n.natAbs : ℝ) * s) ≤
        Real.exp (-(t / 2) * (n.natAbs : ℝ)) := Real.exp_le_exp.mpr harg
    calc
      (n.natAbs : ℝ) * ((n.natAbs : ℝ) *
          (Real.exp (-(n.natAbs : ℝ) * s) * ‖fourierCoeff f n‖)) ≤
          (n.natAbs : ℝ) * ((n.natAbs : ℝ) *
            (Real.exp (-(t / 2) * (n.natAbs : ℝ)) * ‖f‖)) := by gcongr
      _ = ‖f‖ * ((n.natAbs : ℝ) ^ 2 *
          Real.exp (-(t / 2) * (n.natAbs : ℝ))) := by ring
  · simp [twoSidedTailDampedCoeff, hn]
    positivity

/-- At every positive cylinder time the signed second-longitudinal Fourier terms are absolutely
summable as continuous circle sections.  Both frequency signs are retained, but no weak or
geometric derivative conclusion is drawn here. -/
theorem summable_twoSidedTailDampedFourierSecondDerivContinuousTerms
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ ↦ (((n.natAbs : ℕ) : ℂ) * (((n.natAbs : ℕ) : ℂ) *
      twoSidedTailDampedCoeff f t n)) • @fourier (2 * Real.pi) n) := by
  let u : ℤ → ℝ := fun n ↦ ‖f‖ * ((n.natAbs : ℝ) ^ 2 *
    Real.exp (-(t / 2) * (n.natAbs : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-(t / 2) * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 (by linarith)
  have hu : Summable u := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [u] using hbase.mul_left ‖f‖
  apply Summable.of_norm_bounded hu
  intro n
  exact norm_twoSidedTailDampedFourierSecondDerivContinuousTerm_le f
    (by linarith : t / 2 < t) n

/-- The signed longitudinal derivative series may itself be differentiated termwise at every
positive time.  This is an exact flat Fourier-series fact, not a weak two-variable derivative or
a geometric regular-end transfer. -/
theorem hasDerivAt_tsum_twoSidedTailDampedFourierDerivContinuousTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (𝕜 := ℝ)
      (fun s ↦ ∑' n : ℤ,
        (-((n.natAbs : ℕ) : ℂ) * twoSidedTailDampedCoeff f s n) •
          @fourier (2 * Real.pi) n)
      (∑' n : ℤ, (((n.natAbs : ℕ) : ℂ) * (((n.natAbs : ℕ) : ℂ) *
        twoSidedTailDampedCoeff f t n)) • @fourier (2 * Real.pi) n) t := by
  let u : ℤ → ℝ := fun n ↦ ‖f‖ * ((n.natAbs : ℝ) ^ 2 *
    Real.exp (-(t / 2) * (n.natAbs : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-(t / 2) * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 (by linarith)
  have hu : Summable u := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [u] using hbase.mul_left ‖f‖
  have ht_mem : t ∈ Set.Ioi (t / 2) := by
    change t / 2 < t
    linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (t / 2)) (y₀ := t) (y := t) hu
    isOpen_Ioi isPreconnected_Ioi
    (fun n s hs ↦ hasDerivAt_twoSidedTailDampedFourierDerivContinuousTerm f n s)
    (fun n s hs ↦ ?_) ht_mem ?_ ht_mem
  · exact norm_twoSidedTailDampedFourierSecondDerivContinuousTerm_le f hs n
  · exact summable_twoSidedTailDampedFourierDerivContinuousTerms f ht

/-- At nonnegative time, damping the two-sided high tail preserves square summability. -/
noncomputable def twoSidedTailDampedLp
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 ≤ t) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨(twoSidedTailDampedCoeff f t : PreLp (fun _ : ℤ ↦ ℂ)), by
    change Memℓp (twoSidedTailDampedCoeff f t) 2
    have hmem : Memℓp (fun n : ℤ ↦ fourierCoeff f n) 2 := by
      simpa only [← circleFourierEquiv_apply] using lp.memℓp (circleFourierEquiv f)
    apply hmem.mono'
    intro n
    by_cases h : 2 ≤ n.natAbs
    · have hn : (0 : ℝ) ≤ (n.natAbs : ℕ) := by positivity
      have hexp : Real.exp (-((n.natAbs : ℕ) : ℝ) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hnorm : ‖(Real.exp (-((n.natAbs : ℕ) : ℝ) * t) : ℂ)‖ =
          Real.exp (-((n.natAbs : ℕ) : ℝ) * t) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      calc
        ‖twoSidedTailDampedCoeff f t n‖ =
            Real.exp (-((n.natAbs : ℕ) : ℝ) * t) * ‖fourierCoeff f n‖ := by
          rw [twoSidedTailDampedCoeff, ite_eq_left h, norm_mul, hnorm]
        _ ≤ 1 * ‖fourierCoeff f n‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
        _ = ‖fourierCoeff f n‖ := by ring
    · simp [twoSidedTailDampedCoeff, h]⟩

/-- The actual L² synthesis of the full two-sided damped high Fourier tail.  This is an L²
circle object only; no equality with a harmonic cylinder slice is asserted here. -/
noncomputable def twoSidedTailDampedSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 ≤ t) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  circleSynthesize (twoSidedTailDampedLp f t ht)

/-- The two-sided damped high tail is an actual-circle L² contraction at the first retained
indicial rate.  Both frequency signs are retained; this remains a statement about the synthesized
Fourier object, not about a geometric harmonic end. -/
theorem norm_twoSidedTailDampedSynthesize_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖twoSidedTailDampedSynthesize f t ht‖ ≤ Real.exp (-2 * t) * ‖f‖ := by
  rw [twoSidedTailDampedSynthesize]
  calc
    ‖circleSynthesize (twoSidedTailDampedLp f t ht)‖ = ‖twoSidedTailDampedLp f t ht‖ :=
      (circleFourierEquiv.symm).norm_map _
    _ ≤ ‖((Real.exp (-2 * t) : ℝ) : ℂ) • circleFourierEquiv f‖ := by
      apply lp.norm_mono (by norm_num)
      intro n
      simp only [twoSidedTailDampedLp]
      change ‖twoSidedTailDampedCoeff f t n‖ ≤
        ‖((↑(Real.exp (-2 * t)) : ℂ) • circleFourierEquiv f :
          lp (fun _ : ℤ ↦ ℂ) 2) n‖
      rw [show ((↑(Real.exp (-2 * t)) : ℂ) • circleFourierEquiv f :
          lp (fun _ : ℤ ↦ ℂ) 2) n =
          ((Real.exp (-2 * t) : ℝ) : ℂ) * circleFourierEquiv f n by rfl,
        circleFourierEquiv_apply]
      by_cases hn : 2 ≤ n.natAbs
      · have hn' : (2 : ℝ) ≤ (n.natAbs : ℕ) := by exact_mod_cast hn
        calc
          ‖twoSidedTailDampedCoeff f t n‖ =
              Real.exp (-((n.natAbs : ℕ) : ℝ) * t) * ‖fourierCoeff f n‖ := by
            rw [twoSidedTailDampedCoeff, ite_eq_left hn, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
          _ ≤ Real.exp (-2 * t) * ‖fourierCoeff f n‖ :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)
          _ = ‖((Real.exp (-2 * t) : ℝ) : ℂ) * fourierCoeff f n‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.exp_nonneg _)]
      · simp [twoSidedTailDampedCoeff, hn]
    _ = Real.exp (-2 * t) * ‖f‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_nonneg _), (circleFourierEquiv).norm_map]

/-- Fourier coefficients of the two-sided synthesized tail are exactly its specified damped
high-frequency coordinates. -/
@[simp] theorem fourierCoeff_twoSidedTailDampedSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 ≤ t) (n : ℤ) :
    fourierCoeff (twoSidedTailDampedSynthesize f t ht) n = twoSidedTailDampedCoeff f t n := by
  simp [twoSidedTailDampedSynthesize, twoSidedTailDampedLp]

/-- Equality of every genuine circle Fourier coordinate identifies a supplied `L²` slice with
the canonical two-sided damped-tail synthesis.  This is an actual `L²` equality via the Fourier
isometry; deriving its coefficient premise from a flat PDE, and transferring it to a geometric
end, remain separate obligations. -/
theorem eq_twoSidedTailDampedSynthesize_of_fourierCoeff
    (f g : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 ≤ t)
    (hcoeff : ∀ n : ℤ, fourierCoeff g n = twoSidedTailDampedCoeff f t n) :
    g = twoSidedTailDampedSynthesize f t ht := by
  apply circleFourierEquiv.injective
  ext n
  rw [circleFourierEquiv_apply, circleFourierEquiv_apply,
    fourierCoeff_twoSidedTailDampedSynthesize]
  exact hcoeff n

/-- If an actual L² slice has no modes of absolute frequency below two, its two-sided high-tail
synthesis at time zero is the slice itself.  This is an exact Fourier-basis equality in L²; it
does not turn a smooth cylinder field into that synthesis at later times. -/
theorem twoSidedTailDampedSynthesize_zero_eq_of_lowCoeffs_zero
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (hlow : ∀ n : ℤ, n.natAbs < 2 → fourierCoeff f n = 0) :
    twoSidedTailDampedSynthesize f 0 le_rfl = f := by
  apply circleFourierEquiv.injective
  ext n
  rw [circleFourierEquiv_apply, circleFourierEquiv_apply,
    fourierCoeff_twoSidedTailDampedSynthesize]
  by_cases hn : 2 ≤ n.natAbs
  · simp [twoSidedTailDampedCoeff, hn]
  · have hlt : n.natAbs < 2 := Nat.lt_of_not_ge hn
    simp [twoSidedTailDampedCoeff, hn, hlow n hlt]

/-- The actual L2 positive Fourier tail at time `t >= 0`. -/
noncomputable def positiveTailDampedSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 ≤ t) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  circleSynthesize (positiveTailDampedLp f t ht)

/-- The actual `L²` positive tail is a contraction at the first retained indicial rate.  This is
an `L²` Fourier-isometry estimate on the exact flat circle: it does not identify the curve with a
geometric harmonic end or assert any weighted-in-time Sobolev regularity. -/
theorem norm_positiveTailDampedSynthesize_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖positiveTailDampedSynthesize f t ht‖ ≤ Real.exp (-2 * t) * ‖f‖ := by
  rw [positiveTailDampedSynthesize]
  calc
    ‖circleSynthesize (positiveTailDampedLp f t ht)‖ = ‖positiveTailDampedLp f t ht‖ :=
      (circleFourierEquiv.symm).norm_map _
    _ ≤ ‖((Real.exp (-2 * t) : ℝ) : ℂ) • circleFourierEquiv f‖ := by
      apply lp.norm_mono (by norm_num)
      intro n
      simp only [positiveTailDampedLp]
      change ‖positiveTailDampedCoeff f t n‖ ≤
        ‖((↑(Real.exp (-2 * t)) : ℂ) • circleFourierEquiv f :
          lp (fun _ : ℤ ↦ ℂ) 2) n‖
      rw [show ((↑(Real.exp (-2 * t)) : ℂ) • circleFourierEquiv f :
          lp (fun _ : ℤ ↦ ℂ) 2) n =
          ((Real.exp (-2 * t) : ℝ) : ℂ) * circleFourierEquiv f n by rfl,
        circleFourierEquiv_apply]
      by_cases hn : (2 : ℤ) ≤ n
      · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
        calc
          ‖positiveTailDampedCoeff f t n‖ =
              Real.exp (-(n : ℝ) * t) * ‖fourierCoeff f n‖ := by
            rw [positiveTailDampedCoeff, ite_eq_left hn, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
          _ ≤ Real.exp (-2 * t) * ‖fourierCoeff f n‖ :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)
          _ = ‖((Real.exp (-2 * t) : ℝ) : ℂ) * fourierCoeff f n‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.exp_nonneg _)]
      · simp [positiveTailDampedCoeff, hn]
    _ = Real.exp (-2 * t) * ‖f‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_nonneg _), (circleFourierEquiv).norm_map]

/-- The full integer-indexed Fourier summand of the damped positive tail.  Frequencies below
two are zero through `positiveTailDampedCoeff`; retaining them makes the series match the
canonical `ℓ²` synthesis without an unproved reindexing step. -/
def positiveTailDampedIntFourierTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (n : ℤ) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  positiveTailDampedCoeff f t n • @fourierLp (2 * Real.pi) inferInstance 2 inferInstance n

/-- The canonical damped positive-tail synthesis is the `L²` sum of its full Fourier series.
This is a value identity only; it has no differentiation or geometric-end content. -/
theorem hasSum_positiveTailDampedIntFourierSeries
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 ≤ t) :
    HasSum (positiveTailDampedIntFourierTerm f t) (positiveTailDampedSynthesize f t ht) := by
  change HasSum (fun n ↦ positiveTailDampedCoeff f t n • fourierLp 2 n)
    (circleSynthesize (positiveTailDampedLp f t ht))
  exact hasSum_circleSynthesize_fourier_series_L2 (positiveTailDampedLp f t ht)

/-- An integer-indexed summable family whose modes below frequency two vanish can be reindexed
by the natural tail `2, 3, …` without changing its sum. -/
theorem hasSum_nat_of_int_eq_zero_of_lt_two
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    {F : ℤ → G} {x : G} (hF : HasSum F x)
    (hvanish : ∀ n : ℤ, n < 2 → F n = 0) :
    HasSum (fun k : ℕ ↦ F (↑(k + 2) : ℤ)) x := by
  have hnat : HasSum (fun n : ℕ ↦ F (n : ℤ)) x := by
    refine hF.nat_add_neg_add_one.congr_fun (fun n ↦ ?_)
    have hneg : F (-1 + -(n : ℤ)) = 0 := hvanish _ (by omega)
    simp [hneg]
  have hzero : ∑ i ∈ Finset.range 2, F (i : ℤ) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [hvanish 0 (by norm_num), hvanish 1 (by norm_num)]
  simpa [hzero] using (hasSum_nat_add_iff' 2).mpr hnat

/-- The natural positive Fourier series used in the termwise-differentiation theorem sums to
the canonical damped-tail `L²` synthesis. -/
theorem hasSum_positiveTailDampedFourierSeries
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 ≤ t) :
    HasSum (fun k : ℕ ↦ positiveTailDampedFourierTerm f k t)
      (positiveTailDampedSynthesize f t ht) := by
  have hvanish (n : ℤ) (hn : n < 2) :
      positiveTailDampedIntFourierTerm f t n = 0 := by
    rw [positiveTailDampedIntFourierTerm, positiveTailDampedCoeff, ite_eq_right (by omega)]
    simp
  have hsum := hasSum_nat_of_int_eq_zero_of_lt_two
    (hasSum_positiveTailDampedIntFourierSeries f t ht) hvanish
  refine hsum.congr_fun (fun k ↦ ?_)
  rw [positiveTailDampedFourierTerm, positiveTailDampedIntFourierTerm,
    positiveTailDampedCoeff, ite_eq_left (by omega)]
  push_cast
  rfl

/-- The time-damped synthesized tail has the prescribed positive Fourier coefficients. -/
@[simp] theorem fourierCoeff_positiveTailDampedSynthesize
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 ≤ t) (n : ℤ) :
    fourierCoeff (positiveTailDampedSynthesize f t ht) n = positiveTailDampedCoeff f t n := by
  simp [positiveTailDampedSynthesize, positiveTailDampedLp]

/-- Equality of every genuine circle Fourier coordinate identifies a supplied `L²` slice with
the canonical damped positive-tail synthesis.  This is an actual `L²` equality via the Fourier
isometry, not a pointwise Fourier-series argument; the coefficient hypothesis must still be
obtained from the relevant cylinder PDE and data conditions. -/
theorem eq_positiveTailDampedSynthesize_of_fourierCoeff
    (f g : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (ht : 0 ≤ t)
    (hcoeff : ∀ n : ℤ, fourierCoeff g n = positiveTailDampedCoeff f t n) :
    g = positiveTailDampedSynthesize f t ht := by
  apply circleFourierEquiv.injective
  ext n
  rw [circleFourierEquiv_apply, circleFourierEquiv_apply,
    fourierCoeff_positiveTailDampedSynthesize]
  exact hcoeff n

/-- The damped positive-tail synthesis has the prescribed initial L2 slice at cylinder time zero.
This is an equality in the actual circle L2 space; it does not assert a pointwise boundary trace
or a geometric-end extension. -/
theorem positiveTailDampedSynthesize_zero
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) :
    positiveTailDampedSynthesize f 0 (by norm_num) = positiveTailSynthesize f := by
  apply circleFourierEquiv.injective
  ext n
  rw [circleFourierEquiv_apply, circleFourierEquiv_apply,
    fourierCoeff_positiveTailDampedSynthesize,
    fourierCoeff_positiveTailSynthesize]
  simp [positiveTailDampedCoeff]


/-- Each damped Fourier coefficient has the expected first longitudinal derivative. -/
theorem hasDerivAt_positiveTailDampedCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ positiveTailDampedCoeff f s n)
      (-(n : ℂ) * positiveTailDampedCoeff f t n) t := by
  by_cases h : (2 : ℤ) ≤ n
  · have hd := ((Indicial.hasDerivAt_exp_mul (-(n : ℝ)) t).ofReal_comp).mul_const
      (fourierCoeff f n)
    simpa [positiveTailDampedCoeff, h, Complex.ofReal_neg, Complex.ofReal_mul,
      mul_assoc] using hd
  · simpa [positiveTailDampedCoeff, h] using (hasDerivAt_const (x := t) (c := (0 : ℂ)))

/-- Each explicit damped coefficient is smooth in the flat cylinder coordinate. This is the
modewise regularity prerequisite for applying the flat Fourier-collar trace estimates; it does
not provide their required modewise energy summability or identify a geometric collar. -/
theorem contDiff_positiveTailDampedCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (n : ℤ) :
    ContDiff ℝ 2 (fun t ↦ positiveTailDampedCoeff f t n) := by
  by_cases hn : (2 : ℤ) ≤ n
  · have hfun : (fun t ↦ positiveTailDampedCoeff f t n) =
        fun t ↦ (Real.exp (-(n : ℝ) * t) : ℂ) * fourierCoeff f n := by
      funext t
      simp [positiveTailDampedCoeff, hn]
    rw [hfun]
    have hexp : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t)) := by
      fun_prop
    exact (Complex.ofRealCLM.contDiff.comp hexp).mul contDiff_const
  · simpa [positiveTailDampedCoeff, hn] using
      (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℂ)))

/-- A positive longitudinal translation preserves the `C²` mode regularity required by the
flat collar trace theorem.  This is still only a coefficientwise fact and supplies no
modewise collar-energy summability or geometric collar identification. -/
theorem contDiff_positiveTailDampedCoeff_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (s : ℝ) (n : ℤ) :
    ContDiff ℝ 2 (fun t ↦ positiveTailDampedCoeff f (t + s) n) := by
  exact (contDiff_positiveTailDampedCoeff f n).comp (contDiff_id.add contDiff_const)

/-- The derivative coefficient itself has the expected derivative, yielding the flat mode ODE. -/
theorem hasDerivAt_positiveTailDampedCoeff_deriv
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ -(n : ℂ) * positiveTailDampedCoeff f s n)
      ((n : ℂ) ^ 2 * positiveTailDampedCoeff f t n) t := by
  have hd := (hasDerivAt_positiveTailDampedCoeff f n t).const_mul (-(n : ℂ))
  convert hd using 1 <;> ring

/-- The first ordinary derivative of a damped coefficient is its exact Fourier multiplier.
Together with the following second-derivative identity, this makes the flat collar energy
integrands explicit; it does not prove their modewise summability or a geometric trace theorem. -/
theorem deriv_positiveTailDampedCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (n : ℤ) (t : ℝ) :
    deriv (fun s ↦ positiveTailDampedCoeff f s n) t =
      -(n : ℂ) * positiveTailDampedCoeff f t n :=
  (hasDerivAt_positiveTailDampedCoeff f n t).deriv

/-- The second ordinary derivative of a damped coefficient is the exact square Fourier
multiplier. This is a modewise flat identity only, not a collar summability or conormal result. -/
theorem deriv_deriv_positiveTailDampedCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (n : ℤ) (t : ℝ) :
    deriv (deriv (fun s ↦ positiveTailDampedCoeff f s n)) t =
      (n : ℂ) ^ 2 * positiveTailDampedCoeff f t n := by
  have hfirst : deriv (fun s ↦ positiveTailDampedCoeff f s n) =
      fun s ↦ -(n : ℂ) * positiveTailDampedCoeff f s n := by
    funext s
    exact deriv_positiveTailDampedCoeff f n s
  rw [hfirst]
  exact (hasDerivAt_positiveTailDampedCoeff_deriv f n t).deriv

/-- The first derivative of the translated coefficient is the same exact Fourier multiplier.
It puts the first collar integrand into its concrete shifted flat form, but proves no summability
of the modewise energies. -/
theorem deriv_positiveTailDampedCoeff_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (s n : ℝ) (m : ℤ) :
    deriv (fun t ↦ positiveTailDampedCoeff f (t + s) m) n =
      -(m : ℂ) * positiveTailDampedCoeff f (n + s) m := by
  have hshift : HasDerivAt (fun t : ℝ ↦ t + s) 1 n := by
    simpa using (hasDerivAt_id n).add_const s
  change deriv ((fun t ↦ positiveTailDampedCoeff f t m) ∘ fun t ↦ t + s) n = _
  simpa using (HasDerivAt.scomp n (hasDerivAt_positiveTailDampedCoeff f m (n + s)) hshift).deriv

/-- The second derivative of the translated coefficient is the exact square Fourier multiplier.
Together with the shifted `C²` result this discharges the pointwise regularity and derivative
identification premises of the flat conormal model, but not its essential summability premise. -/
theorem deriv_deriv_positiveTailDampedCoeff_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (s n : ℝ) (m : ℤ) :
    deriv (deriv (fun t ↦ positiveTailDampedCoeff f (t + s) m)) n =
      (m : ℂ) ^ 2 * positiveTailDampedCoeff f (n + s) m := by
  have hfirst : deriv (fun t ↦ positiveTailDampedCoeff f (t + s) m) =
      fun t ↦ -(m : ℂ) * positiveTailDampedCoeff f (t + s) m := by
    funext t
    exact deriv_positiveTailDampedCoeff_shift f s t m
  rw [hfirst]
  have hshift : HasDerivAt (fun t : ℝ ↦ t + s) 1 n := by
    simpa using (hasDerivAt_id n).add_const s
  change deriv ((fun t ↦ -(m : ℂ) * positiveTailDampedCoeff f t m) ∘ fun t ↦ t + s) n = _
  simpa using
    (HasDerivAt.scomp n (hasDerivAt_positiveTailDampedCoeff_deriv f m (n + s)) hshift).deriv

/-- On a positive flat collar, each natural positive mode has a concrete finite first-derivative
energy bound.  The estimate is still modewise: it is one ingredient toward, but not a proof of,
the `Summable` collar-energy premise of the flat conormal trace theorem. -/
theorem intervalIntegral_norm_sq_deriv_positiveTailDampedCoeff_shift_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (k : ℕ) :
    (∫ t in (0 : ℝ)..a,
      ‖deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (↑(k + 2) : ℤ)) t‖ ^ 2)
      ≤ a * (‖f‖ * (((k + 2 : ℕ) : ℝ) *
        Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)))) ^ 2 := by
  have hcont : Continuous fun t : ℝ ↦
      ‖deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (↑(k + 2) : ℤ)) t‖ ^ 2 := by
    exact ((contDiff_positiveTailDampedCoeff_shift f s (↑(k + 2) : ℤ)).continuous_deriv
      (by norm_num)).norm.pow 2
  calc
    (∫ t in (0 : ℝ)..a,
      ‖deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (↑(k + 2) : ℤ)) t‖ ^ 2)
      ≤ ∫ _t in (0 : ℝ)..a, (‖f‖ * (((k + 2 : ℕ) : ℝ) *
        Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)))) ^ 2 := by
        refine intervalIntegral.integral_mono_on ha.le (hcont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) ?_
        intro t ht
        rw [deriv_positiveTailDampedCoeff_shift]
        have hbase0 : 0 ≤ ‖f‖ * (((k + 2 : ℕ) : ℝ) *
            Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ))) :=
          mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (Real.exp_nonneg _))
        rw [sq_le_sq₀ (norm_nonneg _) hbase0]
        have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
        have htime : s / 2 ≤ t + s := by linarith [ht.1]
        have harg : -((k + 2 : ℕ) : ℝ) * (t + s) ≤
            -(s / 2) * ((k + 2 : ℕ) : ℝ) := by nlinarith
        have hexp : Real.exp (-((k + 2 : ℕ) : ℝ) * (t + s)) ≤
            Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)) := Real.exp_le_exp.mpr harg
        rw [positiveTailDampedCoeff, ite_eq_left (by omega), norm_mul, norm_neg,
          Complex.norm_intCast, abs_of_nonneg (by positivity), norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
        calc
          ((k + 2 : ℕ) : ℝ) *
              (Real.exp (-((k + 2 : ℕ) : ℝ) * (t + s)) *
                ‖fourierCoeff f (↑(k + 2) : ℤ)‖)
              ≤ ((k + 2 : ℕ) : ℝ) *
                (Real.exp (-((k + 2 : ℕ) : ℝ) * (t + s)) * ‖f‖) := by gcongr
          _ ≤ ((k + 2 : ℕ) : ℝ) *
                (Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)) * ‖f‖) := by gcongr
          _ = ‖f‖ * (((k + 2 : ℕ) : ℝ) *
                Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ))) := by ring
    _ = a * (‖f‖ * (((k + 2 : ℕ) : ℝ) *
        Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)))) ^ 2 := by
        rw [intervalIntegral.integral_const]
        ring

/-- On a positive flat collar, each natural positive mode has a concrete finite
second-derivative energy bound.  Together with the preceding first-order estimate this remains
only a modewise input toward the required summed flat conormal energy. -/
theorem intervalIntegral_norm_sq_deriv_deriv_positiveTailDampedCoeff_shift_le
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (k : ℕ) :
    (∫ t in (0 : ℝ)..a,
      ‖deriv (deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (↑(k + 2) : ℤ))) t‖ ^ 2)
      ≤ a * (‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
        Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)))) ^ 2 := by
  have hfun : (fun t : ℝ ↦
      deriv (deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (↑(k + 2) : ℤ))) t) =
      fun t ↦ ((↑(k + 2) : ℤ) : ℂ) ^ 2 *
        positiveTailDampedCoeff f (t + s) (↑(k + 2) : ℤ) := by
    funext t
    exact deriv_deriv_positiveTailDampedCoeff_shift f s t (↑(k + 2) : ℤ)
  have hcont : Continuous fun t : ℝ ↦
      ‖deriv (deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (↑(k + 2) : ℤ))) t‖ ^ 2 := by
    have hcont' : Continuous fun t : ℝ ↦ ‖((↑(k + 2) : ℤ) : ℂ) ^ 2 *
        positiveTailDampedCoeff f (t + s) (↑(k + 2) : ℤ)‖ ^ 2 :=
      (continuous_const.mul
        (contDiff_positiveTailDampedCoeff_shift f s (↑(k + 2) : ℤ)).continuous).norm.pow 2
    exact hcont'.congr fun t ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (congrFun hfun t).symm
  calc
    (∫ t in (0 : ℝ)..a,
      ‖deriv (deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (↑(k + 2) : ℤ))) t‖ ^ 2)
      ≤ ∫ _t in (0 : ℝ)..a, (‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
        Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)))) ^ 2 := by
        refine intervalIntegral.integral_mono_on ha.le (hcont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) ?_
        intro t ht
        rw [deriv_deriv_positiveTailDampedCoeff_shift]
        have hbase0 : 0 ≤ ‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
            Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ))) :=
          mul_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
        rw [sq_le_sq₀ (norm_nonneg _) hbase0]
        have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
        have htime : s / 2 ≤ t + s := by linarith [ht.1]
        have harg : -((k + 2 : ℕ) : ℝ) * (t + s) ≤
            -(s / 2) * ((k + 2 : ℕ) : ℝ) := by nlinarith
        have hexp : Real.exp (-((k + 2 : ℕ) : ℝ) * (t + s)) ≤
            Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)) := Real.exp_le_exp.mpr harg
        rw [positiveTailDampedCoeff, ite_eq_left (by omega), norm_mul, norm_pow,
          Complex.norm_intCast, abs_of_nonneg (by positivity), norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
        calc
          ((k + 2 : ℕ) : ℝ) ^ 2 *
              (Real.exp (-((k + 2 : ℕ) : ℝ) * (t + s)) *
                ‖fourierCoeff f (↑(k + 2) : ℤ)‖)
              ≤ ((k + 2 : ℕ) : ℝ) ^ 2 *
                (Real.exp (-((k + 2 : ℕ) : ℝ) * (t + s)) * ‖f‖) := by gcongr
          _ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 *
                (Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)) * ‖f‖) := by gcongr
          _ = ‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
                Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ))) := by ring
    _ = a * (‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
        Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)))) ^ 2 := by
        rw [intervalIntegral.integral_const]
        ring

/-- The explicit first-derivative collar majorants are summable over the natural positive tail.
This is the summability of the upper bounds themselves, prior to assembling the exact collar
energy or reindexing it over all integers. -/
theorem summable_firstDerivativeCollarMajorant_positiveTailDampedCoeff_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a : ℝ} (hs : 0 < s) : Summable fun k : ℕ ↦
    a * (‖f‖ * (((k + 2 : ℕ) : ℝ) *
      Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)))) ^ 2 := by
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-s * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 hs
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-s * ((k + 2 : ℕ) : ℝ)) := by
    simpa using (summable_nat_add_iff 2).mpr hbase
  have hmain := htail.mul_left (a * ‖f‖ ^ 2)
  refine hmain.congr ?_
  intro k
  have hexp : (Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ))) ^ 2 =
      Real.exp (-s * ((k + 2 : ℕ) : ℝ)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, mul_pow, hexp]
  ring

/-- The explicit second-derivative collar majorants are summable over the natural positive tail.
This remains a bound-series fact, not yet the exact integer-indexed trace-energy premise. -/
theorem summable_secondDerivativeCollarMajorant_positiveTailDampedCoeff_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a : ℝ} (hs : 0 < s) : Summable fun k : ℕ ↦
    a * (‖f‖ * ((((k + 2 : ℕ) : ℝ) ^ 2) *
      Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)))) ^ 2 := by
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 4 * Real.exp (-s * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 4 hs
  have htail : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-s * ((k + 2 : ℕ) : ℝ)) := by
    simpa using (summable_nat_add_iff 2).mpr hbase
  have hmain := htail.mul_left (a * ‖f‖ ^ 2)
  refine hmain.congr ?_
  intro k
  have hexp : (Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ))) ^ 2 =
      Real.exp (-s * ((k + 2 : ℕ) : ℝ)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, mul_pow, hexp]
  ring

/-- The exact first/second longitudinal collar energy of the natural positive tail is summable.
This is the fully assembled modewise flat energy on frequencies `2,3,…`; it is not yet a
geometric collar estimate or a transfer to the paper's boundary. -/
theorem summable_natural_conormalCollarEnergy_positiveTailDampedCoeff_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a) : Summable fun k : ℕ ↦
    (1 + ((k + 2 : ℕ) : ℝ) ^ 2) *
      (∫ t in (0 : ℝ)..a,
        ‖deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (↑(k + 2) : ℤ)) t‖ ^ 2) +
      ∫ t in (0 : ℝ)..a,
        ‖deriv (deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (↑(k + 2) : ℤ))) t‖ ^ 2 := by
  have h2base : Summable fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-s * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 hs
  have h4base : Summable fun n : ℕ ↦
      (n : ℝ) ^ 4 * Real.exp (-s * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 4 hs
  have h2 : Summable fun k : ℕ ↦
      a * ‖f‖ ^ 2 * (((k + 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-s * ((k + 2 : ℕ) : ℝ))) := by
    exact ((summable_nat_add_iff 2).mpr h2base).mul_left _
  have h4 : Summable fun k : ℕ ↦
      a * ‖f‖ ^ 2 * (((k + 2 : ℕ) : ℝ) ^ 4 *
        Real.exp (-s * ((k + 2 : ℕ) : ℝ))) := by
    exact ((summable_nat_add_iff 2).mpr h4base).mul_left _
  have hfirst : Summable fun k : ℕ ↦
      (1 + ((k + 2 : ℕ) : ℝ) ^ 2) *
        (a * (‖f‖ * (((k + 2 : ℕ) : ℝ) *
          Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ)))) ^ 2) := by
    have hsum := h2.add h4
    refine hsum.congr ?_
    intro k
    have hexp : (Real.exp (-(s / 2) * ((k + 2 : ℕ) : ℝ))) ^ 2 =
        Real.exp (-s * ((k + 2 : ℕ) : ℝ)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, mul_pow, hexp]
    ring
  have hsecond := summable_secondDerivativeCollarMajorant_positiveTailDampedCoeff_shift f hs
    (a := a)
  have hmajor := hfirst.add hsecond
  refine hmajor.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · apply add_nonneg
    · exact mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ sq_nonneg _)
    · exact intervalIntegral.integral_nonneg ha.le fun _ _ ↦ sq_nonneg _
  · gcongr
    · exact intervalIntegral_norm_sq_deriv_positiveTailDampedCoeff_shift_le f hs ha k
    · exact intervalIntegral_norm_sq_deriv_deriv_positiveTailDampedCoeff_shift_le f hs ha k

/-- The translated positive tail meets the exact integer-indexed summability premise of the
flat Fourier conormal trace theorem.  Negative and low modes vanish explicitly; this remains a
flat model result and does not identify a geometric collar, trace, or conormal field. -/
theorem summable_conormalCollarEnergy_positiveTailDampedCoeff_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a) : Summable fun n : ℤ ↦
    (1 + (n : ℝ) ^ 2) *
      (∫ t in (0 : ℝ)..a,
        ‖deriv (fun r ↦ positiveTailDampedCoeff f (r + s) n) t‖ ^ 2) +
      ∫ t in (0 : ℝ)..a,
        ‖deriv (deriv (fun r ↦ positiveTailDampedCoeff f (r + s) n)) t‖ ^ 2 := by
  let E : ℤ → ℝ := fun n ↦
    (1 + (n : ℝ) ^ 2) *
      (∫ t in (0 : ℝ)..a,
        ‖deriv (fun r ↦ positiveTailDampedCoeff f (r + s) n) t‖ ^ 2) +
      ∫ t in (0 : ℝ)..a,
        ‖deriv (deriv (fun r ↦ positiveTailDampedCoeff f (r + s) n)) t‖ ^ 2
  change Summable E
  have htail := summable_natural_conormalCollarEnergy_positiveTailDampedCoeff_shift f hs ha
  change Summable (fun k : ℕ ↦ E (↑(k + 2) : ℤ)) at htail
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact (summable_nat_add_iff 2).mp htail
  · refine summable_zero.congr ?_
    intro k
    have hk : ¬ (2 : ℤ) ≤ -(k : ℤ) := by omega
    change 0 = E (-(k : ℤ))
    symm
    dsimp [E]
    have hfirst : (fun t : ℝ ↦
        deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (-(k : ℤ))) t) = fun _ ↦ 0 := by
      funext t
      rw [deriv_positiveTailDampedCoeff_shift f s t (-(k : ℤ)), positiveTailDampedCoeff,
        ite_eq_right hk]
      simp
    have hsecond : (fun t : ℝ ↦
        deriv (deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (-(k : ℤ)))) t) = fun _ ↦ 0 := by
      funext t
      rw [deriv_deriv_positiveTailDampedCoeff_shift f s t (-(k : ℤ)), positiveTailDampedCoeff,
        ite_eq_right hk]
      simp
    have hfirst' (t : ℝ) :
        deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (-(k : ℤ))) t = 0 :=
      congrFun hfirst t
    have hsecond' (t : ℝ) :
        deriv (deriv (fun r ↦ positiveTailDampedCoeff f (r + s) (-(k : ℤ)))) t = 0 :=
      congrFun hsecond t
    simp_rw [hfirst', hsecond']
    simp

/-- Coefficientwise, the time-damped positive-tail synthesis satisfies `a_n'' = n² a_n`.

This remains a scalar coefficient statement.  It does not yet establish a derivative of the
`Lp`-valued synthesis or interchange differentiation with its Fourier series. -/
theorem positiveTailDampedCoeff_modeEquation
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ positiveTailDampedCoeff f s n)
      (-(n : ℂ) * positiveTailDampedCoeff f t n) t ∧
    HasDerivAt (fun s ↦ -(n : ℂ) * positiveTailDampedCoeff f s n)
      ((n : ℂ) ^ 2 * positiveTailDampedCoeff f t n) t :=
  ⟨hasDerivAt_positiveTailDampedCoeff f n t,
    hasDerivAt_positiveTailDampedCoeff_deriv f n t⟩

/-- At each strictly positive cylinder time, the canonical `L²` damped tail agrees almost
everywhere with the absolutely summable series of its actual `L²` Fourier-term representatives.
This is a fixed-slice representative statement only: it does not provide joint measurability in
`(t, θ)`, a product-measure identification, weak two-variable derivatives, or a geometric-end
transfer. -/
theorem ae_eq_tsum_positiveTailDampedFourierTerms
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    positiveTailDampedSynthesize f t ht.le =ᵐ[
      @AddCircle.haarAddCircle (2 * Real.pi) inferInstance]
      fun θ ↦ ∑' k : ℕ, positiveTailDampedFourierTerm f k t θ := by
  have hnorm : Summable (fun k : ℕ ↦ ‖positiveTailDampedFourierTerm f k t‖) := by
    simpa only [positiveTailDampedFourierTerm, norm_smul,
      orthonormal_fourier.norm_eq_one, mul_one] using
      summable_damped_positiveTail_fourierCoeff f ht
  have hcoe := Lp.coeFn_tsum
    (f := fun k : ℕ ↦ positiveTailDampedFourierTerm f k t)
    (tsum_enorm_ne_top_iff_summable_norm.mpr hnorm)
  rw [← (hasSum_positiveTailDampedFourierSeries f t ht.le).tsum_eq]
  exact hcoe

/-- The explicit pointwise positive Fourier series, with the actual continuous characters rather
than arbitrary representatives of their `L²` classes.  The following theorem establishes its
joint continuity only after a positive time shift. -/
noncomputable def positiveTailDampedFourierPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  ∑' k : ℕ, ((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) θ

/-- At positive time, the concrete pointwise Fourier representative is bounded uniformly in the
angular variable by its exact damped coefficient `ℓ¹` mass. This does not estimate that mass by a
specified decay rate and does not identify a geometric end. -/
theorem norm_positiveTailDampedFourierPointwise_le_tsum_norm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    ‖positiveTailDampedFourierPointwise f t θ‖ ≤
      ∑' k : ℕ, ‖(Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ)‖ := by
  have hnorm : Summable (fun k : ℕ ↦
      ‖(((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) θ)‖) := by
    simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] using
      summable_damped_positiveTail_fourierCoeff f ht
  calc
    ‖positiveTailDampedFourierPointwise f t θ‖ =
        ‖∑' k : ℕ, (((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
          fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) θ)‖ := rfl
    _ ≤ ∑' k : ℕ, ‖((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
          fourierCoeff f (↑(k + 2) : ℤ)) * fourier (↑(k + 2) : ℤ) θ‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ = ∑' k : ℕ, ‖(Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
          fourierCoeff f (↑(k + 2) : ℤ)‖ := by
      apply tsum_congr
      intro k
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

/-- At positive time, the pointwise Fourier tail is uniformly controlled by the initial `L²`
norm times the explicit damped numerical tail. This is a flat-circle estimate only: it has no
geometric-end interpretation and does not by itself state a closed-form rate for the numerical
series. -/
theorem norm_positiveTailDampedFourierPointwise_le_norm_mul_tsum_exp
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    ‖positiveTailDampedFourierPointwise f t θ‖ ≤
      ‖f‖ * ∑' k : ℕ, Real.exp (-t * ((k + 2 : ℕ) : ℝ)) := by
  have hleft := summable_damped_positiveTail_fourierCoeff f ht
  have hright : Summable (fun k : ℕ ↦ ‖f‖ *
      Real.exp (-t * ((k + 2 : ℕ) : ℝ))) := by
    have hgeom : Summable (fun k : ℕ ↦ Real.exp (-t * ((k + 2 : ℕ) : ℝ))) := by
      simpa using Real.summable_exp_nat_mul_of_ge (c := -t) (by linarith)
        (f := fun k ↦ k + 2) (fun k ↦ by exact_mod_cast Nat.le_add_right k 2)
    exact hgeom.mul_left _
  calc
    ‖positiveTailDampedFourierPointwise f t θ‖ ≤
        ∑' k : ℕ, ‖(Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
          fourierCoeff f (↑(k + 2) : ℤ)‖ :=
      norm_positiveTailDampedFourierPointwise_le_tsum_norm f ht θ
    _ ≤ ∑' k : ℕ, ‖f‖ * Real.exp (-t * ((k + 2 : ℕ) : ℝ)) := by
      apply Summable.tsum_le_tsum _ hleft hright
      intro k
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_nonneg _)]
      have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
      calc
        Real.exp (-((k + 2 : ℕ) : ℝ) * t) * ‖fourierCoeff f (↑(k + 2) : ℤ)‖ ≤
            Real.exp (-((k + 2 : ℕ) : ℝ) * t) * ‖f‖ :=
          mul_le_mul_of_nonneg_left hcoeff (Real.exp_nonneg _)
        _ = ‖f‖ * Real.exp (-t * ((k + 2 : ℕ) : ℝ)) := by ring
    _ = ‖f‖ * ∑' k : ℕ, Real.exp (-t * ((k + 2 : ℕ) : ℝ)) := tsum_mul_left

/-- Closed geometric-series form of the uniform flat-circle positive-tail bound. The denominator
is positive because this theorem is restricted to positive time. It still does not construct a
geometric regular end, a harmonic expansion there, or either paper interface field. -/
theorem norm_positiveTailDampedFourierPointwise_le_geometric
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    ‖positiveTailDampedFourierPointwise f t θ‖ ≤
      ‖f‖ * (Real.exp (-2 * t) * (1 - Real.exp (-t))⁻¹) := by
  have hratio_nonneg : 0 ≤ Real.exp (-t) := Real.exp_nonneg _
  have hratio_lt_one : Real.exp (-t) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hseries :
      (∑' k : ℕ, Real.exp (-t * ((k + 2 : ℕ) : ℝ))) =
        Real.exp (-2 * t) * (1 - Real.exp (-t))⁻¹ := by
    calc
      (∑' k : ℕ, Real.exp (-t * ((k + 2 : ℕ) : ℝ))) =
          ∑' k : ℕ, Real.exp (-2 * t) * Real.exp (-t) ^ k := by
        apply tsum_congr
        intro k
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      _ = Real.exp (-2 * t) * ∑' k : ℕ, Real.exp (-t) ^ k := tsum_mul_left
      _ = Real.exp (-2 * t) * (1 - Real.exp (-t))⁻¹ := by
        rw [tsum_geometric_of_lt_one hratio_nonneg hratio_lt_one]
  calc
    ‖positiveTailDampedFourierPointwise f t θ‖ ≤
        ‖f‖ * ∑' k : ℕ, Real.exp (-t * ((k + 2 : ℕ) : ℝ)) :=
      norm_positiveTailDampedFourierPointwise_le_norm_mul_tsum_exp f ht θ
    _ = ‖f‖ * (Real.exp (-2 * t) * (1 - Real.exp (-t))⁻¹) := by rw [hseries]

/-- Beyond the explicit flat-cylinder time `log 2`, the canonical pointwise positive Fourier
tail has a uniform angular rate-two bound. This proves a bound for the constructed circle
representative only; it neither identifies the paper's `supAbs` field nor transfers to a
geometric regular end. -/
theorem norm_positiveTailDampedFourierPointwise_le_two_mul_norm_mul_exp_neg_two
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : Real.log 2 ≤ t) (θ : AddCircle (2 * Real.pi)) :
    ‖positiveTailDampedFourierPointwise f t θ‖ ≤
      2 * ‖f‖ * Real.exp (-2 * t) := by
  have htpos : 0 < t := lt_of_lt_of_le (Real.log_pos (by norm_num)) ht
  have hratio : Real.exp (-t) ≤ 1 / 2 := by
    calc
      Real.exp (-t) ≤ Real.exp (-Real.log 2) :=
        Real.exp_le_exp.mpr (neg_le_neg ht)
      _ = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
  have hdenpos : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    linarith
  have hinv : (1 - Real.exp (-t))⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hdenpos).mpr
    nlinarith
  calc
    ‖positiveTailDampedFourierPointwise f t θ‖ ≤
        ‖f‖ * (Real.exp (-2 * t) * (1 - Real.exp (-t))⁻¹) :=
      norm_positiveTailDampedFourierPointwise_le_geometric f htpos θ
    _ ≤ ‖f‖ * (Real.exp (-2 * t) * 2) := by gcongr
    _ = 2 * ‖f‖ * Real.exp (-2 * t) := by ring

/-- The explicit pointwise positive Fourier series is jointly continuous on every closed positive
tail. This produces a concrete candidate for the missing product representative, but does not
yet identify its slices with the `L²` tail or prove a product-measure/Fubini identity. -/
theorem continuousOn_uncurry_positiveTailDampedFourierPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    ContinuousOn (Function.uncurry (positiveTailDampedFourierPointwise f))
      (Set.Ici s ×ˢ Set.univ) := by
  unfold positiveTailDampedFourierPointwise Function.uncurry
  let u : ℕ → ℝ := fun k ↦ ‖f‖ *
    Real.exp (-s * ((k + 2 : ℕ) : ℝ))
  have hbase : Summable fun n : ℕ ↦ Real.exp (-s * (n : ℝ)) := by
    simpa using Real.summable_exp_nat_mul_of_ge (c := -s) (by linarith)
      (f := fun k : ℕ ↦ k) (fun k ↦ le_rfl)
  have htail : Summable fun k : ℕ ↦
      Real.exp (-s * ((k + 2 : ℕ) : ℝ)) := by
    simpa using (summable_nat_add_iff 2).mpr hbase
  have hu : Summable u := htail.mul_left ‖f‖
  apply continuousOn_tsum (u := u)
  · intro k
    fun_prop
  · exact hu
  · intro k p hp
    rcases hp with ⟨ht, -⟩
    have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left ht hk
    have harg : -((k + 2 : ℕ) : ℝ) * p.1 ≤
        -((k + 2 : ℕ) : ℝ) * s := by
      nlinarith [hmul]
    have hexp : Real.exp (-((k + 2 : ℕ) : ℝ) * p.1) ≤
        Real.exp (-((k + 2 : ℕ) : ℝ) * s) := Real.exp_le_exp.mpr harg
    have hcoeff := norm_fourierCoeff_le_norm f (↑(k + 2) : ℤ)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _), fourier_apply, Circle.norm_coe]
    calc
      Real.exp (-((k + 2 : ℕ) : ℝ) * p.1) *
          ‖fourierCoeff f (↑(k + 2) : ℤ)‖ * 1 ≤
          Real.exp (-((k + 2 : ℕ) : ℝ) * p.1) * ‖f‖ * 1 := by gcongr
      _ ≤ Real.exp (-((k + 2 : ℕ) : ℝ) * s) * ‖f‖ * 1 := by gcongr
      _ = u k := by dsimp [u]; ring

/-- One explicit positive Fourier term as a continuous circle function. -/
noncomputable def positiveTailDampedFourierContinuousTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (k : ℕ) (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  (((Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
      fourierCoeff f (↑(k + 2) : ℤ)) • fourier (↑(k + 2) : ℤ))

/-- The continuous circle section defined by the explicit positive Fourier series. -/
noncomputable def positiveTailDampedFourierContinuous
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  ∑' k : ℕ, positiveTailDampedFourierContinuousTerm f k t

/-- At positive time, the continuous Fourier section evaluates to the explicit pointwise series. -/
theorem positiveTailDampedFourierContinuous_apply
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    positiveTailDampedFourierContinuous f t θ =
      positiveTailDampedFourierPointwise f t θ := by
  have hsum : Summable (fun k : ℕ ↦ positiveTailDampedFourierContinuousTerm f k t) := by
    apply Summable.of_norm
    simpa only [positiveTailDampedFourierContinuousTerm, norm_smul,
      fourier_norm, mul_one] using summable_damped_positiveTail_fourierCoeff f ht
  rw [positiveTailDampedFourierContinuous, ← ContinuousMap.tsum_apply hsum θ]
  rfl

/-- The explicit continuous positive Fourier section has exactly the canonical `L²` damped-tail
slice at positive time. This is a one-dimensional section equality, not yet a product-measure or
Fubini theorem. -/
theorem toLp_positiveTailDampedFourierContinuous_eq
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ
      (positiveTailDampedFourierContinuous f t) =
      positiveTailDampedSynthesize f t ht.le := by
  have hsum : Summable (fun k : ℕ ↦ positiveTailDampedFourierContinuousTerm f k t) := by
    apply Summable.of_norm
    simpa only [positiveTailDampedFourierContinuousTerm, norm_smul,
      fourier_norm, mul_one] using summable_damped_positiveTail_fourierCoeff f ht
  rw [positiveTailDampedFourierContinuous]
  rw [(ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ).map_tsum hsum]
  rw [← (hasSum_positiveTailDampedFourierSeries f t ht.le).tsum_eq]
  apply tsum_congr
  intro k
  simp [positiveTailDampedFourierContinuousTerm, positiveTailDampedFourierTerm, fourierLp]

/-- A continuous circle slice which has the canonical damped positive tail as its actual `L²`
class agrees pointwise with the explicit Fourier representative.  The proof uses injectivity of
`ContinuousMap.toLp` for Haar measure, so it closes the fixed-positive-time `L²`-to-pointwise
gap without choosing arbitrary representatives.  It does not derive the displayed `L²` equality
from a PDE, transfer a field from a regular end, or construct the paper's asymptotic map. -/
theorem eq_positiveTailDampedFourierPointwise_of_toLp_eq
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (g : C(AddCircle (2 * Real.pi), ℂ))
    {t : ℝ} (ht : 0 < t)
    (h : ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ g =
      positiveTailDampedSynthesize f t ht.le)
    (θ : AddCircle (2 * Real.pi)) :
    g θ = positiveTailDampedFourierPointwise f t θ := by
  have hcg : g = positiveTailDampedFourierContinuous f t :=
    ContinuousMap.toLp_injective _
      (h.trans (toLp_positiveTailDampedFourierContinuous_eq f ht).symm)
  calc
    g θ = positiveTailDampedFourierContinuous f t θ := DFunLike.congr_fun hcg θ
    _ = positiveTailDampedFourierPointwise f t θ :=
      positiveTailDampedFourierContinuous_apply f ht θ

/-- At positive time the two-sided damped high-frequency Fourier terms are absolutely summable
as continuous circle functions.  Both signs are retained, unlike the one-sided auxiliary tail;
this is still a flat Fourier construction and does not identify a regular-end field. -/
theorem summable_twoSidedTailDampedFourierContinuousTerms
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ ↦ (twoSidedTailDampedCoeff f t n) •
      @fourier (2 * Real.pi) n) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · let u : ℕ → ℝ := fun n ↦ ‖f‖ * Real.exp (-t * n)
    have hu : Summable u := by
      exact (Real.summable_exp_nat_mul_of_ge (c := -t) (by linarith)
        (f := fun n : ℕ ↦ n) (fun n ↦ le_rfl)).mul_left _
    apply Summable.of_norm_bounded hu
    intro n
    rw [norm_smul, fourier_norm, mul_one]
    by_cases hn : 2 ≤ n
    · rw [twoSidedTailDampedCoeff, ite_eq_left (by simpa using hn), norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      have hcoeff := norm_fourierCoeff_le_norm f (n : ℤ)
      calc
        Real.exp (-((n : ℕ) : ℝ) * t) * ‖fourierCoeff f (n : ℤ)‖ ≤
            Real.exp (-((n : ℕ) : ℝ) * t) * ‖f‖ := by gcongr
        _ = u n := by dsimp [u]; ring
    · simp [twoSidedTailDampedCoeff, hn]
      exact mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  · let u : ℕ → ℝ := fun n ↦ ‖f‖ * Real.exp (-t * n)
    have hu : Summable u := by
      exact (Real.summable_exp_nat_mul_of_ge (c := -t) (by linarith)
        (f := fun n : ℕ ↦ n) (fun n ↦ le_rfl)).mul_left _
    apply Summable.of_norm_bounded hu
    intro n
    rw [norm_smul, fourier_norm, mul_one]
    by_cases hn : 2 ≤ n
    · have hnatAbs : (-(n : ℤ)).natAbs = n := by simp
      rw [twoSidedTailDampedCoeff, ite_eq_left (by simpa using hn), hnatAbs, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      have hcoeff := norm_fourierCoeff_le_norm f (-(n : ℤ))
      calc
        Real.exp (-((n : ℕ) : ℝ) * t) * ‖fourierCoeff f (-(n : ℤ))‖ ≤
            Real.exp (-((n : ℕ) : ℝ) * t) * ‖f‖ := by gcongr
        _ = u n := by dsimp [u]; ring
    · simp [twoSidedTailDampedCoeff, hn]
      exact mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)

/-- The continuous signed two-sided Fourier tail may be differentiated termwise at every
positive cylinder time.  This is a flat series theorem only: it does not identify the tail with
a harmonic field on a geometric regular end. -/
theorem hasDerivAt_tsum_twoSidedTailDampedFourierContinuousTerm
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (𝕜 := ℝ)
      (fun s ↦ ∑' n : ℤ,
        twoSidedTailDampedCoeff f s n • @fourier (2 * Real.pi) n)
      (∑' n : ℤ,
        (-((n.natAbs : ℕ) : ℂ) * twoSidedTailDampedCoeff f t n) •
          @fourier (2 * Real.pi) n) t := by
  let u : ℤ → ℝ := fun n ↦ ‖f‖ * ((n.natAbs : ℝ) *
    Real.exp (-(t / 2) * (n.natAbs : ℝ)))
  have hbase : Summable fun n : ℕ ↦
      (n : ℝ) ^ 1 * Real.exp (-(t / 2) * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 (by linarith)
  have hu : Summable u := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [u, pow_one] using hbase.mul_left ‖f‖
  have ht_mem : t ∈ Set.Ioi (t / 2) := by
    change t / 2 < t
    linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (t / 2)) (y₀ := t) (y := t) hu
    isOpen_Ioi isPreconnected_Ioi
    (fun n s hs ↦ hasDerivAt_twoSidedTailDampedFourierContinuousTerm f n s)
    (fun n s hs ↦ ?_) ht_mem ?_ ht_mem
  · exact norm_twoSidedTailDampedFourierDerivContinuousTerm_le f hs n
  · exact summable_twoSidedTailDampedFourierContinuousTerms f ht

/-- The continuous two-sided high Fourier tail at a fixed cylinder time. -/
noncomputable def twoSidedTailDampedFourierContinuous
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  ∑' n : ℤ, (twoSidedTailDampedCoeff f t n) • @fourier (2 * Real.pi) n

/-- The continuous circle section formed by the signed longitudinal-derivative Fourier terms.
At positive time its summability and its role as the derivative of the signed tail are proved
below; this definition alone carries no geometric regular-end interpretation. -/
noncomputable def twoSidedTailDampedFourierDerivContinuous
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  ∑' n : ℤ, (-((n.natAbs : ℕ) : ℂ) * twoSidedTailDampedCoeff f t n) •
    @fourier (2 * Real.pi) n

/-- The continuous signed second-longitudinal Fourier section at a fixed positive time.  Its
termwise construction is flat and retains both frequency signs; it is not yet a weak derivative
or a geometric Hessian. -/
noncomputable def twoSidedTailDampedFourierSecondDerivContinuous
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  ∑' n : ℤ, (((n.natAbs : ℕ) : ℂ) * (((n.natAbs : ℕ) : ℂ) *
    twoSidedTailDampedCoeff f t n)) • @fourier (2 * Real.pi) n

/-- The signed angular-second Fourier multiplier is the negative of the longitudinal-second
multiplier termwise because `n² = |n|²`.  This names the exact flat coordinate companion only;
no weak angular derivative or regular-end metric interpretation is asserted. -/
noncomputable def twoSidedTailDampedFourierAngularSecondContinuous
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  -twoSidedTailDampedFourierSecondDerivContinuous f t

/-- The named signed longitudinal derivative has the named second-longitudinal section at every
positive time.  This is termwise flat Fourier regularity, not a two-variable weak theorem. -/
theorem hasDerivAt_twoSidedTailDampedFourierDerivContinuous
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (𝕜 := ℝ) (fun s ↦ twoSidedTailDampedFourierDerivContinuous f s)
      (twoSidedTailDampedFourierSecondDerivContinuous f t) t := by
  simpa only [twoSidedTailDampedFourierDerivContinuous,
    twoSidedTailDampedFourierSecondDerivContinuous] using
    hasDerivAt_tsum_twoSidedTailDampedFourierDerivContinuousTerm f ht

/-- The named signed longitudinal- and angular-second multiplier sections cancel exactly on the
flat cylinder.  This is Fourier algebra, not yet a pointwise or weak angular differentiation
statement. -/
theorem twoSidedTailDampedFourier_coordinateSecond_add_eq_zero
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) (t : ℝ) :
    twoSidedTailDampedFourierSecondDerivContinuous f t +
      twoSidedTailDampedFourierAngularSecondContinuous f t = 0 := by
  simp [twoSidedTailDampedFourierAngularSecondContinuous]

/-- The named signed continuous tail has the named signed derivative section at every positive
cylinder time.  This is only a flat Fourier-series identity. -/
theorem hasDerivAt_twoSidedTailDampedFourierContinuous
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (𝕜 := ℝ) (fun s ↦ twoSidedTailDampedFourierContinuous f s)
      (twoSidedTailDampedFourierDerivContinuous f t) t := by
  simpa only [twoSidedTailDampedFourierContinuous,
    twoSidedTailDampedFourierDerivContinuous] using
    hasDerivAt_tsum_twoSidedTailDampedFourierContinuousTerm f ht

/-- The canonical pointwise representative of the two-sided damped high Fourier tail. -/
noncomputable def twoSidedTailDampedFourierPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  ∑' n : ℤ, twoSidedTailDampedCoeff f t n * fourier n θ

/-- The explicit signed high-frequency Fourier representative is jointly continuous on every
closed positive cylinder tail.  This is a concrete product representative for the flat signed
series; it does not yet furnish product integrability, a weak derivative, or a geometric end
field. -/
theorem continuousOn_uncurry_twoSidedTailDampedFourierPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    ContinuousOn (Function.uncurry (twoSidedTailDampedFourierPointwise f))
      (Set.Ici s ×ˢ Set.univ) := by
  unfold twoSidedTailDampedFourierPointwise Function.uncurry
  let u : ℤ → ℝ := fun n ↦ ‖f‖ * Real.exp (-s * (n.natAbs : ℝ))
  have hbase : Summable fun n : ℕ ↦ Real.exp (-s * (n : ℝ)) := by
    simpa using Real.summable_exp_nat_mul_of_ge (c := -s) (by linarith)
      (f := fun n : ℕ ↦ n) (fun n ↦ le_rfl)
  have hu : Summable u := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [u] using hbase.mul_left ‖f‖
  apply continuousOn_tsum (u := u)
  · intro n
    by_cases htail : 2 ≤ n.natAbs
    · have hcoeff : Continuous fun t : ℝ ↦ twoSidedTailDampedCoeff f t n := by
        simp only [twoSidedTailDampedCoeff, htail, ↓reduceIte]
        fun_prop
      exact ((hcoeff.comp continuous_fst).mul ((@fourier (2 * Real.pi) n).continuous.comp
        continuous_snd)).continuousOn
    · simp only [twoSidedTailDampedCoeff, ite_eq_right htail, zero_mul]
      exact continuous_zero.continuousOn
  · exact hu
  · intro n p hp
    rcases hp with ⟨ht, -⟩
    have hn : 0 ≤ (n.natAbs : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left ht hn
    have harg : -(n.natAbs : ℝ) * p.1 ≤ -(n.natAbs : ℝ) * s := by
      nlinarith [hmul]
    have hexp : Real.exp (-(n.natAbs : ℝ) * p.1) ≤
        Real.exp (-(n.natAbs : ℝ) * s) := Real.exp_le_exp.mpr harg
    change ‖twoSidedTailDampedCoeff f p.1 n * fourier n p.2‖ ≤ u n
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    by_cases htail : 2 ≤ n.natAbs
    · rw [twoSidedTailDampedCoeff, ite_eq_left htail, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      have hcoeff := norm_fourierCoeff_le_norm f n
      calc
        Real.exp (-(n.natAbs : ℝ) * p.1) * ‖fourierCoeff f n‖ ≤
            Real.exp (-(n.natAbs : ℝ) * p.1) * ‖f‖ := by gcongr
        _ ≤ Real.exp (-(n.natAbs : ℝ) * s) * ‖f‖ := by gcongr
        _ = u n := by dsimp [u]; ring
    · simp [twoSidedTailDampedCoeff, htail]
      positivity

/-- After every positive longitudinal shift, the explicit signed Fourier representative is
jointly almost-everywhere strongly measurable on the actual product measure.  This supplies
only the measurability prerequisite for a signed Fubini bridge; it does not establish product
integrability, weighted control, weak derivatives, or a geometric regular-end field. -/
theorem aestronglyMeasurable_uncurry_twoSidedTailDampedFourierPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        twoSidedTailDampedFourierPointwise f (p.1 + s) p.2)
      ((volume.prod (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)).restrict
        (Set.Ioi 0 ×ˢ Set.univ)) := by
  let shift : ℝ × AddCircle (2 * Real.pi) → ℝ × AddCircle (2 * Real.pi) :=
    fun p ↦ (p.1 + s, p.2)
  have hshift : Continuous shift := by
    dsimp [shift]
    fun_prop
  have hmaps : Set.MapsTo shift (Set.Ioi 0 ×ˢ Set.univ) (Set.Ici s ×ˢ Set.univ) := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    change 0 < t at ht
    exact ⟨by change s ≤ t + s; linarith, hθ⟩
  have hcont : ContinuousOn
      (Function.uncurry (twoSidedTailDampedFourierPointwise f) ∘ shift)
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuousOn_uncurry_twoSidedTailDampedFourierPointwise f hs).comp
      hshift.continuousOn hmaps
  convert hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ) using 1
  ext p
  rfl

/-- At positive time the continuous signed tail evaluates to its explicit pointwise series. -/
theorem twoSidedTailDampedFourierContinuous_apply
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    twoSidedTailDampedFourierContinuous f t θ =
      twoSidedTailDampedFourierPointwise f t θ := by
  have hsum := summable_twoSidedTailDampedFourierContinuousTerms f ht
  rw [twoSidedTailDampedFourierContinuous, ← ContinuousMap.tsum_apply hsum θ]
  rfl

/-- The continuous signed Fourier representative has exactly the canonical two-sided damped
tail as an actual Haar `L²` slice.  This is a fixed-slice Fourier identity, not a regular-end
transfer or a geometric harmonicity theorem. -/
theorem toLp_twoSidedTailDampedFourierContinuous_eq
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ
      (twoSidedTailDampedFourierContinuous f t) =
      twoSidedTailDampedSynthesize f t ht.le := by
  have hsum := summable_twoSidedTailDampedFourierContinuousTerms f ht
  rw [twoSidedTailDampedFourierContinuous]
  rw [(ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ).map_tsum hsum]
  rw [twoSidedTailDampedSynthesize]
  rw [← (hasSum_circleSynthesize_fourier_series_L2 (twoSidedTailDampedLp f t ht.le)).tsum_eq]
  apply tsum_congr
  intro n
  change ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ
      (twoSidedTailDampedCoeff f t n • @fourier (2 * Real.pi) n) =
    twoSidedTailDampedCoeff f t n • @fourierLp (2 * Real.pi) inferInstance 2 inferInstance n
  rw [map_smul]

/-- A continuous circle slice whose actual Haar `L²` class is the canonical signed damped tail
agrees at every angle with the explicit signed Fourier representative.  This removes only the
positive-time `L²`-versus-pointwise ambiguity; it does not derive the `L²` premise, construct a
regular end, or identify the paper's asymptotic data. -/
theorem eq_twoSidedTailDampedFourierPointwise_of_toLp_eq
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    (g : C(AddCircle (2 * Real.pi), ℂ))
    {t : ℝ} (ht : 0 < t)
    (h : ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ g =
      twoSidedTailDampedSynthesize f t ht.le)
    (θ : AddCircle (2 * Real.pi)) :
    g θ = twoSidedTailDampedFourierPointwise f t θ := by
  have hcg : g = twoSidedTailDampedFourierContinuous f t :=
    ContinuousMap.toLp_injective _ (h.trans (toLp_twoSidedTailDampedFourierContinuous_eq f ht).symm)
  calc
    g θ = twoSidedTailDampedFourierContinuous f t θ := DFunLike.congr_fun hcg θ
    _ = twoSidedTailDampedFourierPointwise f t θ :=
      twoSidedTailDampedFourierContinuous_apply f ht θ

/-- The circle integral of the squared norm of the explicit signed Fourier representative is
exactly the squared norm of its canonical signed `L²` slice.  This is the section-norm input for
a future signed Fubini argument, not a product integrability, weak-Sobolev, or geometric-end
theorem. -/
theorem integral_norm_sq_twoSidedTailDampedFourierPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    (∫ θ : AddCircle (2 * Real.pi), ‖twoSidedTailDampedFourierPointwise f t θ‖ ^ 2
      ∂@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) =
      ‖twoSidedTailDampedSynthesize f t ht.le‖ ^ 2 := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  let g : C(AddCircle (2 * Real.pi), ℂ) := twoSidedTailDampedFourierContinuous f t
  have hmem : MemLp (g : AddCircle (2 * Real.pi) → ℂ) 2 μ := ContinuousMap.memLp μ ℂ g
  have hnorm : ‖ContinuousMap.toLp 2 μ ℂ g‖ =
      Real.sqrt (∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ) := by
    calc
      ‖ContinuousMap.toLp 2 μ ℂ g‖ = ‖hmem.toLp g‖ := rfl
      _ = (eLpNorm (g : AddCircle (2 * Real.pi) → ℂ) 2 μ).toReal := Lp.norm_toLp g hmem
      _ = Real.sqrt (∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ) := by
        have hnonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ :=
          integral_nonneg fun _ ↦ sq_nonneg _
        rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
        norm_num
        rw [ENNReal.toReal_ofReal]
        · rw [Real.sqrt_eq_rpow]
        · exact Real.rpow_nonneg hnonneg _
  have hslice : ContinuousMap.toLp 2 μ ℂ g = twoSidedTailDampedSynthesize f t ht.le := by
    simpa only [μ, g] using toLp_twoSidedTailDampedFourierContinuous_eq f ht
  rw [hslice] at hnorm
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hnorm
  have hint_nonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hpoint : ∀ θ : AddCircle (2 * Real.pi),
      g θ = twoSidedTailDampedFourierPointwise f t θ := by
    intro θ
    simpa only [g] using twoSidedTailDampedFourierContinuous_apply f ht θ
  calc
    (∫ θ : AddCircle (2 * Real.pi), ‖twoSidedTailDampedFourierPointwise f t θ‖ ^ 2 ∂μ) =
        ∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards with θ
          rw [hpoint θ]
    _ = ‖twoSidedTailDampedSynthesize f t ht.le‖ ^ 2 := by
      nlinarith [Real.sq_sqrt hint_nonneg]

/-- The squared norm of the explicit signed Fourier representative is integrable on every
positively shifted half-cylinder.  This is an unweighted flat product `L²` fact; it does not
identify a weighted Sobolev space, establish weak derivatives, or construct a geometric end. -/
theorem integrable_norm_sq_uncurry_twoSidedTailDampedFourierPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖twoSidedTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2)
      ((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        twoSidedTailDampedFourierPointwise f (p.1 + s) p.2)
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    simpa only [Measure.restrict_prod_eq_prod_univ] using
      aestronglyMeasurable_uncurry_twoSidedTailDampedFourierPointwise_shift f hs
  have hsquare : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖twoSidedTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2)
      ((volume.restrict (Set.Ioi 0)).prod μ) :=
    (hmeas.norm).pow 2
  rw [integrable_prod_iff hsquare]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let g : C(AddCircle (2 * Real.pi), ℂ) := twoSidedTailDampedFourierContinuous f (t + s)
    have hmem : MemLp (g : AddCircle (2 * Real.pi) → ℂ) 2 μ := ContinuousMap.memLp μ ℂ g
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    have heq : (fun θ : AddCircle (2 * Real.pi) ↦
        ‖twoSidedTailDampedFourierPointwise f (t + s) θ‖ ^ 2) =
        fun θ ↦ ‖g θ‖ ^ 2 := by
      funext θ
      rw [← twoSidedTailDampedFourierContinuous_apply f hpos θ]
    rw [heq]
    exact hmem.integrable_norm_pow (by norm_num)
  · have hmajor : Integrable
        (fun t : ℝ ↦ (Real.exp (-4 * s) * ‖f‖ ^ 2) * Real.exp (-4 * t))
        (volume.restrict (Set.Ioi 0)) := by
      simpa only [smul_eq_mul, ← mul_assoc] using
        (integrableOn_exp_mul_Ioi (a := -4) (by norm_num) 0).const_mul
          (Real.exp (-4 * s) * ‖f‖ ^ 2)
    refine Integrable.mono' hmajor hsquare.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    have hinner_nonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi),
        ‖twoSidedTailDampedFourierPointwise f (t + s) θ‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_eq_abs, abs_of_nonneg hinner_nonneg]
    change (∫ θ : AddCircle (2 * Real.pi),
      ‖twoSidedTailDampedFourierPointwise f (t + s) θ‖ ^ 2
      ∂@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ≤ _
    rw [integral_norm_sq_twoSidedTailDampedFourierPointwise f hpos]
    have hbound := norm_twoSidedTailDampedSynthesize_le f hpos.le
    have hsq : ‖twoSidedTailDampedSynthesize f (t + s) hpos.le‖ ^ 2 ≤
        (Real.exp (-2 * (t + s)) * ‖f‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).2 hbound
    calc
      ‖twoSidedTailDampedSynthesize f (t + s) hpos.le‖ ^ 2 ≤
          (Real.exp (-2 * (t + s)) * ‖f‖) ^ 2 := hsq
      _ = (Real.exp (-4 * s) * ‖f‖ ^ 2) * Real.exp (-4 * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        calc
          Real.exp ((2 : ℕ) * (-2 * (t + s))) * ‖f‖ ^ 2 =
              (Real.exp (-4 * s) * Real.exp (-4 * t)) * ‖f‖ ^ 2 := by
                congr 1
                rw [← Real.exp_add]
                congr 1
                ring
          _ = (Real.exp (-4 * s) * ‖f‖ ^ 2) * Real.exp (-4 * t) := by ring

/-- On every positively shifted half-cylinder, the explicit signed Fourier representative has
finite product square norm with the displayed cylindrical exponential weight whenever `δ < 2`.
This is a flat product-measure fact only, not a weak-Sobolev or geometric-end identification. -/
theorem integrable_weighted_norm_sq_uncurry_twoSidedTailDampedFourierPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 2) :
    Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖twoSidedTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        twoSidedTailDampedFourierPointwise f (p.1 + s) p.2)
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    simpa only [Measure.restrict_prod_eq_prod_univ] using
      aestronglyMeasurable_uncurry_twoSidedTailDampedFourierPointwise_shift f hs
  have hweight : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦ Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    have hcont : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        Real.exp (2 * δ * p.1)) := by fun_prop
    exact hcont.aestronglyMeasurable
  have hweighted : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖twoSidedTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod μ) :=
    ((hmeas.norm).pow 2).mul hweight
  rw [integrable_prod_iff hweighted]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let g : C(AddCircle (2 * Real.pi), ℂ) := twoSidedTailDampedFourierContinuous f (t + s)
    have hmem : MemLp (g : AddCircle (2 * Real.pi) → ℂ) 2 μ := ContinuousMap.memLp μ ℂ g
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    have heq : (fun θ : AddCircle (2 * Real.pi) ↦
        ‖twoSidedTailDampedFourierPointwise f (t + s) θ‖ ^ 2) =
        fun θ ↦ ‖g θ‖ ^ 2 := by
      funext θ
      rw [← twoSidedTailDampedFourierContinuous_apply f hpos θ]
    convert (hmem.integrable_norm_pow (by norm_num)).const_mul
      (Real.exp (2 * δ * t)) using 1
    ext θ
    rw [← twoSidedTailDampedFourierContinuous_apply f hpos θ]
    ring
  · have hmajor : Integrable
        (fun t : ℝ ↦ (Real.exp (-4 * s) * ‖f‖ ^ 2) *
          Real.exp (2 * (δ - 2) * t))
        (volume.restrict (Set.Ioi 0)) := by
      simpa only [smul_eq_mul, ← mul_assoc] using
        (integrableOn_exp_mul_Ioi (a := 2 * (δ - 2)) (by linarith) 0).const_mul
          (Real.exp (-4 * s) * ‖f‖ ^ 2)
    refine Integrable.mono' hmajor hweighted.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    have hinner_nonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi),
        ‖twoSidedTailDampedFourierPointwise f (t + s) θ‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    simp only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    rw [integral_mul_const, integral_norm_sq_twoSidedTailDampedFourierPointwise f hpos]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have hbound := norm_twoSidedTailDampedSynthesize_le f hpos.le
    have hsq : ‖twoSidedTailDampedSynthesize f (t + s) hpos.le‖ ^ 2 ≤
        (Real.exp (-2 * (t + s)) * ‖f‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).2 hbound
    calc
      ‖twoSidedTailDampedSynthesize f (t + s) hpos.le‖ ^ 2 * Real.exp (2 * δ * t) ≤
          (Real.exp (-2 * (t + s)) * ‖f‖) ^ 2 * Real.exp (2 * δ * t) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
      _ = (Real.exp (-4 * s) * ‖f‖ ^ 2) * Real.exp (2 * (δ - 2) * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have hexp : Real.exp ((2 : ℕ) * (-2 * (t + s))) * Real.exp (2 * δ * t) =
            Real.exp (-4 * s) * Real.exp (2 * (δ - 2) * t) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc
          Real.exp ((2 : ℕ) * (-2 * (t + s))) * ‖f‖ ^ 2 * Real.exp (2 * δ * t) =
              ‖f‖ ^ 2 *
                (Real.exp ((2 : ℕ) * (-2 * (t + s))) * Real.exp (2 * δ * t)) := by ring
          _ = ‖f‖ ^ 2 * (Real.exp (-4 * s) * Real.exp (2 * (δ - 2) * t)) := by
            rw [hexp]
          _ = (Real.exp (-4 * s) * ‖f‖ ^ 2) * Real.exp (2 * (δ - 2) * t) := by ring

/-- After every positive longitudinal shift, the explicit Fourier representative is jointly
almost-everywhere strongly measurable on the actual product measure.  This supplies the
measurability part of the Fubini bridge only; product integrability and the weighted norm identity
remain separate. -/
theorem aestronglyMeasurable_uncurry_positiveTailDampedFourierPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierPointwise f (p.1 + s) p.2)
      ((volume.prod (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)).restrict
        (Set.Ioi 0 ×ˢ Set.univ)) := by
  let shift : ℝ × AddCircle (2 * Real.pi) → ℝ × AddCircle (2 * Real.pi) :=
    fun p ↦ (p.1 + s, p.2)
  have hshift : Continuous shift := by
    dsimp [shift]
    fun_prop
  have hmaps : Set.MapsTo shift (Set.Ioi 0 ×ˢ Set.univ) (Set.Ici s ×ˢ Set.univ) := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    change 0 < t at ht
    exact ⟨by change s ≤ t + s; linarith, hθ⟩
  have hcont : ContinuousOn
      (Function.uncurry (positiveTailDampedFourierPointwise f) ∘ shift)
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuousOn_uncurry_positiveTailDampedFourierPointwise f hs).comp hshift.continuousOn hmaps
  convert hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ) using 1
  ext p
  rfl

/-- The circle integral of the squared norm of the explicit positive Fourier representative is
exactly the squared norm of its canonical `L²` slice. This is the section-norm ingredient for a
future Fubini argument; it does not itself establish product integrability. -/
theorem integral_norm_sq_positiveTailDampedFourierPointwise
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {t : ℝ} (ht : 0 < t) :
    (∫ θ : AddCircle (2 * Real.pi), ‖positiveTailDampedFourierPointwise f t θ‖ ^ 2
      ∂@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) =
      ‖positiveTailDampedSynthesize f t ht.le‖ ^ 2 := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  let g : C(AddCircle (2 * Real.pi), ℂ) := positiveTailDampedFourierContinuous f t
  have hmem : MemLp (g : AddCircle (2 * Real.pi) → ℂ) 2 μ := ContinuousMap.memLp μ ℂ g
  have hnorm : ‖ContinuousMap.toLp 2 μ ℂ g‖ =
      Real.sqrt (∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ) := by
    calc
      ‖ContinuousMap.toLp 2 μ ℂ g‖ = ‖hmem.toLp g‖ := rfl
      _ = (eLpNorm (g : AddCircle (2 * Real.pi) → ℂ) 2 μ).toReal := Lp.norm_toLp g hmem
      _ = Real.sqrt (∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ) := by
        have hnonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ :=
          integral_nonneg fun _ ↦ sq_nonneg _
        rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
        norm_num
        rw [ENNReal.toReal_ofReal]
        · rw [Real.sqrt_eq_rpow]
        · exact Real.rpow_nonneg hnonneg _
  have hslice : ContinuousMap.toLp 2 μ ℂ g = positiveTailDampedSynthesize f t ht.le := by
    simpa only [μ, g] using toLp_positiveTailDampedFourierContinuous_eq f ht
  rw [hslice] at hnorm
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hnorm
  have hint_nonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hpoint : ∀ θ : AddCircle (2 * Real.pi),
      g θ = positiveTailDampedFourierPointwise f t θ := by
    intro θ
    simpa only [g] using positiveTailDampedFourierContinuous_apply f ht θ
  calc
    (∫ θ : AddCircle (2 * Real.pi), ‖positiveTailDampedFourierPointwise f t θ‖ ^ 2 ∂μ) =
        ∫ θ : AddCircle (2 * Real.pi), ‖g θ‖ ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards with θ
          rw [hpoint θ]
    _ = ‖positiveTailDampedSynthesize f t ht.le‖ ^ 2 := by
      nlinarith [Real.sq_sqrt hint_nonneg]

/-- The squared norm of the explicit jointly measurable Fourier representative is integrable on
every positively shifted half-cylinder. This is an unweighted product `L²` fact only: it does not
identify a weighted product space, prove weak derivatives, or construct a geometric end. -/
theorem integrable_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s : ℝ} (hs : 0 < s) :
    Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2)
      ((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierPointwise f (p.1 + s) p.2)
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    simpa only [Measure.restrict_prod_eq_prod_univ] using
      aestronglyMeasurable_uncurry_positiveTailDampedFourierPointwise_shift f hs
  have hsquare : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2)
      ((volume.restrict (Set.Ioi 0)).prod μ) :=
    (hmeas.norm).pow 2
  rw [integrable_prod_iff hsquare]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let g : C(AddCircle (2 * Real.pi), ℂ) := positiveTailDampedFourierContinuous f (t + s)
    have hmem : MemLp (g : AddCircle (2 * Real.pi) → ℂ) 2 μ := ContinuousMap.memLp μ ℂ g
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    have heq : (fun θ : AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierPointwise f (t + s) θ‖ ^ 2) =
        fun θ ↦ ‖g θ‖ ^ 2 := by
      funext θ
      rw [← positiveTailDampedFourierContinuous_apply f hpos θ]
    rw [heq]
    exact hmem.integrable_norm_pow (by norm_num)
  · have hmajor : Integrable
        (fun t : ℝ ↦ (Real.exp (-4 * s) * ‖f‖ ^ 2) * Real.exp (-4 * t))
        (volume.restrict (Set.Ioi 0)) := by
      simpa only [smul_eq_mul, ← mul_assoc] using
        (integrableOn_exp_mul_Ioi (a := -4) (by norm_num) 0).const_mul
          (Real.exp (-4 * s) * ‖f‖ ^ 2)
    refine Integrable.mono' hmajor hsquare.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    have hinner_nonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi),
        ‖positiveTailDampedFourierPointwise f (t + s) θ‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_eq_abs, abs_of_nonneg hinner_nonneg]
    change (∫ θ : AddCircle (2 * Real.pi),
      ‖positiveTailDampedFourierPointwise f (t + s) θ‖ ^ 2
      ∂@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ≤ _
    rw [integral_norm_sq_positiveTailDampedFourierPointwise f hpos]
    have hbound := norm_positiveTailDampedSynthesize_le f hpos.le
    have hsq : ‖positiveTailDampedSynthesize f (t + s) hpos.le‖ ^ 2 ≤
        (Real.exp (-2 * (t + s)) * ‖f‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).2 hbound
    calc
      ‖positiveTailDampedSynthesize f (t + s) hpos.le‖ ^ 2 ≤
          (Real.exp (-2 * (t + s)) * ‖f‖) ^ 2 := hsq
      _ = (Real.exp (-4 * s) * ‖f‖ ^ 2) * Real.exp (-4 * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        calc
          Real.exp ((2 : ℕ) * (-2 * (t + s))) * ‖f‖ ^ 2 =
              (Real.exp (-4 * s) * Real.exp (-4 * t)) * ‖f‖ ^ 2 := by
                congr 1
                rw [← Real.exp_add]
                congr 1
                ring
          _ = (Real.exp (-4 * s) * ‖f‖ ^ 2) * Real.exp (-4 * t) := by ring

/-- On every positively shifted half-cylinder, the explicit Fourier representative has finite
product square norm with the exact cylindrical exponential weight whenever `δ < 2`. This is a
flat product-measure fact; it is not a weak-Sobolev or geometric-end identification. -/
theorem integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 2) :
    Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        positiveTailDampedFourierPointwise f (p.1 + s) p.2)
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    simpa only [Measure.restrict_prod_eq_prod_univ] using
      aestronglyMeasurable_uncurry_positiveTailDampedFourierPointwise_shift f hs
  have hweight : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦ Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    have hcont : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        Real.exp (2 * δ * p.1)) := by fun_prop
    exact hcont.aestronglyMeasurable
  have hweighted : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod μ) :=
    ((hmeas.norm).pow 2).mul hweight
  rw [integrable_prod_iff hweighted]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let g : C(AddCircle (2 * Real.pi), ℂ) := positiveTailDampedFourierContinuous f (t + s)
    have hmem : MemLp (g : AddCircle (2 * Real.pi) → ℂ) 2 μ := ContinuousMap.memLp μ ℂ g
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    have heq : (fun θ : AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierPointwise f (t + s) θ‖ ^ 2) =
        fun θ ↦ ‖g θ‖ ^ 2 := by
      funext θ
      rw [← positiveTailDampedFourierContinuous_apply f hpos θ]
    convert (hmem.integrable_norm_pow (by norm_num)).const_mul
      (Real.exp (2 * δ * t)) using 1
    ext θ
    rw [← positiveTailDampedFourierContinuous_apply f hpos θ]
    ring
  · have hmajor : Integrable
        (fun t : ℝ ↦ (Real.exp (-4 * s) * ‖f‖ ^ 2) *
          Real.exp (2 * (δ - 2) * t))
        (volume.restrict (Set.Ioi 0)) := by
      simpa only [smul_eq_mul, ← mul_assoc] using
        (integrableOn_exp_mul_Ioi (a := 2 * (δ - 2)) (by linarith) 0).const_mul
          (Real.exp (-4 * s) * ‖f‖ ^ 2)
    refine Integrable.mono' hmajor hweighted.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    have hinner_nonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi),
        ‖positiveTailDampedFourierPointwise f (t + s) θ‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    simp only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    rw [integral_mul_const, integral_norm_sq_positiveTailDampedFourierPointwise f hpos]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have hbound := norm_positiveTailDampedSynthesize_le f hpos.le
    have hsq : ‖positiveTailDampedSynthesize f (t + s) hpos.le‖ ^ 2 ≤
        (Real.exp (-2 * (t + s)) * ‖f‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).2 hbound
    calc
      ‖positiveTailDampedSynthesize f (t + s) hpos.le‖ ^ 2 * Real.exp (2 * δ * t) ≤
          (Real.exp (-2 * (t + s)) * ‖f‖) ^ 2 * Real.exp (2 * δ * t) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
      _ = (Real.exp (-4 * s) * ‖f‖ ^ 2) * Real.exp (2 * (δ - 2) * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have hexp : Real.exp ((2 : ℕ) * (-2 * (t + s))) * Real.exp (2 * δ * t) =
            Real.exp (-4 * s) * Real.exp (2 * (δ - 2) * t) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc
          Real.exp ((2 : ℕ) * (-2 * (t + s))) * ‖f‖ ^ 2 * Real.exp (2 * δ * t) =
              ‖f‖ ^ 2 *
                (Real.exp ((2 : ℕ) * (-2 * (t + s))) * Real.exp (2 * δ * t)) := by ring
          _ = ‖f‖ ^ 2 * (Real.exp (-4 * s) * Real.exp (2 * (δ - 2) * t)) := by
            rw [hexp]
          _ = (Real.exp (-4 * s) * ‖f‖ ^ 2) * Real.exp (2 * (δ - 2) * t) := by ring

/-- Fubini identifies the exact weighted product square norm of the explicit Fourier
representative with the weighted norm of its canonical `L²` slices. This remains a flat
product-measure identity and does not provide weak derivatives or a geometric-cylinder transfer. -/
theorem integral_weighted_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 2) :
    (∫ p : ℝ × AddCircle (2 * Real.pi),
      ‖positiveTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2 *
        Real.exp (2 * δ * p.1)
      ∂((volume.restrict (Set.Ioi 0)).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))) =
      ∫ t : ℝ, ‖if h : 0 ≤ t + s then positiveTailDampedSynthesize f (t + s) h else 0‖ ^ 2 *
        Real.exp (2 * δ * t) ∂(volume.restrict (Set.Ioi 0)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hint : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖positiveTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2 *
          Real.exp (2 * δ * p.1))
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
    simpa only [μ] using
      integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift f hs hδ
  calc
    (∫ p : ℝ × AddCircle (2 * Real.pi),
      ‖positiveTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2 *
        Real.exp (2 * δ * p.1) ∂((volume.restrict (Set.Ioi 0)).prod μ)) =
        ∫ t : ℝ, ∫ θ : AddCircle (2 * Real.pi),
          ‖positiveTailDampedFourierPointwise f (t + s) θ‖ ^ 2 *
            Real.exp (2 * δ * t) ∂μ ∂(volume.restrict (Set.Ioi 0)) :=
      integral_prod _ hint
    _ = ∫ t : ℝ, ‖if h : 0 ≤ t + s then positiveTailDampedSynthesize f (t + s) h else 0‖ ^ 2 *
          Real.exp (2 * δ * t) ∂(volume.restrict (Set.Ioi 0)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
      rw [integral_mul_const, integral_norm_sq_positiveTailDampedFourierPointwise f hpos]
      rw [dite_eq_left hpos.le]

end SteklovLean.CircleFourierL2


section AxiomCheck

/-- info: 'SteklovLean.CircleFourierL2.circleFourierEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.circleFourierEquiv

/-- info: 'SteklovLean.CircleFourierL2.circleFourierEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.circleFourierEquiv_apply

/-- info: 'SteklovLean.CircleFourierL2.fourierCoeff_neg_eq_conj_of_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.fourierCoeff_neg_eq_conj_of_real

/-- info: 'SteklovLean.CircleFourierL2.fourierCoeff_eq_zero_of_real_of_neg_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.fourierCoeff_eq_zero_of_real_of_neg_eq_zero

/-- info: 'SteklovLean.CircleFourierL2.norm_fourierCoeff_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_fourierCoeff_le_norm

/-- info: 'SteklovLean.CircleFourierL2.summable_damped_positiveTail_fourierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_damped_positiveTail_fourierCoeff

/-- info: 'SteklovLean.CircleFourierL2.summable_damped_positiveTail_fourierSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_damped_positiveTail_fourierSeries

/-- info: 'SteklovLean.CircleFourierL2.circleSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.circleSynthesize

/-- info: 'SteklovLean.CircleFourierL2.circleSynthesize_circleFourierEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.circleSynthesize_circleFourierEquiv

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_circleSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_circleSynthesize
/-- info: 'SteklovLean.CircleFourierL2.circleFourierEquiv_circleSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.circleFourierEquiv_circleSynthesize
/-- info: 'SteklovLean.CircleFourierL2.fourierCoeff_circleSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.fourierCoeff_circleSynthesize
/-- info: 'SteklovLean.CircleFourierL2.hasSum_circleSynthesize_fourier_series_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasSum_circleSynthesize_fourier_series_L2
/-- info: 'SteklovLean.CircleFourierL2.positiveTailCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailCoeff
/-- info: 'SteklovLean.CircleFourierL2.positiveTailLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailLp
/-- info: 'SteklovLean.CircleFourierL2.positiveTailSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailSynthesize
/-- info: 'SteklovLean.CircleFourierL2.fourierCoeff_positiveTailSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.fourierCoeff_positiveTailSynthesize
/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedCoeff
/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierTerm
/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierSecondDerivTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierSecondDerivTerm
/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierDerivTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedFourierDerivTerm
/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierDerivTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierDerivTerm_le
/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierSecondDerivTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierSecondDerivTerm_le
/-- info: 'SteklovLean.CircleFourierL2.summable_positiveTailDampedFourierDerivTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_positiveTailDampedFourierDerivTerms
/-- info: 'SteklovLean.CircleFourierL2.summable_positiveTailDampedFourierSecondDerivTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_positiveTailDampedFourierSecondDerivTerms
/-- info: 'SteklovLean.CircleFourierL2.circleFourierEquiv_positiveTailDampedFourierSecondDerivTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.circleFourierEquiv_positiveTailDampedFourierSecondDerivTerm
/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_tsum_positiveTailDampedFourierTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_tsum_positiveTailDampedFourierTerm
/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_tsum_positiveTailDampedFourierDerivTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_tsum_positiveTailDampedFourierDerivTerm
/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedLp
/-- info: 'SteklovLean.CircleFourierL2.twoSidedTailDampedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.twoSidedTailDampedCoeff

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_twoSidedTailDampedFourierContinuousTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_twoSidedTailDampedFourierContinuousTerm
/-- info: 'SteklovLean.CircleFourierL2.norm_twoSidedTailDampedFourierDerivContinuousTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_twoSidedTailDampedFourierDerivContinuousTerm_le
/-- info: 'SteklovLean.CircleFourierL2.summable_twoSidedTailDampedFourierDerivContinuousTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_twoSidedTailDampedFourierDerivContinuousTerms
/-- info: 'SteklovLean.CircleFourierL2.twoSidedTailDampedLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.twoSidedTailDampedLp
/-- info: 'SteklovLean.CircleFourierL2.twoSidedTailDampedSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.twoSidedTailDampedSynthesize
/-- info: 'SteklovLean.CircleFourierL2.norm_twoSidedTailDampedSynthesize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_twoSidedTailDampedSynthesize_le
/-- info: 'SteklovLean.CircleFourierL2.fourierCoeff_twoSidedTailDampedSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.fourierCoeff_twoSidedTailDampedSynthesize
/-- info: 'SteklovLean.CircleFourierL2.eq_twoSidedTailDampedSynthesize_of_fourierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.eq_twoSidedTailDampedSynthesize_of_fourierCoeff
/-- info: 'SteklovLean.CircleFourierL2.twoSidedTailDampedSynthesize_zero_eq_of_lowCoeffs_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.twoSidedTailDampedSynthesize_zero_eq_of_lowCoeffs_zero
/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedSynthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedSynthesize
/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedSynthesize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedSynthesize_le
/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedIntFourierTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedIntFourierTerm
/-- info: 'SteklovLean.CircleFourierL2.hasSum_positiveTailDampedIntFourierSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasSum_positiveTailDampedIntFourierSeries
/-- info: 'SteklovLean.CircleFourierL2.hasSum_nat_of_int_eq_zero_of_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasSum_nat_of_int_eq_zero_of_lt_two
/-- info: 'SteklovLean.CircleFourierL2.hasSum_positiveTailDampedFourierSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasSum_positiveTailDampedFourierSeries
/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedSynthesize_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedSynthesize_zero
/-- info: 'SteklovLean.CircleFourierL2.eq_positiveTailDampedSynthesize_of_fourierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.eq_positiveTailDampedSynthesize_of_fourierCoeff
/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedCoeff

/-- info: 'SteklovLean.CircleFourierL2.contDiff_positiveTailDampedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.contDiff_positiveTailDampedCoeff
/-- info: 'SteklovLean.CircleFourierL2.contDiff_positiveTailDampedCoeff_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.contDiff_positiveTailDampedCoeff_shift

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedCoeff_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_positiveTailDampedCoeff_deriv

/-- info: 'SteklovLean.CircleFourierL2.deriv_positiveTailDampedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.deriv_positiveTailDampedCoeff

/-- info: 'SteklovLean.CircleFourierL2.deriv_deriv_positiveTailDampedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.deriv_deriv_positiveTailDampedCoeff
/-- info: 'SteklovLean.CircleFourierL2.deriv_positiveTailDampedCoeff_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.deriv_positiveTailDampedCoeff_shift
/-- info: 'SteklovLean.CircleFourierL2.deriv_deriv_positiveTailDampedCoeff_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.deriv_deriv_positiveTailDampedCoeff_shift
/-- info: 'SteklovLean.CircleFourierL2.intervalIntegral_norm_sq_deriv_positiveTailDampedCoeff_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.intervalIntegral_norm_sq_deriv_positiveTailDampedCoeff_shift_le
/-- info: 'SteklovLean.CircleFourierL2.intervalIntegral_norm_sq_deriv_deriv_positiveTailDampedCoeff_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.intervalIntegral_norm_sq_deriv_deriv_positiveTailDampedCoeff_shift_le
/-- info: 'SteklovLean.CircleFourierL2.summable_firstDerivativeCollarMajorant_positiveTailDampedCoeff_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_firstDerivativeCollarMajorant_positiveTailDampedCoeff_shift
/-- info: 'SteklovLean.CircleFourierL2.summable_secondDerivativeCollarMajorant_positiveTailDampedCoeff_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_secondDerivativeCollarMajorant_positiveTailDampedCoeff_shift
/-- info: 'SteklovLean.CircleFourierL2.summable_natural_conormalCollarEnergy_positiveTailDampedCoeff_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_natural_conormalCollarEnergy_positiveTailDampedCoeff_shift
/-- info: 'SteklovLean.CircleFourierL2.summable_conormalCollarEnergy_positiveTailDampedCoeff_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_conormalCollarEnergy_positiveTailDampedCoeff_shift

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedCoeff_modeEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedCoeff_modeEquation
/-- info: 'SteklovLean.CircleFourierL2.hasSum_circle_fourier_series_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasSum_circle_fourier_series_L2

/-- info: 'SteklovLean.CircleFourierL2.tsum_sq_circle_fourierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.tsum_sq_circle_fourierCoeff

/-- info: 'SteklovLean.CircleFourierL2.summable_sq_circle_fourierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_sq_circle_fourierCoeff

/-- info: 'SteklovLean.CircleFourierL2.summable_sq_circle_fourierCoeff_positiveTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_sq_circle_fourierCoeff_positiveTail

/-- info: 'SteklovLean.CircleFourierL2.circleFourierEquiv_fourierLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.circleFourierEquiv_fourierLp

/-- info: 'SteklovLean.CircleFourierL2.ae_eq_tsum_positiveTailDampedFourierTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.ae_eq_tsum_positiveTailDampedFourierTerms

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierPointwise

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierPointwise_le_tsum_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierPointwise_le_tsum_norm

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierPointwise_le_norm_mul_tsum_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierPointwise_le_norm_mul_tsum_exp

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierPointwise_le_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierPointwise_le_geometric

/-- info: 'SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierPointwise_le_two_mul_norm_mul_exp_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_positiveTailDampedFourierPointwise_le_two_mul_norm_mul_exp_neg_two

/-- info: 'SteklovLean.CircleFourierL2.continuousOn_uncurry_positiveTailDampedFourierPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.continuousOn_uncurry_positiveTailDampedFourierPointwise

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierContinuousTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierContinuousTerm

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierContinuous

/-- info: 'SteklovLean.CircleFourierL2.positiveTailDampedFourierContinuous_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.positiveTailDampedFourierContinuous_apply

/-- info: 'SteklovLean.CircleFourierL2.toLp_positiveTailDampedFourierContinuous_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.toLp_positiveTailDampedFourierContinuous_eq

/-- info: 'SteklovLean.CircleFourierL2.eq_positiveTailDampedFourierPointwise_of_toLp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.eq_positiveTailDampedFourierPointwise_of_toLp_eq

/-- info: 'SteklovLean.CircleFourierL2.summable_twoSidedTailDampedFourierContinuousTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_twoSidedTailDampedFourierContinuousTerms

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_tsum_twoSidedTailDampedFourierContinuousTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_tsum_twoSidedTailDampedFourierContinuousTerm

/-- info: 'SteklovLean.CircleFourierL2.twoSidedTailDampedFourierContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.twoSidedTailDampedFourierContinuous
/-- info: 'SteklovLean.CircleFourierL2.twoSidedTailDampedFourierDerivContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.twoSidedTailDampedFourierDerivContinuous
/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_twoSidedTailDampedFourierContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_twoSidedTailDampedFourierContinuous

/-- info: 'SteklovLean.CircleFourierL2.twoSidedTailDampedFourierPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.twoSidedTailDampedFourierPointwise

/-- info: 'SteklovLean.CircleFourierL2.twoSidedTailDampedFourierContinuous_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.twoSidedTailDampedFourierContinuous_apply

/-- info: 'SteklovLean.CircleFourierL2.toLp_twoSidedTailDampedFourierContinuous_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.toLp_twoSidedTailDampedFourierContinuous_eq

/-- info: 'SteklovLean.CircleFourierL2.eq_twoSidedTailDampedFourierPointwise_of_toLp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.eq_twoSidedTailDampedFourierPointwise_of_toLp_eq

/-- info: 'SteklovLean.CircleFourierL2.continuousOn_uncurry_twoSidedTailDampedFourierPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.continuousOn_uncurry_twoSidedTailDampedFourierPointwise

/-- info: 'SteklovLean.CircleFourierL2.aestronglyMeasurable_uncurry_twoSidedTailDampedFourierPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.aestronglyMeasurable_uncurry_twoSidedTailDampedFourierPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.integral_norm_sq_twoSidedTailDampedFourierPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_norm_sq_twoSidedTailDampedFourierPointwise

/-- info: 'SteklovLean.CircleFourierL2.integrable_norm_sq_uncurry_twoSidedTailDampedFourierPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integrable_norm_sq_uncurry_twoSidedTailDampedFourierPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_twoSidedTailDampedFourierPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_twoSidedTailDampedFourierPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.aestronglyMeasurable_uncurry_positiveTailDampedFourierPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.aestronglyMeasurable_uncurry_positiveTailDampedFourierPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.integral_norm_sq_positiveTailDampedFourierPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_norm_sq_positiveTailDampedFourierPointwise

/-- info: 'SteklovLean.CircleFourierL2.integrable_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integrable_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.integral_weighted_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.integral_weighted_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_twoSidedTailDampedFourierDerivContinuousTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_twoSidedTailDampedFourierDerivContinuousTerm

/-- info: 'SteklovLean.CircleFourierL2.norm_twoSidedTailDampedFourierSecondDerivContinuousTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.norm_twoSidedTailDampedFourierSecondDerivContinuousTerm_le

/-- info: 'SteklovLean.CircleFourierL2.summable_twoSidedTailDampedFourierSecondDerivContinuousTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.summable_twoSidedTailDampedFourierSecondDerivContinuousTerms

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_tsum_twoSidedTailDampedFourierDerivContinuousTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_tsum_twoSidedTailDampedFourierDerivContinuousTerm

/-- info: 'SteklovLean.CircleFourierL2.twoSidedTailDampedFourierSecondDerivContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.twoSidedTailDampedFourierSecondDerivContinuous

/-- info: 'SteklovLean.CircleFourierL2.twoSidedTailDampedFourierAngularSecondContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.twoSidedTailDampedFourierAngularSecondContinuous

/-- info: 'SteklovLean.CircleFourierL2.hasDerivAt_twoSidedTailDampedFourierDerivContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.hasDerivAt_twoSidedTailDampedFourierDerivContinuous

/-- info: 'SteklovLean.CircleFourierL2.twoSidedTailDampedFourier_coordinateSecond_add_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CircleFourierL2.twoSidedTailDampedFourier_coordinateSecond_add_eq_zero

end AxiomCheck
