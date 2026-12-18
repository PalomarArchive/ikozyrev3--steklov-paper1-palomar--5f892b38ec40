module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CylinderFourierDifferentiation

@[expose] public section

/-!
# Angular Fourier derivatives on the period-2*pi circle

Mathlib's periodic integration-by-parts theorem turns angular derivatives of an actual periodic
circle function into multiplication of its Fourier coefficients. These are the angular half of
the cylinder mode equation; the longitudinal half is in CylinderFourierDifferentiation.
-/

open Complex MeasureTheory
open scoped Interval

noncomputable section

namespace SteklovLean.CylinderFourierODE

theorem two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

/-- On the period-2*pi circle, the nth coefficient of the angular derivative is i*n times the
nth coefficient. -/
theorem fourierCoeffOn_deriv_eq
    {f f' : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume 0 (2 * Real.pi))
    (hper : f (2 * Real.pi) = f 0) :
    fourierCoeffOn two_pi_pos f' n =
      Complex.I * (n : ℂ) * fourierCoeffOn two_pi_pos f n := by
  have h := fourierCoeffOn_of_hasDerivAt two_pi_pos hn hf hf'
  rw [hper] at h
  simp only [sub_self, mul_zero, zero_sub] at h
  field_simp at h
  have htwo : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt two_pi_pos
  apply (mul_left_cancel₀ htwo)
  calc
    ((2 * Real.pi : ℝ) : ℂ) * fourierCoeffOn two_pi_pos f' n =
        ((↑(2 * Real.pi) : ℂ) - ↑(0 : ℝ)) * fourierCoeffOn two_pi_pos f' n := by norm_num
    _ = fourierCoeffOn two_pi_pos f n * 2 * ↑Real.pi * Complex.I * ↑n := h.symm
    _ = ((2 * Real.pi : ℝ) : ℂ) *
        (Complex.I * (n : ℂ) * fourierCoeffOn two_pi_pos f n) := by
      push_cast
      ring

/-- Applying the periodic derivative identity twice gives the angular Laplacian symbol. -/
theorem fourierCoeffOn_secondDeriv_eq
    {f f1 f2 : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f (f1 x) x)
    (hf1 : IntervalIntegrable f1 volume 0 (2 * Real.pi))
    (hper : f (2 * Real.pi) = f 0)
    (hdf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f1 (f2 x) x)
    (hdf2 : IntervalIntegrable f2 volume 0 (2 * Real.pi))
    (hdper : f1 (2 * Real.pi) = f1 0) :
    fourierCoeffOn two_pi_pos f2 n =
      -((n : ℂ) ^ 2) * fourierCoeffOn two_pi_pos f n := by
  rw [fourierCoeffOn_deriv_eq hn hdf hdf2 hdper,
    fourierCoeffOn_deriv_eq hn hf hf1 hper]
  calc
    Complex.I * (n : ℂ) * (Complex.I * (n : ℂ) * fourierCoeffOn two_pi_pos f n) =
        Complex.I ^ 2 * (n : ℂ) ^ 2 * fourierCoeffOn two_pi_pos f n := by ring
    _ = -((n : ℂ) ^ 2) * fourierCoeffOn two_pi_pos f n := by
      rw [Complex.I_sq]
      ring

/-- The zeroth Fourier coefficient of a periodic angular second derivative vanishes.  Unlike the
nonzero-mode integration-by-parts formula, this is exactly the fundamental theorem of calculus:
the coefficient is the interval average of `f₂`, hence the endpoint difference of `f₁`. -/
theorem fourierCoeffOn_secondDeriv_zero
    {f1 f2 : ℝ → ℂ}
    (hdf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f1 (f2 x) x)
    (hdf2 : IntervalIntegrable f2 volume 0 (2 * Real.pi))
    (hdper : f1 (2 * Real.pi) = f1 0) :
    fourierCoeffOn two_pi_pos f2 0 = 0 := by
  rw [fourierCoeffOn_eq_integral]
  have hint : ∫ x in (0 : ℝ)..2 * Real.pi, f2 x = f1 (2 * Real.pi) - f1 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdf hdf2
  simp only [neg_zero, fourier_zero, one_smul, hint, hdper, sub_self, smul_zero]

/-- The angular Laplacian symbol holds for the genuine `AddCircle` function obtained from a
periodic coordinate representative. This connects the interval integration-by-parts argument
to the Haar-measure Fourier coefficients used on the cylinder. -/
theorem fourierCoeff_liftIoc_secondDeriv_eq
    {f f1 f2 : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f (f1 x) x)
    (hf1 : IntervalIntegrable f1 volume 0 (2 * Real.pi))
    (hper : f (2 * Real.pi) = f 0)
    (hdf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f1 (f2 x) x)
    (hdf2 : IntervalIntegrable f2 volume 0 (2 * Real.pi))
    (hdper : f1 (2 * Real.pi) = f1 0) :
    fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 f2) n =
      -((n : ℂ) ^ 2) * fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 f) n := by
  rw [@fourierCoeff_liftIoc_eq (2 * Real.pi) CircleFourierL2.circleFact 0 f2 n,
    @fourierCoeff_liftIoc_eq (2 * Real.pi) CircleFourierL2.circleFact 0 f n]
  convert fourierCoeffOn_secondDeriv_eq hn hf hf1 hper hdf hdf2 hdper using 1 <;> simp

/-- The actual circle function from a periodic coordinate representative has zero zeroth
coefficient after two angular derivatives. This is the double-root angular symbol and does not
invoke a nonzero-frequency division. -/
theorem fourierCoeff_liftIoc_secondDeriv_zero
    {f1 f2 : ℝ → ℂ}
    (hdf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f1 (f2 x) x)
    (hdf2 : IntervalIntegrable f2 volume 0 (2 * Real.pi))
  (hdper : f1 (2 * Real.pi) = f1 0) :
    fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 f2) 0 = 0 := by
  rw [@fourierCoeff_liftIoc_eq (2 * Real.pi) CircleFourierL2.circleFact 0 f2 0]
  (convert fourierCoeffOn_secondDeriv_zero hdf hdf2 hdper using 1; simp)

/-- At a fixed cylinder coordinate, the flat equation `u_tt + u_θθ = 0` yields the
Fourier-mode equation `a_n'' = n² a_n`. The hypotheses record an actual periodic coordinate
representative for the angular second derivative; they are not inferred from a Sobolev space. -/
theorem fourierCoeff_flatLaplace_eq
    {u utt : ℝ → AddCircle (2 * Real.pi) → ℂ}
    {theta2 : AddCircle (2 * Real.pi) → ℂ} {t : ℝ}
    {f f1 f2 : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hu : u t = AddCircle.liftIoc (2 * Real.pi) 0 f)
    (htheta : theta2 = AddCircle.liftIoc (2 * Real.pi) 0 f2)
    (hf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f (f1 x) x)
    (hf1 : IntervalIntegrable f1 volume 0 (2 * Real.pi))
    (hper : f (2 * Real.pi) = f 0)
    (hdf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f1 (f2 x) x)
    (hdf2 : IntervalIntegrable f2 volume 0 (2 * Real.pi))
    (hdper : f1 (2 * Real.pi) = f1 0)
    (hlaplace : ∀ theta, utt t theta + theta2 theta = 0) :
    fourierCoeff (utt t) n = (n : ℂ) ^ 2 * fourierCoeff (u t) n := by
  have hang : fourierCoeff theta2 n =
      -((n : ℂ) ^ 2) * fourierCoeff (u t) n := by
    rw [htheta, hu]
    exact fourierCoeff_liftIoc_secondDeriv_eq hn hf hf1 hper hdf hdf2 hdper
  have hutt : utt t = -theta2 := by
    ext theta
    exact eq_neg_of_add_eq_zero_left (hlaplace theta)
  rw [hutt]
  unfold fourierCoeff
  simp only [Pi.neg_apply, smul_eq_mul, mul_neg]
  rw [integral_neg]
  change -fourierCoeff theta2 n = (n : ℂ) ^ 2 * fourierCoeff (u t) n
  rw [hang]
  ring

/-- At the double angular root, the flat equation makes the actual zeroth Fourier coefficient
of the longitudinal second derivative vanish. The angular input is a genuine periodic `C²`
coordinate representative; this remains a local flat-cylinder statement, not an end expansion. -/
theorem fourierCoeff_flatLaplace_zero_eq
    {utt : ℝ → AddCircle (2 * Real.pi) → ℂ}
    {theta2 : AddCircle (2 * Real.pi) → ℂ} {t : ℝ}
    {f1 f2 : ℝ → ℂ}
    (htheta : theta2 = AddCircle.liftIoc (2 * Real.pi) 0 f2)
    (hdf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f1 (f2 x) x)
    (hdf2 : IntervalIntegrable f2 volume 0 (2 * Real.pi))
    (hdper : f1 (2 * Real.pi) = f1 0)
    (hlaplace : ∀ theta, utt t theta + theta2 theta = 0) :
    fourierCoeff (utt t) 0 = 0 := by
  have hang : fourierCoeff theta2 0 = 0 := by
    rw [htheta]
    exact fourierCoeff_liftIoc_secondDeriv_zero hdf hdf2 hdper
  have hutt : utt t = -theta2 := by
    ext theta
    exact eq_neg_of_add_eq_zero_left (hlaplace theta)
  calc
    fourierCoeff (utt t) 0 = -fourierCoeff theta2 0 := by
      rw [hutt]
      unfold fourierCoeff
      simp only [Pi.neg_apply, smul_eq_mul, mul_neg]
      rw [integral_neg]
    _ = 0 := by simp [hang]

/-- The two longitudinal differentiation steps and the flat coefficient identity form the
local Fourier-mode ODE. The two derivative hypotheses are supplied by
`CylinderFourierDifferentiation.hasDerivAt_fourierCoeff` after its domination conditions have
been proved. -/
theorem flatLaplace_modeEquation_at
    {u ut utt : ℝ → AddCircle (2 * Real.pi) → ℂ} {t : ℝ} {n : ℤ}
    (hfirst : HasDerivAt (fun s ↦ fourierCoeff (u s) n)
      (fourierCoeff (ut t) n) t)
    (hsecond : HasDerivAt (fun s ↦ fourierCoeff (ut s) n)
      (fourierCoeff (utt t) n) t)
    (hmode : fourierCoeff (utt t) n = (n : ℂ) ^ 2 * fourierCoeff (u t) n) :
    HasDerivAt (fun s ↦ fourierCoeff (u s) n) (fourierCoeff (ut t) n) t ∧
      HasDerivAt (fun s ↦ fourierCoeff (ut s) n)
        ((n : ℂ) ^ 2 * fourierCoeff (u t) n) t := by
  refine ⟨hfirst, ?_⟩
  rw [← hmode]
  exact hsecond

/-- A genuinely smooth harmonic field on the flat periodic cylinder supplies the complete
Fourier-mode ODE package used by the positive-tail synthesis: the two longitudinal coefficient
derivatives are obtained by dominated differentiation on the actual Haar circle, and the angular
periodic representatives turn `u_tt + u_θθ = 0` into `a_n'' = n² a_n`, including the zero mode.

The assumptions are deliberately about one displayed flat-cylinder field and its actual
derivatives, not an abstract family of mode ODEs.  This is still only the analytic conclusion in
a supplied conformal chart: it neither constructs a regular end chart nor derives smoothness,
periodicity, or weighted membership from Paper 1's geometric surface. -/
theorem flatLaplace_modeData_of_joint_continuous
    {u ut utt theta2 : ℝ → AddCircle (2 * Real.pi) → ℂ}
    (hu : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ u p.1 p.2))
    (hut : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ut p.1 p.2))
    (hutt : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ utt p.1 p.2))
    (hlong : ∀ θ t, HasDerivAt (fun s ↦ u s θ) (ut t θ) t)
    (hlong2 : ∀ θ t, HasDerivAt (fun s ↦ ut s θ) (utt t θ) t)
    (hang : ∀ t, ∃ f f1 f2 : ℝ → ℂ,
      u t = AddCircle.liftIoc (2 * Real.pi) 0 f ∧
        theta2 t = AddCircle.liftIoc (2 * Real.pi) 0 f2 ∧
        (∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f (f1 x) x) ∧
        IntervalIntegrable f1 volume 0 (2 * Real.pi) ∧ f (2 * Real.pi) = f 0 ∧
        (∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f1 (f2 x) x) ∧
        IntervalIntegrable f2 volume 0 (2 * Real.pi) ∧ f1 (2 * Real.pi) = f1 0)
    (hlaplace : ∀ t θ, utt t θ + theta2 t θ = 0) :
    ∀ n t, HasDerivAt (fun s ↦ fourierCoeff (u s) n) (fourierCoeff (ut t) n) t ∧
      HasDerivAt (fun s ↦ fourierCoeff (ut s) n) (fourierCoeff (utt t) n) t ∧
        fourierCoeff (utt t) n = (n : ℂ) ^ 2 * fourierCoeff (u t) n := by
  intro n t
  obtain ⟨hfirst, hsecond⟩ :=
    CylinderFourierDifferentiation.hasDerivAt_fourierCoeff_twice_of_joint_continuous hu hut hutt
      (fun θ s ↦ by
        have hfun : (fun y ↦ fourier (-n) θ • u y θ) =
            fourier (-n) θ • (fun y ↦ u y θ) := by
          funext y
          rfl
        rw [hfun]
        exact (hlong θ s).const_smul (fourier (-n) θ))
      (fun θ s ↦ by
        have hfun : (fun y ↦ fourier (-n) θ • ut y θ) =
            fourier (-n) θ • (fun y ↦ ut y θ) := by
          funext y
          rfl
        rw [hfun]
        exact (hlong2 θ s).const_smul (fourier (-n) θ))
  obtain ⟨f, f1, f2, hslice, htheta, hf, hf1, hper, hdf, hdf2, hdper⟩ := hang t
  refine ⟨hfirst, hsecond, ?_⟩
  by_cases hn : n = 0
  · subst n
    simpa using fourierCoeff_flatLaplace_zero_eq htheta hdf hdf2 hdper (hlaplace t)
  · exact fourierCoeff_flatLaplace_eq hn hslice htheta hf hf1 hper hdf hdf2 hdper (hlaplace t)

/-- All-mode angular first-derivative identity for a genuine `AddCircle` function obtained from a
periodic `C¹` representative: the nth coefficient of the angular derivative slice is `i·n` times
the nth coefficient of the slice.  The nonzero modes are the periodic integration-by-parts formula
`fourierCoeffOn_deriv_eq`; the zero mode is the mean of a derivative of a periodic function, which
vanishes (`fourierCoeffOn_secondDeriv_zero` supplies exactly this vanishing mean). -/
theorem fourierCoeff_liftIoc_deriv_eq
    {f f1 : ℝ → ℂ} (n : ℤ)
    (hf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f (f1 x) x)
    (hf1 : IntervalIntegrable f1 volume 0 (2 * Real.pi))
    (hper : f (2 * Real.pi) = f 0) :
    fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 f1) n =
      Complex.I * (n : ℂ) * fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 f) n := by
  by_cases hn : n = 0
  · subst n
    rw [@fourierCoeff_liftIoc_eq (2 * Real.pi) CircleFourierL2.circleFact 0 f1 0]
    simp only [Int.cast_zero, mul_zero, zero_mul]
    convert fourierCoeffOn_secondDeriv_zero hf hf1 hper using 1 <;> simp
  · rw [@fourierCoeff_liftIoc_eq (2 * Real.pi) CircleFourierL2.circleFact 0 f1 n,
      @fourierCoeff_liftIoc_eq (2 * Real.pi) CircleFourierL2.circleFact 0 f n]
    convert fourierCoeffOn_deriv_eq hn hf hf1 hper using 1 <;> simp

/-- All-mode angular second-derivative identity for a genuine `AddCircle` function obtained from a
periodic `C²` representative: the nth coefficient of the angular second-derivative slice is `-n²`
times the nth coefficient of the slice, the zero mode included.  This packages the nonzero-mode
`fourierCoeff_liftIoc_secondDeriv_eq` with its zero-mode companion
`fourierCoeff_liftIoc_secondDeriv_zero`. -/
theorem fourierCoeff_liftIoc_secondDeriv_eq'
    {f f1 f2 : ℝ → ℂ} (n : ℤ)
    (hf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f (f1 x) x)
    (hf1 : IntervalIntegrable f1 volume 0 (2 * Real.pi))
    (hper : f (2 * Real.pi) = f 0)
    (hdf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f1 (f2 x) x)
    (hdf2 : IntervalIntegrable f2 volume 0 (2 * Real.pi))
    (hdper : f1 (2 * Real.pi) = f1 0) :
    fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 f2) n =
      -((n : ℂ) ^ 2) * fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 f) n := by
  by_cases hn : n = 0
  · subst n
    rw [fourierCoeff_liftIoc_secondDeriv_zero hdf hdf2 hdper]
    simp
  · exact fourierCoeff_liftIoc_secondDeriv_eq hn hf hf1 hper hdf hdf2 hdper

end SteklovLean.CylinderFourierODE

section AxiomCheck

/-- info: 'SteklovLean.CylinderFourierODE.fourierCoeffOn_deriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierODE.fourierCoeffOn_deriv_eq

/-- info: 'SteklovLean.CylinderFourierODE.fourierCoeffOn_secondDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierODE.fourierCoeffOn_secondDeriv_eq

/-- info: 'SteklovLean.CylinderFourierODE.fourierCoeffOn_secondDeriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierODE.fourierCoeffOn_secondDeriv_zero

/-- info: 'SteklovLean.CylinderFourierODE.fourierCoeff_liftIoc_secondDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierODE.fourierCoeff_liftIoc_secondDeriv_eq

/-- info: 'SteklovLean.CylinderFourierODE.fourierCoeff_liftIoc_secondDeriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierODE.fourierCoeff_liftIoc_secondDeriv_zero

/-- info: 'SteklovLean.CylinderFourierODE.fourierCoeff_flatLaplace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierODE.fourierCoeff_flatLaplace_eq

/-- info: 'SteklovLean.CylinderFourierODE.fourierCoeff_flatLaplace_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierODE.fourierCoeff_flatLaplace_zero_eq

/-- info: 'SteklovLean.CylinderFourierODE.flatLaplace_modeEquation_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierODE.flatLaplace_modeEquation_at

/-- info: 'SteklovLean.CylinderFourierODE.flatLaplace_modeData_of_joint_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierODE.flatLaplace_modeData_of_joint_continuous

/-- info: 'SteklovLean.CylinderFourierODE.fourierCoeff_liftIoc_deriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierODE.fourierCoeff_liftIoc_deriv_eq

/-- info: 'SteklovLean.CylinderFourierODE.fourierCoeff_liftIoc_secondDeriv_eq'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierODE.fourierCoeff_liftIoc_secondDeriv_eq'

end AxiomCheck
