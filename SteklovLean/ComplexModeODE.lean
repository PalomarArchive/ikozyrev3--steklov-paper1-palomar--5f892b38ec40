module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CylindricalEnd
public import SteklovLean.CylinderFourierODE
public import SteklovLean.EndDecay

@[expose] public section

/-!
# Complex Fourier modes and the real mode ODE

Actual Fourier coefficients are complex.  This module proves that their real and imaginary
parts satisfy the already verified real `CrossSection.Solves` equation whenever the complex
coefficient and its first longitudinal derivative satisfy the corresponding derivative identities.
It contains no end geometry, Sobolev regularity, or Fourier extraction claim.
-/

open Complex MeasureTheory
open scoped Interval

noncomputable section

namespace SteklovLean.ComplexModeODE

open SteklovLean.CylindricalEnd
open Filter
open Topology

/-- The real part of a complex mode satisfying `a'' = c² a` satisfies the existing real mode
equation. -/
theorem solves_re_of_complex_mode {c : ℝ} {a b : ℝ → ℂ}
    (hfirst : ∀ t, HasDerivAt a (b t) t)
    (hsecond : ∀ t, HasDerivAt b ((c : ℂ) ^ 2 * a t) t) :
    CrossSection.Solves c (fun t ↦ (a t).re) := by
  have hfun : (fun t ↦ (a t).re) = (Complex.reCLM : ℂ → ℝ) ∘ a := by funext t; rfl
  have hderiv : deriv (fun t ↦ (a t).re) = fun t ↦ (b t).re := by
    funext t
    rw [hfun]
    change deriv ((Complex.reCLM : ℂ → ℝ) ∘ a) t = Complex.reCLM (b t)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hfirst t)).deriv
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [hfun]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hfirst t)).differentiableAt
  · rw [hderiv]
    intro t
    change DifferentiableAt ℝ ((Complex.reCLM : ℂ → ℝ) ∘ b) t
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hsecond t)).differentiableAt
  · rw [hderiv]
    intro t
    have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hsecond t)).deriv
    have hre : ((c : ℂ) ^ 2).re = c ^ 2 := by
      rw [pow_two, Complex.mul_re]
      simp
      ring
    have him : ((c : ℂ) ^ 2).im = 0 := by
      rw [pow_two, Complex.mul_im]
      simp
    change deriv (fun t ↦ (b t).re) t = c ^ 2 * (a t).re
    rw [show (fun t ↦ (b t).re) = (Complex.reCLM : ℂ → ℝ) ∘ b by funext t; rfl]
    rw [hd]
    change (((c : ℂ) ^ 2 * a t).re) = c ^ 2 * (a t).re
    rw [Complex.mul_re, hre, him]
    ring

/-- The imaginary part of a complex mode satisfying `a'' = c² a` satisfies the existing real
mode equation. -/
theorem solves_im_of_complex_mode {c : ℝ} {a b : ℝ → ℂ}
    (hfirst : ∀ t, HasDerivAt a (b t) t)
    (hsecond : ∀ t, HasDerivAt b ((c : ℂ) ^ 2 * a t) t) :
    CrossSection.Solves c (fun t ↦ (a t).im) := by
  have hfun : (fun t ↦ (a t).im) = (Complex.imCLM : ℂ → ℝ) ∘ a := by funext t; rfl
  have hderiv : deriv (fun t ↦ (a t).im) = fun t ↦ (b t).im := by
    funext t
    rw [hfun]
    change deriv ((Complex.imCLM : ℂ → ℝ) ∘ a) t = Complex.imCLM (b t)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hfirst t)).deriv
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [hfun]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hfirst t)).differentiableAt
  · rw [hderiv]
    intro t
    change DifferentiableAt ℝ ((Complex.imCLM : ℂ → ℝ) ∘ b) t
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hsecond t)).differentiableAt
  · rw [hderiv]
    intro t
    have hd := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hsecond t)).deriv
    have hre : ((c : ℂ) ^ 2).re = c ^ 2 := by
      rw [pow_two, Complex.mul_re]
      simp
      ring
    have him : ((c : ℂ) ^ 2).im = 0 := by
      rw [pow_two, Complex.mul_im]
      simp
    change deriv (fun t ↦ (b t).im) t = c ^ 2 * (a t).im
    rw [show (fun t ↦ (b t).im) = (Complex.imCLM : ℂ → ℝ) ∘ b by funext t; rfl]
    rw [hd]
    change (((c : ℂ) ^ 2 * a t).im) = c ^ 2 * (a t).im
    rw [Complex.mul_im, hre, him]
    ring

/-- A positive complex Fourier mode with weighted real and imaginary parts has no growing
component.  Thus its explicitly supplied first coefficient derivative is the decaying derivative
at every cylinder slice.  The two weighted hypotheses remain separate: this is a mode-selection
lemma, not a way to obtain weighted control from a geometric end. -/
theorem deriv_eq_neg_mul_of_complex_mode_of_inWeighted
    {c δ : ℝ} {a b : ℝ → ℂ} (hc : 0 < c) (hneg : -c < δ) (hδc : δ < c)
    (hfirst : ∀ r, HasDerivAt a (b r) r)
    (hsecond : ∀ r, HasDerivAt b ((c : ℂ) ^ 2 * a r) r)
    (hre : SteklovLean.HalfLine.InWeighted δ (fun r ↦ (a r).re))
    (him : SteklovLean.HalfLine.InWeighted δ (fun r ↦ (a r).im)) (t : ℝ) :
    b t = -(c : ℂ) * a t := by
  have hsolre := solves_re_of_complex_mode (c := c) hfirst hsecond
  have hsolim := solves_im_of_complex_mode (c := c) hfirst hsecond
  have hformre := CrossSection.unique_solution hc hneg hδc hsolre hre
  have hformim := CrossSection.unique_solution hc hneg hδc hsolim him
  have hderiv_re : deriv (fun r ↦ (a r).re) t = (b t).re := by
    change deriv ((Complex.reCLM : ℂ → ℝ) ∘ a) t = Complex.reCLM (b t)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hfirst t)).deriv
  have hderiv_im : deriv (fun r ↦ (a r).im) t = (b t).im := by
    change deriv ((Complex.imCLM : ℂ → ℝ) ∘ a) t = Complex.imCLM (b t)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hfirst t)).deriv
  have hbre : (b t).re = -c * (a t).re := by
    calc
      (b t).re = deriv (fun r ↦ (a r).re) t := hderiv_re.symm
      _ = (a 0).re * (-c * Real.exp (-c * t)) := by
        rw [show (fun r ↦ (a r).re) = fun r ↦ (a 0).re * Real.exp (-c * r) by
          funext r; exact hformre r]
        exact ((Indicial.hasDerivAt_exp_mul (-c) t).const_mul (a 0).re).deriv
      _ = -c * (a t).re := by rw [hformre t]; ring
  have hbim : (b t).im = -c * (a t).im := by
    calc
      (b t).im = deriv (fun r ↦ (a r).im) t := hderiv_im.symm
      _ = (a 0).im * (-c * Real.exp (-c * t)) := by
        rw [show (fun r ↦ (a r).im) = fun r ↦ (a 0).im * Real.exp (-c * r) by
          funext r; exact hformim r]
        exact ((Indicial.hasDerivAt_exp_mul (-c) t).const_mul (a 0).im).deriv
      _ = -c * (a t).im := by rw [hformim t]; ring
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hbre, hbim]

/-- The real part of an actual complex Fourier mode has the explicit two-exponential form. -/
theorem two_mul_eq_comb_re_of_complex_mode {c : ℝ} {a b : ℝ → ℂ}
    (hfirst : ∀ t, HasDerivAt a (b t) t)
    (hsecond : ∀ t, HasDerivAt b ((c : ℂ) ^ 2 * a t) t) (t : ℝ) :
    2 * c * (a t).re =
      ((b 0).re + c * (a 0).re) * Real.exp (c * t) -
        ((b 0).re - c * (a 0).re) * Real.exp (-c * t) := by
  have hderiv : deriv (fun t ↦ (a t).re) = fun t ↦ (b t).re := by
    funext s
    change deriv ((Complex.reCLM : ℂ → ℝ) ∘ a) s = Complex.reCLM (b s)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hfirst s)).deriv
  have h := CrossSection.two_mul_eq_comb (solves_re_of_complex_mode hfirst hsecond) t
  rw [hderiv] at h
  exact h

/-- The imaginary part of an actual complex Fourier mode has the explicit two-exponential form. -/
theorem two_mul_eq_comb_im_of_complex_mode {c : ℝ} {a b : ℝ → ℂ}
    (hfirst : ∀ t, HasDerivAt a (b t) t)
    (hsecond : ∀ t, HasDerivAt b ((c : ℂ) ^ 2 * a t) t) (t : ℝ) :
    2 * c * (a t).im =
      ((b 0).im + c * (a 0).im) * Real.exp (c * t) -
        ((b 0).im - c * (a 0).im) * Real.exp (-c * t) := by
  have hderiv : deriv (fun t ↦ (a t).im) = fun t ↦ (b t).im := by
    funext s
    change deriv ((Complex.imCLM : ℂ → ℝ) ∘ a) s = Complex.imCLM (b s)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hfirst s)).deriv
  have h := CrossSection.two_mul_eq_comb (solves_im_of_complex_mode hfirst hsecond) t
  rw [hderiv] at h
  exact h

/-- The two real separated-mode identities recombine into the exact complex Fourier-mode
formula.  This is the coefficient reconstruction needed before a future Fourier-isometry
argument can compare a supplied flat-cylinder slice with a synthesized one.  It does not give
any coefficient summability, PDE regularity, or geometric-end transfer. -/
theorem two_mul_eq_comb_of_complex_mode {c : ℝ} {a b : ℝ → ℂ}
    (hfirst : ∀ t, HasDerivAt a (b t) t)
    (hsecond : ∀ t, HasDerivAt b ((c : ℂ) ^ 2 * a t) t) (t : ℝ) :
    2 * (c : ℂ) * a t =
      (b 0 + (c : ℂ) * a 0) * ((Real.exp (c * t) : ℝ) : ℂ) -
        (b 0 - (c : ℂ) * a 0) * ((Real.exp (-c * t) : ℝ) : ℂ) := by
  have hplus_re : (Complex.exp ((c : ℂ) * (t : ℂ))).re = Real.exp (c * t) := by
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_re]
  have hplus_im : (Complex.exp ((c : ℂ) * (t : ℂ))).im = 0 := by
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_im]
  have hminus_re : (Complex.exp (-((c : ℂ) * (t : ℂ)))).re = Real.exp (-c * t) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_re]
    congr 1
    ring
  have hminus_im : (Complex.exp (-((c : ℂ) * (t : ℂ)))).im = 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_im]
  apply Complex.ext
  · convert two_mul_eq_comb_re_of_complex_mode hfirst hsecond t using 1 <;>
      norm_num [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, hplus_re, hplus_im, hminus_re, hminus_im]
  · convert two_mul_eq_comb_im_of_complex_mode hfirst hsecond t using 1 <;>
      norm_num [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, hplus_re, hplus_im, hminus_re, hminus_im]

/-- A complex simple-root mode is zero when it and its `exp(ct)` rescaling vanish at the
positive cylinder end.  The proof applies the real ODE elimination separately to its real and
imaginary parts.  It retains the complex mode equation explicitly and supplies no geometric-end
or Fourier-extraction bridge. -/
theorem eq_zero_of_complex_mode_of_tendsto_zero_of_tendsto_exp_mul_zero
    {c : ℝ} (hc : 0 < c) {a b : ℝ → ℂ}
    (hfirst : ∀ t, HasDerivAt a (b t) t)
    (hsecond : ∀ t, HasDerivAt b ((c : ℂ) ^ 2 * a t) t)
    (hlim : Tendsto a atTop (𝓝 0))
    (hscaled : Tendsto (fun t : ℝ ↦ (Real.exp (c * t) : ℂ) * a t) atTop (𝓝 0))
    (t : ℝ) : a t = 0 := by
  have hlimre' := (Complex.continuous_re.tendsto 0).comp hlim
  change Tendsto (Complex.re ∘ a) atTop (𝓝 (Complex.re 0)) at hlimre'
  have hlimre : Tendsto (fun s : ℝ ↦ (a s).re) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hlimre'
  have hlimim' := (Complex.continuous_im.tendsto 0).comp hlim
  change Tendsto (Complex.im ∘ a) atTop (𝓝 (Complex.im 0)) at hlimim'
  have hlimim : Tendsto (fun s : ℝ ↦ (a s).im) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hlimim'
  have hscaledre' := (Complex.continuous_re.tendsto 0).comp hscaled
  change Tendsto (Complex.re ∘ fun s : ℝ ↦ (Real.exp (c * s) : ℂ) * a s) atTop
    (𝓝 (Complex.re 0)) at hscaledre'
  have hscaledre : Tendsto (fun s : ℝ ↦ Real.exp (c * s) * (a s).re) atTop (𝓝 0) := by
    refine hscaledre'.congr' (Eventually.of_forall fun s ↦ ?_)
    change ((Real.exp (c * s) : ℂ) * a s).re = Real.exp (c * s) * (a s).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hscaledim' := (Complex.continuous_im.tendsto 0).comp hscaled
  change Tendsto (Complex.im ∘ fun s : ℝ ↦ (Real.exp (c * s) : ℂ) * a s) atTop
    (𝓝 (Complex.im 0)) at hscaledim'
  have hscaledim : Tendsto (fun s : ℝ ↦ Real.exp (c * s) * (a s).im) atTop (𝓝 0) := by
    refine hscaledim'.congr' (Eventually.of_forall fun s ↦ ?_)
    change ((Real.exp (c * s) : ℂ) * a s).im = Real.exp (c * s) * (a s).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  apply Complex.ext
  · exact EndDecay.eq_zero_of_solves_of_tendsto_zero_of_tendsto_exp_mul_zero hc
      (solves_re_of_complex_mode hfirst hsecond) hlimre hscaledre t
  · exact EndDecay.eq_zero_of_solves_of_tendsto_zero_of_tendsto_exp_mul_zero hc
      (solves_im_of_complex_mode hfirst hsecond) hlimim hscaledim t

/-- A complex zero-root mode converging to zero at the positive end is identically zero.  The
proof is the real and imaginary double-root elimination.  It retains the complex derivative
equations explicitly and makes no Fourier-extraction or geometric-end claim. -/
theorem eq_zero_of_complex_zero_mode_of_tendsto_zero {a b : ℝ → ℂ}
    (hfirst : ∀ t, HasDerivAt a (b t) t)
    (hsecond : ∀ t, HasDerivAt b ((0 : ℂ) ^ 2 * a t) t)
    (hlim : Tendsto a atTop (𝓝 0)) (t : ℝ) : a t = 0 := by
  have hlimre' := (Complex.continuous_re.tendsto 0).comp hlim
  change Tendsto (Complex.re ∘ a) atTop (𝓝 (Complex.re 0)) at hlimre'
  have hlimre : Tendsto (fun s : ℝ ↦ (a s).re) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hlimre'
  have hlimim' := (Complex.continuous_im.tendsto 0).comp hlim
  change Tendsto (Complex.im ∘ a) atTop (𝓝 (Complex.im 0)) at hlimim'
  have hlimim : Tendsto (fun s : ℝ ↦ (a s).im) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hlimim'
  apply Complex.ext
  · exact EndDecay.eq_zero_of_solves_zero_of_tendsto_zero
      (solves_re_of_complex_mode (c := 0) hfirst hsecond) hlimre t
  · exact EndDecay.eq_zero_of_solves_zero_of_tendsto_zero
      (solves_im_of_complex_mode (c := 0) hfirst hsecond) hlimim t

/-- A nonzero complex separated mode with the exact decaying initial derivative is its decaying
exponential.  This is a coefficient-level uniqueness statement; crucially, the initial derivative
condition remains an explicit hypothesis rather than being inferred from the flat PDE alone. -/
theorem eq_expNeg_of_complex_mode_of_initial_deriv {c : ℝ} {a b : ℝ → ℂ}
    (hc : c ≠ 0) (hfirst : ∀ t, HasDerivAt a (b t) t)
    (hsecond : ∀ t, HasDerivAt b ((c : ℂ) ^ 2 * a t) t)
    (hinit : b 0 = -(c : ℂ) * a 0) (t : ℝ) :
    a t = a 0 * ((Real.exp (-c * t) : ℝ) : ℂ) := by
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hcn)
  calc
    (2 : ℂ) * (c : ℂ) * a t = 2 * (c : ℂ) * a t := by ring
    _ = (b 0 + (c : ℂ) * a 0) * ((Real.exp (c * t) : ℝ) : ℂ) -
        (b 0 - (c : ℂ) * a 0) * ((Real.exp (-c * t) : ℝ) : ℂ) :=
      two_mul_eq_comb_of_complex_mode hfirst hsecond t
    _ = (2 : ℂ) * (c : ℂ) * (a 0 * ((Real.exp (-c * t) : ℝ) : ℂ)) := by
      rw [hinit]
      ring

/-- A flat-cylinder Fourier mode whose two longitudinal derivatives and angular equation are supplied has a real coefficient satisfying the verified ODE. This remains a flat-model bridge: it contains no regular-end transfer or Sobolev regularity claim. -/
theorem solves_re_of_flatLaplace_mode
    {u ut utt : ℝ → AddCircle (2 * Real.pi) → ℂ} {n : ℤ}
    (hfirst : ∀ t, HasDerivAt (fun s ↦ fourierCoeff (u s) n)
      (fourierCoeff (ut t) n) t)
    (hsecond : ∀ t, HasDerivAt (fun s ↦ fourierCoeff (ut s) n)
      (fourierCoeff (utt t) n) t)
    (hmode : ∀ t, fourierCoeff (utt t) n =
      (n : ℂ) ^ 2 * fourierCoeff (u t) n) :
    CrossSection.Solves (n : ℝ) (fun t ↦ (fourierCoeff (u t) n).re) := by
  apply solves_re_of_complex_mode hfirst
  intro t
  have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_num
  rw [hcast, ← hmode t]
  exact hsecond t

/-- The imaginary part of a flat-cylinder Fourier mode with supplied longitudinal derivatives
and supplied angular equation satisfies the same verified real separated-mode ODE.  This is the
second real component of the flat Fourier reduction only; it neither derives the PDE hypotheses
nor transfers them to a regular geometric end. -/
theorem solves_im_of_flatLaplace_mode
    {u ut utt : ℝ → AddCircle (2 * Real.pi) → ℂ} {n : ℤ}
    (hfirst : ∀ t, HasDerivAt (fun s ↦ fourierCoeff (u s) n)
      (fourierCoeff (ut t) n) t)
    (hsecond : ∀ t, HasDerivAt (fun s ↦ fourierCoeff (ut s) n)
      (fourierCoeff (utt t) n) t)
    (hmode : ∀ t, fourierCoeff (utt t) n =
      (n : ℂ) ^ 2 * fourierCoeff (u t) n) :
    CrossSection.Solves (n : ℝ) (fun t ↦ (fourierCoeff (u t) n).im) := by
  apply solves_im_of_complex_mode hfirst
  intro t
  have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_num
  rw [hcast, ← hmode t]
  exact hsecond t

/-- The periodic flat-cylinder hypotheses give the real double-root Fourier mode the actual
zero-root equation.  The angular zeroth symbol is proved by the fundamental theorem of calculus,
so no invalid division by the frequency occurs. This remains a local flat-model reduction. -/
theorem solves_re_of_flatLaplace_zero_mode
    {u ut utt theta2 : ℝ → AddCircle (2 * Real.pi) → ℂ}
    {f1 f2 : ℝ → ℝ → ℂ}
    (hfirst : ∀ t, HasDerivAt (fun s ↦ fourierCoeff (u s) 0)
      (fourierCoeff (ut t) 0) t)
    (hsecond : ∀ t, HasDerivAt (fun s ↦ fourierCoeff (ut s) 0)
      (fourierCoeff (utt t) 0) t)
    (htheta : ∀ t, theta2 t = AddCircle.liftIoc (2 * Real.pi) 0 (f2 t))
    (hdf : ∀ t x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt (f1 t) (f2 t x) x)
    (hdf2 : ∀ t, IntervalIntegrable (f2 t) volume 0 (2 * Real.pi))
    (hdper : ∀ t, f1 t (2 * Real.pi) = f1 t 0)
    (hlaplace : ∀ t theta, utt t theta + theta2 t theta = 0) :
    CrossSection.Solves 0 (fun t ↦ (fourierCoeff (u t) 0).re) := by
  have hmode : ∀ t, fourierCoeff (utt t) 0 = ((0 : ℤ) : ℂ) ^ 2 * fourierCoeff (u t) 0 := by
    intro t
    rw [CylinderFourierODE.fourierCoeff_flatLaplace_zero_eq
      (htheta t) (hdf t) (hdf2 t) (hdper t) (hlaplace t)]
    norm_num
  simpa using solves_re_of_flatLaplace_mode hfirst hsecond hmode

/-- The imaginary component obeys the same double-root conclusion under the same explicit
periodic flat-cylinder hypotheses. It adds no Sobolev regularity or geometric-end transfer. -/
theorem solves_im_of_flatLaplace_zero_mode
    {u ut utt theta2 : ℝ → AddCircle (2 * Real.pi) → ℂ}
    {f1 f2 : ℝ → ℝ → ℂ}
    (hfirst : ∀ t, HasDerivAt (fun s ↦ fourierCoeff (u s) 0)
      (fourierCoeff (ut t) 0) t)
    (hsecond : ∀ t, HasDerivAt (fun s ↦ fourierCoeff (ut s) 0)
      (fourierCoeff (utt t) 0) t)
    (htheta : ∀ t, theta2 t = AddCircle.liftIoc (2 * Real.pi) 0 (f2 t))
    (hdf : ∀ t x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt (f1 t) (f2 t x) x)
    (hdf2 : ∀ t, IntervalIntegrable (f2 t) volume 0 (2 * Real.pi))
    (hdper : ∀ t, f1 t (2 * Real.pi) = f1 t 0)
    (hlaplace : ∀ t theta, utt t theta + theta2 t theta = 0) :
    CrossSection.Solves 0 (fun t ↦ (fourierCoeff (u t) 0).im) := by
  have hmode : ∀ t, fourierCoeff (utt t) 0 = ((0 : ℤ) : ℂ) ^ 2 * fourierCoeff (u t) 0 := by
    intro t
    rw [CylinderFourierODE.fourierCoeff_flatLaplace_zero_eq
      (htheta t) (hdf t) (hdf2 t) (hdper t) (hlaplace t)]
    norm_num
  simpa using solves_im_of_flatLaplace_mode hfirst hsecond hmode

/-- A supplied actual circle `L²` curve is the canonical high-frequency damped synthesis at a
nonnegative time once all of its Fourier modes satisfy the displayed separated ODE, every retained
mode has the explicit decaying initial derivative, and all lower modes vanish.  This is the
completed flat coefficient-to-slice bridge; it deliberately does not derive any of these
hypotheses from a cylinder PDE, weighted Sobolev regularity, or a geometric end. -/
theorem eq_positiveTailDampedSynthesize_of_flat_mode_data
    {u ut utt : ℝ → Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi)
      CircleFourierL2.circleFact)} {t : ℝ} (ht : 0 ≤ t)
    (hfirst : ∀ n s, HasDerivAt (fun r ↦ fourierCoeff (u r) n)
      (fourierCoeff (ut s) n) s)
    (hsecond : ∀ n s, HasDerivAt (fun r ↦ fourierCoeff (ut r) n)
      (fourierCoeff (utt s) n) s)
    (hmode : ∀ n s, fourierCoeff (utt s) n =
      (n : ℂ) ^ 2 * fourierCoeff (u s) n)
    (hinit : ∀ n : ℤ, (2 : ℤ) ≤ n →
      fourierCoeff (ut 0) n = -(n : ℂ) * fourierCoeff (u 0) n)
    (hlow : ∀ s (n : ℤ), n < 2 → fourierCoeff (u s) n = 0) :
    u t = CircleFourierL2.positiveTailDampedSynthesize (u 0) t ht := by
  apply CircleFourierL2.eq_positiveTailDampedSynthesize_of_fourierCoeff (u 0) (u t) t ht
  intro n
  by_cases hn : (2 : ℤ) ≤ n
  · have hcn : (n : ℝ) ≠ 0 := by
      exact_mod_cast (show (n : ℤ) ≠ 0 by omega)
    have hsecond' : ∀ s, HasDerivAt (fun r ↦ fourierCoeff (ut r) n)
        ((((n : ℝ) : ℂ) ^ 2) * fourierCoeff (u s) n) s := by
      intro s
      have hcast : (((n : ℝ) : ℂ) ^ 2) = (n : ℂ) ^ 2 := by norm_num
      rw [hcast, ← hmode n s]
      exact hsecond n s
    have hinit' : fourierCoeff (ut 0) n =
        -((n : ℝ) : ℂ) * fourierCoeff (u 0) n := by
      have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_num
      rw [hcast]
      exact hinit n hn
    have hdecay := eq_expNeg_of_complex_mode_of_initial_deriv hcn (hfirst n) hsecond'
      hinit' t
    rw [CircleFourierL2.positiveTailDampedCoeff, ite_eq_left hn]
    simpa [mul_comm] using hdecay
  · rw [CircleFourierL2.positiveTailDampedCoeff, ite_eq_right hn]
    exact hlow t n (lt_of_not_ge hn)

/-- A supplied actual circle `L²` curve is the canonical two-sided high-frequency damped
synthesis once every Fourier mode satisfies the separated flat ODE, every mode of absolute
frequency at least two has the explicit decaying initial derivative, and all lower absolute
frequencies vanish.  This is still a flat coefficient-to-slice bridge: it does not derive these
hypotheses from a geometric end or identify the result with the paper's end field. -/
theorem eq_twoSidedTailDampedSynthesize_of_flat_mode_data
    {u ut utt : ℝ → Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi)
      CircleFourierL2.circleFact)} {t : ℝ} (ht : 0 ≤ t)
    (hfirst : ∀ n s, HasDerivAt (fun r ↦ fourierCoeff (u r) n)
      (fourierCoeff (ut s) n) s)
    (hsecond : ∀ n s, HasDerivAt (fun r ↦ fourierCoeff (ut r) n)
      (fourierCoeff (utt s) n) s)
    (hmode : ∀ n s, fourierCoeff (utt s) n =
      (n : ℂ) ^ 2 * fourierCoeff (u s) n)
    (hinit : ∀ n : ℤ, 2 ≤ n.natAbs →
      fourierCoeff (ut 0) n = -(((n.natAbs : ℕ) : ℝ) : ℂ) * fourierCoeff (u 0) n)
    (hlow : ∀ s (n : ℤ), n.natAbs < 2 → fourierCoeff (u s) n = 0) :
    u t = CircleFourierL2.twoSidedTailDampedSynthesize (u 0) t ht := by
  apply CircleFourierL2.eq_twoSidedTailDampedSynthesize_of_fourierCoeff
  intro n
  by_cases hn : 2 ≤ n.natAbs
  · have hcn : ((n.natAbs : ℕ) : ℝ) ≠ 0 := by
      have hpos : (0 : ℝ) < (n.natAbs : ℕ) := by
        exact_mod_cast (show 0 < n.natAbs by omega)
      exact ne_of_gt hpos
    have hcast : ((((n.natAbs : ℕ) : ℝ) : ℂ) ^ 2) = (n : ℂ) ^ 2 := by
      have hcastR : ((n.natAbs : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      exact_mod_cast hcastR
    have hsecond' : ∀ s, HasDerivAt (fun r ↦ fourierCoeff (ut r) n)
        (((((n.natAbs : ℕ) : ℝ) : ℂ) ^ 2) * fourierCoeff (u s) n) s := by
      intro s
      rw [hcast, ← hmode n s]
      exact hsecond n s
    have hdecay := eq_expNeg_of_complex_mode_of_initial_deriv hcn (hfirst n) hsecond'
      (hinit n hn) t
    rw [CircleFourierL2.twoSidedTailDampedCoeff, ite_eq_left hn]
    simpa [mul_comm] using hdecay
  · rw [CircleFourierL2.twoSidedTailDampedCoeff, ite_eq_right hn]
    exact hlow t n (Nat.lt_of_not_ge hn)

/-- The same flat coefficient-to-slice bridge may start at any explicit cylinder slice.  This
keeps the full longitudinal Fourier-ODE, decaying-derivative, and lower-mode hypotheses; it only
translates their base time.  In particular, it does not derive those hypotheses from a geometric
end or promote the resulting L2 equality to a pointwise Fourier expansion. -/
theorem eq_positiveTailDampedSynthesize_of_flat_mode_data_from
    {u ut utt : ℝ → Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi)
      CircleFourierL2.circleFact)} {s t : ℝ} (hst : s ≤ t)
    (hfirst : ∀ n r, HasDerivAt (fun q ↦ fourierCoeff (u q) n)
      (fourierCoeff (ut r) n) r)
    (hsecond : ∀ n r, HasDerivAt (fun q ↦ fourierCoeff (ut q) n)
      (fourierCoeff (utt r) n) r)
    (hmode : ∀ n r, fourierCoeff (utt r) n =
      (n : ℂ) ^ 2 * fourierCoeff (u r) n)
    (hinit : ∀ n : ℤ, (2 : ℤ) ≤ n →
      fourierCoeff (ut s) n = -(n : ℂ) * fourierCoeff (u s) n)
    (hlow : ∀ r (n : ℤ), n < 2 → fourierCoeff (u r) n = 0) :
    u t = CircleFourierL2.positiveTailDampedSynthesize (u s) (t - s) (sub_nonneg.mpr hst) := by
  have h := eq_positiveTailDampedSynthesize_of_flat_mode_data
    (u := fun r ↦ u (r + s)) (ut := fun r ↦ ut (r + s)) (utt := fun r ↦ utt (r + s))
    (t := t - s) (sub_nonneg.mpr hst)
    (fun n r ↦ by
      change HasDerivAt ((fun q ↦ fourierCoeff (u q) n) ∘ fun q ↦ q + s)
        (fourierCoeff (ut (r + s)) n) r
      simpa using HasDerivAt.scomp (𝕜 := ℝ) r (hfirst n (r + s))
        ((hasDerivAt_id' r).add_const s))
    (fun n r ↦ by
      change HasDerivAt ((fun q ↦ fourierCoeff (ut q) n) ∘ fun q ↦ q + s)
        (fourierCoeff (utt (r + s)) n) r
      simpa using HasDerivAt.scomp (𝕜 := ℝ) r (hsecond n (r + s))
        ((hasDerivAt_id' r).add_const s))
    (fun n r ↦ hmode n (r + s)) (by simpa using hinit)
    (fun r n hn ↦ hlow (r + s) n hn)
  simpa using h

/-- A smooth periodic flat harmonic field itself, rather than a separately postulated family of
Fourier-coefficient ODEs, has the canonical positive-tail `L²` synthesis whenever its low modes
vanish and its retained modes have the displayed decaying initial derivative.  Each circle slice
is placed in `L²` by the continuous-function embedding, and the Fourier coefficient equalities
are the actual Haar integral identities.

This closes the pointwise-flat-field-to-`L²`-tail bridge only.  It does not derive the smooth
field, periodic angular representatives, low-mode condition, or initial derivative condition from
weighted Sobolev data or from a geometric regular end. -/
theorem toLp_eq_positiveTailDampedSynthesize_of_joint_continuous_flat_harmonic
    {u ut utt theta2 : ℝ → AddCircle (2 * Real.pi) → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hu : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ u p.1 p.2))
    (hut : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ut p.1 p.2))
    (hutt : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ utt p.1 p.2))
    (hlong : ∀ θ s, HasDerivAt (fun r ↦ u r θ) (ut s θ) s)
    (hlong2 : ∀ θ s, HasDerivAt (fun r ↦ ut r θ) (utt s θ) s)
    (hang : ∀ s, ∃ f f1 f2 : ℝ → ℂ,
      u s = AddCircle.liftIoc (2 * Real.pi) 0 f ∧
        theta2 s = AddCircle.liftIoc (2 * Real.pi) 0 f2 ∧
        (∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f (f1 x) x) ∧
        IntervalIntegrable f1 volume 0 (2 * Real.pi) ∧ f (2 * Real.pi) = f 0 ∧
        (∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f1 (f2 x) x) ∧
        IntervalIntegrable f2 volume 0 (2 * Real.pi) ∧ f1 (2 * Real.pi) = f1 0)
    (hlaplace : ∀ s θ, utt s θ + theta2 s θ = 0)
    (hinit : ∀ n : ℤ, (2 : ℤ) ≤ n →
      fourierCoeff (ut 0) n = -(n : ℂ) * fourierCoeff (u 0) n)
    (hlow : ∀ s (n : ℤ), n < 2 → fourierCoeff (u s) n = 0) :
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
        ⟨u t, hu.comp (Continuous.prodMk_right t)⟩ =
      CircleFourierL2.positiveTailDampedSynthesize
        (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
          ⟨u 0, hu.comp (Continuous.prodMk_right 0)⟩) t ht := by
  let uC : ℝ → C(AddCircle (2 * Real.pi), ℂ) := fun s ↦
    ⟨u s, hu.comp (Continuous.prodMk_right s)⟩
  let utC : ℝ → C(AddCircle (2 * Real.pi), ℂ) := fun s ↦
    ⟨ut s, hut.comp (Continuous.prodMk_right s)⟩
  let uttC : ℝ → C(AddCircle (2 * Real.pi), ℂ) := fun s ↦
    ⟨utt s, hutt.comp (Continuous.prodMk_right s)⟩
  have hdata := CylinderFourierODE.flatLaplace_modeData_of_joint_continuous
    hu hut hutt hlong hlong2 hang hlaplace
  have huCoeff (s : ℝ) (n : ℤ) :
      fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (uC s)) n =
        fourierCoeff (u s) n := by
    simpa [uC] using (fourierCoeff_toLp (f := uC s) n)
  have hutCoeff (s : ℝ) (n : ℤ) :
      fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (utC s)) n =
        fourierCoeff (ut s) n := by
    simpa [utC] using (fourierCoeff_toLp (f := utC s) n)
  have huttCoeff (s : ℝ) (n : ℤ) :
      fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (uttC s)) n =
        fourierCoeff (utt s) n := by
    simpa [uttC] using (fourierCoeff_toLp (f := uttC s) n)
  change ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (uC t) =
    CircleFourierL2.positiveTailDampedSynthesize
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (uC 0)) t ht
  exact eq_positiveTailDampedSynthesize_of_flat_mode_data ht
    (u := fun s ↦ ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (uC s))
    (ut := fun s ↦ ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (utC s))
    (utt := fun s ↦ ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (uttC s))
    (fun n s ↦ by simpa only [huCoeff, hutCoeff] using (hdata n s).1)
    (fun n s ↦ by simpa only [hutCoeff, huttCoeff] using (hdata n s).2.1)
    (fun n s ↦ by simpa only [huCoeff, huttCoeff] using (hdata n s).2.2)
    (fun n hn ↦ by simpa only [huCoeff, hutCoeff] using hinit n hn)
    (fun s n hn ↦ by simpa only [huCoeff] using hlow s n hn)

end SteklovLean.ComplexModeODE

section AxiomCheck

/-- info: 'SteklovLean.ComplexModeODE.solves_re_of_complex_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.solves_re_of_complex_mode

/-- info: 'SteklovLean.ComplexModeODE.solves_im_of_complex_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.solves_im_of_complex_mode

/-- info: 'SteklovLean.ComplexModeODE.deriv_eq_neg_mul_of_complex_mode_of_inWeighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.deriv_eq_neg_mul_of_complex_mode_of_inWeighted

/-- info: 'SteklovLean.ComplexModeODE.two_mul_eq_comb_re_of_complex_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.two_mul_eq_comb_re_of_complex_mode

/-- info: 'SteklovLean.ComplexModeODE.two_mul_eq_comb_im_of_complex_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.two_mul_eq_comb_im_of_complex_mode

/-- info: 'SteklovLean.ComplexModeODE.two_mul_eq_comb_of_complex_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.two_mul_eq_comb_of_complex_mode

/-- info: 'SteklovLean.ComplexModeODE.eq_zero_of_complex_mode_of_tendsto_zero_of_tendsto_exp_mul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.eq_zero_of_complex_mode_of_tendsto_zero_of_tendsto_exp_mul_zero

/-- info: 'SteklovLean.ComplexModeODE.eq_zero_of_complex_zero_mode_of_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.eq_zero_of_complex_zero_mode_of_tendsto_zero

/-- info: 'SteklovLean.ComplexModeODE.eq_expNeg_of_complex_mode_of_initial_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.eq_expNeg_of_complex_mode_of_initial_deriv

/-- info: 'SteklovLean.ComplexModeODE.solves_re_of_flatLaplace_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.solves_re_of_flatLaplace_mode

/-- info: 'SteklovLean.ComplexModeODE.solves_im_of_flatLaplace_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.solves_im_of_flatLaplace_mode

/-- info: 'SteklovLean.ComplexModeODE.solves_re_of_flatLaplace_zero_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.solves_re_of_flatLaplace_zero_mode

/-- info: 'SteklovLean.ComplexModeODE.solves_im_of_flatLaplace_zero_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.solves_im_of_flatLaplace_zero_mode

/-- info: 'SteklovLean.ComplexModeODE.eq_positiveTailDampedSynthesize_of_flat_mode_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.eq_positiveTailDampedSynthesize_of_flat_mode_data

/-- info: 'SteklovLean.ComplexModeODE.eq_twoSidedTailDampedSynthesize_of_flat_mode_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.eq_twoSidedTailDampedSynthesize_of_flat_mode_data

/-- info: 'SteklovLean.ComplexModeODE.eq_positiveTailDampedSynthesize_of_flat_mode_data_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.eq_positiveTailDampedSynthesize_of_flat_mode_data_from

/-- info: 'SteklovLean.ComplexModeODE.toLp_eq_positiveTailDampedSynthesize_of_joint_continuous_flat_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexModeODE.toLp_eq_positiveTailDampedSynthesize_of_joint_continuous_flat_harmonic

end AxiomCheck
