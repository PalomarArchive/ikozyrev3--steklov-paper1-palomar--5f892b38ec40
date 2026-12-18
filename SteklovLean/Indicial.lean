module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Indicial roots: the model computation behind Lockhart–McOwen

On a manifold with cylindrical ends an elliptic operator is, near infinity, a translation
invariant model operator; Lockhart–McOwen's theorem says that the weighted space `W^{k,p}_δ` is a
Fredholm setting exactly when the weight `δ` avoids a discrete set of **indicial roots**,
determined by that model.  This file carries out the whole mechanism in its simplest instance, on
the line, where nothing has to be assumed:

* the model operator is `L u = -u'' + c²u` (one Fourier mode of the cylinder Laplacian, `c` the
  frequency in the cross-section);
* its **indicial roots are `±c`**: the exponential `e^{at}` solves `L u = 0` exactly when `a² = c²`
  (`model_exp_eq_zero_iff`);
* the Green kernel of `L` is `e^{-c|t-s|}/(2c)`, and the weighted integral defining the model
  estimate — the kernel read against the weight `e^{δ r}` — **converges exactly when `|δ| < c`**
  (`integrable_kern_iff`), i.e. exactly when the weight lies strictly between the indicial roots.

So the exceptional weights of the model are its indicial roots, and they are exactly the exponents
of its exponential solutions.  That is the content of the indicial condition, and here it is a
theorem rather than a hypothesis.

## What the window `|δ| < c` is, and what it is NOT

It is NOT the Fredholm range.  Lockhart–McOwen's exceptional set is the discrete set of indicial
roots ITSELF — here the two points `±c` — and the operator is Fredholm at *every* weight off that
set, however far outside `(-c, c)` the weight sits; crossing a root only shifts the index, by the
multiplicity crossed (`SteklovLean.CylindricalEnd.kerDim_jump` proves that shift in the model).
This matters concretely: the paper's own working weight lies well below `-1`, hence outside the
window `|δ| < 1` of the lowest mode, and it is a perfectly good Fredholm weight.

What `|δ| < c` bounds is the range in which THIS symmetric two-sided kernel `e^{-c|t-s|}` is
integrable against `e^{δ r}`.  Outside it the estimate does not fail; it is this particular
representation of the inverse that fails, and one uses instead a one-sided (Volterra) kernel,
which picks out a different inverse — a different branch, with a different index.  Confusing the
two windows is the standard way to get the Lockhart–McOwen bookkeeping wrong.
-/

open MeasureTheory Set Real
open scoped Topology

noncomputable section

namespace SteklovLean.Indicial

/-! ## 1. The model operator and its indicial roots -/

/-- the model operator of one Fourier mode on a cylindrical end: `L u = -u'' + c² u` -/
def model (c : ℝ) (u : ℝ → ℝ) : ℝ → ℝ := fun t ↦ -(deriv (deriv u) t) + c ^ 2 * u t

theorem hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
  have h : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  simpa [mul_comm] using h.exp

theorem deriv_exp_mul (a : ℝ) :
    deriv (fun s : ℝ ↦ Real.exp (a * s)) = fun t ↦ a * Real.exp (a * t) :=
  funext fun t ↦ (hasDerivAt_exp_mul a t).deriv

theorem deriv_deriv_exp_mul (a : ℝ) :
    deriv (deriv fun s : ℝ ↦ Real.exp (a * s)) = fun t ↦ a ^ 2 * Real.exp (a * t) := by
  rw [deriv_exp_mul]
  funext t
  have h : HasDerivAt (fun s : ℝ ↦ a * Real.exp (a * s)) (a * (a * Real.exp (a * t))) t :=
    (hasDerivAt_exp_mul a t).const_mul a
  rw [h.deriv]
  ring

/-- the model operator, applied to an exponential -/
theorem model_exp (a c t : ℝ) :
    model c (fun s : ℝ ↦ Real.exp (a * s)) t = (c ^ 2 - a ^ 2) * Real.exp (a * t) := by
  rw [model, deriv_deriv_exp_mul]
  ring

/-- **The indicial roots of the model are `±c`.**  An exponential solves the homogeneous model
equation exactly when its exponent is an indicial root. -/
theorem model_exp_eq_zero_iff (a c : ℝ) :
    (∀ t, model c (fun s : ℝ ↦ Real.exp (a * s)) t = 0) ↔ a ^ 2 = c ^ 2 := by
  constructor
  · intro h
    have h0 := h 0
    rw [model_exp] at h0
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    linarith
  · intro h t
    rw [model_exp, h, sub_self, zero_mul]

/-! ## 2. The Green kernel against a weight: convergence exactly between the roots -/

/-- the Green kernel of the model, read against the weight `e^{δ r}`:
`k(r) = e^{-c|r| + δ r}`.  Its integral is what the weighted model estimate costs. -/
def kern (c δ : ℝ) : ℝ → ℝ := fun r ↦ Real.exp (-c * |r| + δ * r)

theorem kern_pos (c δ r : ℝ) : 0 < kern c δ r := Real.exp_pos _

theorem continuous_kern (c δ : ℝ) : Continuous (kern c δ) := by
  unfold kern
  fun_prop

theorem kern_of_nonneg {r : ℝ} (hr : 0 ≤ r) (c δ : ℝ) :
    kern c δ r = Real.exp ((δ - c) * r) := by
  rw [kern, abs_of_nonneg hr]
  ring_nf

theorem kern_of_nonpos {r : ℝ} (hr : r ≤ 0) (c δ : ℝ) :
    kern c δ r = Real.exp ((δ + c) * r) := by
  rw [kern, abs_of_nonpos hr]
  ring_nf

/-- on the right half line the kernel is integrable exactly when `δ < c` -/
theorem integrableOn_kern_Ioi (c δ : ℝ) (h : δ < c) : IntegrableOn (kern c δ) (Ioi 0) := by
  have hlt : δ - c < 0 := by linarith
  refine (integrableOn_exp_mul_Ioi hlt 0).congr_fun ?_ measurableSet_Ioi
  intro r hr
  exact (kern_of_nonneg (le_of_lt hr) c δ).symm

/-- and on the left half line exactly when `-c < δ` -/
theorem integrableOn_kern_Iic (c δ : ℝ) (h : -c < δ) : IntegrableOn (kern c δ) (Iic 0) := by
  have hpos : 0 < δ + c := by linarith
  refine (integrableOn_exp_mul_Iic hpos 0).congr_fun ?_ measurableSet_Iic
  intro r hr
  exact (kern_of_nonpos hr c δ).symm

/-- **The model estimate converges exactly between the indicial roots.** -/
theorem integrable_kern (c δ : ℝ) (h : |δ| < c) : Integrable (kern c δ) := by
  rw [abs_lt] at h
  have h1 : IntegrableOn (kern c δ) (Iic 0) := integrableOn_kern_Iic c δ h.1
  have h2 : IntegrableOn (kern c δ) (Ioi 0) := integrableOn_kern_Ioi c δ h.2
  have := h1.union h2
  rwa [Iic_union_Ioi, integrableOn_univ] at this

/-- at or beyond the right indicial root the kernel is no longer integrable -/
theorem not_integrableOn_kern_Ioi (c δ : ℝ) (h : c ≤ δ) : ¬ IntegrableOn (kern c δ) (Ioi 0) := by
  intro hint
  have hone : IntegrableOn (fun _ : ℝ ↦ (1:ℝ)) (Ioi 0) := by
    refine Integrable.mono' hint (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_one, kern_of_nonneg (le_of_lt hr)]
    have : 0 ≤ (δ - c) * r := mul_nonneg (by linarith) (le_of_lt hr)
    calc (1:ℝ) = Real.exp 0 := by rw [Real.exp_zero]
      _ ≤ Real.exp ((δ - c) * r) := Real.exp_le_exp.2 this
  rw [integrableOn_const_iff] at hone
  rcases hone with h1 | h2
  · simp at h1
  · rw [Real.volume_Ioi] at h2
    exact absurd h2 (by simp)

/-- at or beyond the left indicial root, likewise -/
theorem not_integrableOn_kern_Iic (c δ : ℝ) (h : δ ≤ -c) : ¬ IntegrableOn (kern c δ) (Iic 0) := by
  intro hint
  have hone : IntegrableOn (fun _ : ℝ ↦ (1:ℝ)) (Iic 0) := by
    refine Integrable.mono' hint (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with r hr
    have hr' : r ≤ 0 := hr
    rw [Real.norm_eq_abs, abs_one, kern_of_nonpos hr']
    have : 0 ≤ (δ + c) * r := by nlinarith
    calc (1:ℝ) = Real.exp 0 := by rw [Real.exp_zero]
      _ ≤ Real.exp ((δ + c) * r) := Real.exp_le_exp.2 this
  rw [integrableOn_const_iff] at hone
  rcases hone with h1 | h2
  · simp at h1
  · rw [Real.volume_Iic] at h2
    exact absurd h2 (by simp)

/-- **The dichotomy.**  The weighted Green kernel of the model is integrable exactly for weights
strictly between the indicial roots `±c`.

Read this as a statement about the kernel, not about Fredholmness.  The two roots `±c` bound the
window in which this symmetric kernel is integrable against `e^{δ r}`; Lockhart–McOwen's
exceptional set is the discrete set of roots ITSELF, and off that set the operator remains
Fredholm at every weight, with the index shifted by the multiplicity of the roots crossed
(`SteklovLean.CylindricalEnd.kerDim_jump`).  So what fails beyond a root is this symmetric kernel,
not the estimate. -/
theorem integrable_kern_iff (c δ : ℝ) :
    Integrable (kern c δ) ↔ |δ| < c := by
  refine ⟨fun hint ↦ ?_, integrable_kern c δ⟩
  rw [abs_lt]
  constructor
  · by_contra hcon
    push Not at hcon
    exact not_integrableOn_kern_Iic c δ hcon (hint.integrableOn)
  · by_contra hcon
    push Not at hcon
    exact not_integrableOn_kern_Ioi c δ hcon (hint.integrableOn)

/-! ## 3. The value of the weighted integral, and the model estimate -/

/-- **The cost of the model estimate**: `∫ e^{-c|r| + δ r} dr = 2c/(c² - δ²)`, which blows up
exactly as the weight approaches an indicial root. -/
theorem integral_kern (c δ : ℝ) (h : |δ| < c) :
    ∫ r, kern c δ r = 2 * c / (c ^ 2 - δ ^ 2) := by
  rw [abs_lt] at h
  have hc : 0 < c := lt_of_le_of_lt (abs_nonneg δ) (by rw [abs_lt]; exact ⟨by linarith, by linarith⟩)
  have hlt : δ - c < 0 := by linarith
  have hpos : 0 < δ + c := by linarith
  have hint : Integrable (kern c δ) := integrable_kern c δ (by rw [abs_lt]; exact h)
  have hsplit : (∫ r in Iic (0:ℝ), kern c δ r) + ∫ r in (Iic (0:ℝ))ᶜ, kern c δ r
      = ∫ r, kern c δ r := integral_add_compl measurableSet_Iic hint
  have hIoi : (∫ r in (Iic (0:ℝ))ᶜ, kern c δ r) = 1 / (c - δ) := by
    rw [compl_Iic]
    have hcongr : (∫ r in Ioi (0:ℝ), kern c δ r) = ∫ r in Ioi (0:ℝ), Real.exp ((δ - c) * r) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ ?_)
      exact kern_of_nonneg (le_of_lt hr) c δ
    rw [hcongr, integral_exp_mul_Ioi hlt, mul_zero, Real.exp_zero]
    have hne : δ - c ≠ 0 := by linarith
    have hne' : c - δ ≠ 0 := by linarith
    field_simp
    ring
  have hIic : (∫ r in Iic (0:ℝ), kern c δ r) = 1 / (c + δ) := by
    have hcongr : (∫ r in Iic (0:ℝ), kern c δ r) = ∫ r in Iic (0:ℝ), Real.exp ((δ + c) * r) := by
      refine setIntegral_congr_fun measurableSet_Iic (fun r hr ↦ ?_)
      exact kern_of_nonpos hr c δ
    rw [hcongr, integral_exp_mul_Iic hpos, mul_zero, Real.exp_zero]
    have hne : δ + c ≠ 0 := by linarith
    have hne' : c + δ ≠ 0 := by linarith
    field_simp
    ring
  rw [hIic, hIoi] at hsplit
  rw [← hsplit]
  have hne1 : c - δ ≠ 0 := by linarith
  have hne2 : c + δ ≠ 0 := by linarith
  have hne3 : c ^ 2 - δ ^ 2 ≠ 0 := by
    have : c ^ 2 - δ ^ 2 = (c - δ) * (c + δ) := by ring
    rw [this]
    exact mul_ne_zero hne1 hne2
  field_simp
  ring

/-- the Green operator of the model: convolution with the kernel `e^{-c|t-s|}/(2c)` -/
def green (c : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ (2 * c)⁻¹ * ∫ s, Real.exp (-c * |t - s|) * f s

/-- the integrand of the model estimate, after the substitution `s = t - r` -/
theorem integrand_eq (c δ M t : ℝ) (s : ℝ) :
    Real.exp (-c * |t - s|) * (M * Real.exp (-δ * s))
      = M * Real.exp (-δ * t) * kern c δ (t - s) := by
  have h1 : Real.exp (-c * |t - s|) * (M * Real.exp (-δ * s))
      = M * (Real.exp (-c * |t - s|) * Real.exp (-δ * s)) := by ring
  have h2 : M * Real.exp (-δ * t) * kern c δ (t - s)
      = M * (Real.exp (-δ * t) * Real.exp (-c * |t - s| + δ * (t - s))) := by
    rw [kern]
    ring
  rw [h1, h2, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- **The model estimate.**  A datum decaying like `e^{-δ t}`, with the weight `δ` strictly
between the indicial roots, produces a solution decaying at the same rate, with constant
`1/(c² - δ²)` — the constant of `integral_kern`, blowing up at the roots. -/
theorem abs_green_le {c δ M : ℝ} (h : |δ| < c) {f : ℝ → ℝ} (hf : Continuous f)
    (hM : ∀ s, |f s| ≤ M * Real.exp (-δ * s)) (t : ℝ) :
    |green c f t| ≤ M / (c ^ 2 - δ ^ 2) * Real.exp (-δ * t) := by
  have habs := abs_lt.1 h
  have hc : 0 < c := lt_of_le_of_lt (abs_nonneg δ) h
  have hM0 : 0 ≤ M := by
    have h0 := hM 0
    have h1 : (0:ℝ) ≤ |f 0| := abs_nonneg _
    have h2 : Real.exp (-δ * 0) = 1 := by simp
    rw [h2, mul_one] at h0
    linarith
  have hkern : Integrable (kern c δ) := integrable_kern c δ h
  -- the dominating function is integrable, by the substitution `s ↦ t - s`
  have hdom : Integrable (fun s ↦ M * Real.exp (-δ * t) * kern c δ (t - s)) :=
    (hkern.comp_sub_left t).const_mul _
  have hbound : ∀ s, ‖Real.exp (-c * |t - s|) * f s‖
      ≤ M * Real.exp (-δ * t) * kern c δ (t - s) := by
    intro s
    rw [← integrand_eq c δ M t s, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hM s) (le_of_lt (Real.exp_pos _))
  have hintegrand : Integrable (fun s ↦ Real.exp (-c * |t - s|) * f s) := by
    refine Integrable.mono' hdom ?_ (Filter.Eventually.of_forall hbound)
    have h1 : Continuous (fun s ↦ Real.exp (-c * |t - s|)) := by fun_prop
    exact (h1.mul hf).aestronglyMeasurable
  -- now the estimate
  have hmain : |∫ s, Real.exp (-c * |t - s|) * f s| ≤ M * Real.exp (-δ * t) * (2 * c / (c ^ 2 - δ ^ 2)) := by
    calc |∫ s, Real.exp (-c * |t - s|) * f s|
        ≤ ∫ s, ‖Real.exp (-c * |t - s|) * f s‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun s ↦ Real.exp (-c * |t - s|) * f s)
      _ ≤ ∫ s, M * Real.exp (-δ * t) * kern c δ (t - s) :=
          integral_mono hintegrand.norm hdom hbound
      _ = M * Real.exp (-δ * t) * ∫ s, kern c δ (t - s) := by
          rw [integral_const_mul]
      _ = M * Real.exp (-δ * t) * ∫ r, kern c δ r := by
          rw [integral_sub_left_eq_self (fun r ↦ kern c δ r) volume t]
      _ = M * Real.exp (-δ * t) * (2 * c / (c ^ 2 - δ ^ 2)) := by
          rw [integral_kern c δ h]
  have hcsq : 0 < c ^ 2 - δ ^ 2 := by nlinarith [abs_nonneg δ, sq_abs δ]
  rw [green, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2 * c)⁻¹)]
  calc (2 * c)⁻¹ * |∫ s, Real.exp (-c * |t - s|) * f s|
      ≤ (2 * c)⁻¹ * (M * Real.exp (-δ * t) * (2 * c / (c ^ 2 - δ ^ 2))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = M / (c ^ 2 - δ ^ 2) * Real.exp (-δ * t) := by
        field_simp

end SteklovLean.Indicial

section AxiomCheck
/-- info: 'SteklovLean.Indicial.model_exp_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Indicial.model_exp_eq_zero_iff
/-- info: 'SteklovLean.Indicial.integrable_kern_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Indicial.integrable_kern_iff
/-- info: 'SteklovLean.Indicial.integral_kern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Indicial.integral_kern
/-- info: 'SteklovLean.Indicial.abs_green_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Indicial.abs_green_le
end AxiomCheck
