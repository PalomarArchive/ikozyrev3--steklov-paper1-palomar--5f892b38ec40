module

public import SteklovLean.FraserSargentBoundaryRoot
public import SteklovLean.IntrinsicRegularEndDefinition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # All mixed derivative bounds for the literal Fraser–Sargent metric error

The exact exponential error from the parametrization satisfies the actual
analytic regular-end predicate, with one decay rate for every derivative.
-/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace SteklovLean.FraserSargentMetricDecay
open FraserSargentParametrization PolarTailDerivatives IntrinsicRegularEndDefinition

/-- Every time derivative, including order zero, of the actual error. -/
theorem iteratedDeriv_metricRelativeError (k l t : ℝ) (n : ℕ) :
    iteratedDeriv n (metricRelativeError k l) t =
      (-2*(k-l))^n * Real.exp (-2*(k-l)*t) +
      (-2*(k+l))^n * Real.exp (-2*(k+l)*t) +
      (-4*k)^n * Real.exp (-4*k*t) := by
  unfold metricRelativeError
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_exp_const_mul]

/-- Angular differentiation is literal differentiation of a constant,
so all positive angular orders vanish. -/
theorem mixedPartial_metricRelativeError (k l t θ : ℝ) (n m : ℕ) :
    mixedPartial (fun t _ ↦ metricRelativeError k l t) n m t θ =
      if m = 0 then iteratedDeriv n (metricRelativeError k l) t else 0 := by
  unfold mixedPartial
  by_cases hm : m = 0
  · simp [hm]
  · simp [iteratedDeriv_const, hm]

def derivativeBound (k l : ℝ) (n : ℕ) : ℝ :=
  |(-2*(k-l))|^n + |(-2*(k+l))|^n + |(-4*k)|^n

theorem derivativeBound_nonneg (k l : ℝ) (n : ℕ) : 0 ≤ derivativeBound k l n := by
  unfold derivativeBound
  positivity

/-- Explicit constants bound all actual time derivatives at the same
exponential rate, uniformly on the entire nonnegative tail. -/
theorem iteratedDeriv_metricRelativeError_bound (k l t : ℝ) (n : ℕ)
    (hkl : l < k) (hl : 0 ≤ l) (ht : 0 ≤ t) :
    |iteratedDeriv n (metricRelativeError k l) t| ≤
      derivativeBound k l n * Real.exp (-2*(k-l)*t) := by
  rw [iteratedDeriv_metricRelativeError]
  have h2 : Real.exp (-2*(k+l)*t) ≤ Real.exp (-2*(k-l)*t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : Real.exp (-4*k*t) ≤ Real.exp (-2*(k-l)*t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc
    _ ≤ |(-2*(k-l))^n * Real.exp (-2*(k-l)*t)| +
        |(-2*(k+l))^n * Real.exp (-2*(k+l)*t)| +
        |(-4*k)^n * Real.exp (-4*k*t)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |(-2*(k-l))|^n * Real.exp (-2*(k-l)*t) +
        |(-2*(k+l))|^n * Real.exp (-2*(k+l)*t) +
        |(-4*k)|^n * Real.exp (-4*k*t) := by
      simp only [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    _ ≤ derivativeBound k l n * Real.exp (-2*(k-l)*t) := by
      have hb := mul_le_mul_of_nonneg_left h2 (pow_nonneg (abs_nonneg (-2*(k+l))) n)
      have hd := mul_le_mul_of_nonneg_left h3 (pow_nonneg (abs_nonneg (-4*k)) n)
      unfold derivativeBound
      nlinarith

/-- The exact analytic hypothesis in the intrinsic regular-end definition
is constructed from the explicit metric error, not supplied. -/
theorem derivativeControlledExponentialDecay (k l t₀ : ℝ)
    (hkl : l < k) (hl : 0 ≤ l) (ht₀ : 0 ≤ t₀) :
    DerivativeControlledExponentialDecay t₀ (2*(k-l))
      (fun t _ ↦ metricRelativeError k l t) := by
  refine ⟨by linarith, ?_, ?_⟩
  · have hsmooth : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ metricRelativeError k l q.1) := by
      unfold metricRelativeError
      fun_prop
    exact hsmooth.contDiffOn
  · intro n m
    refine ⟨derivativeBound k l n, derivativeBound_nonneg k l n, ?_⟩
    intro t ht θ
    rw [mixedPartial_metricRelativeError]
    by_cases hm : m = 0
    · simp only [hm, ite_true]
      simpa only [neg_mul] using
        iteratedDeriv_metricRelativeError_bound k l t n hkl hl (ht₀.trans ht.le)
    · simp only [hm, ite_false, abs_zero]
      exact mul_nonneg (derivativeBound_nonneg k l n) (Real.exp_pos _).le

/-- Exact metric normal form together with all-order regular-end error control.
The leading coefficient is positive for every nonzero actual scale. -/
theorem metric_normal_form_with_decay (k l s t₀ : ℝ)
    (hkl : l < k) (hl : 0 < l) (hs : s ≠ 0) (ht₀ : 0 ≤ t₀) :
    0 < (s*k*l)^2/4 ∧
      (∀ t : ℝ, metricFactor k l s t =
        (s*k*l)^2/4 * Real.exp (2*k*t) * (1 + metricRelativeError k l t)) ∧
      DerivativeControlledExponentialDecay t₀ (2*(k-l))
        (fun t _ ↦ metricRelativeError k l t) := by
  have hk : 0 < k := hl.trans hkl
  refine ⟨?_, fun t ↦ metricFactor_exponential k l s t,
    derivativeControlledExponentialDecay k l t₀ hkl hl.le ht₀⟩
  exact div_pos (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hs hk.ne') hl.ne'))
    (by norm_num)

/-- The normalized article parametrization admits a constructed positive
boundary height and a positive leading metric coefficient with full decay.
Neither the root nor an analytic regularity hypothesis is supplied. -/
theorem exists_normalized_metric_with_decay (k l : ℝ)
    (hkl : l < k) (hl : 0 < l) :
    ∃ T : ℝ, 0 < T ∧ k * Real.tanh (l*T) * Real.tanh (k*T) = l ∧
      0 < (boundaryScale k l T*k*l)^2/4 ∧
      (∀ t : ℝ, metricFactor k l (boundaryScale k l T) t =
        (boundaryScale k l T*k*l)^2/4 * Real.exp (2*k*t) *
          (1 + metricRelativeError k l t)) ∧
      DerivativeControlledExponentialDecay T (2*(k-l))
        (fun t _ ↦ metricRelativeError k l t) := by
  obtain ⟨T, ⟨hT, hroot⟩, _⟩ :=
    FraserSargentBoundaryRoot.existsUnique_positive_boundary_root k l hkl hl
  obtain ⟨hc, hmetric, hdecay⟩ := metric_normal_form_with_decay k l
    (boundaryScale k l T) T hkl hl (boundaryScale_pos k l T hl.ne').ne' hT.le
  exact ⟨T, hT, hroot, hc, hmetric, hdecay⟩

end SteklovLean.FraserSargentMetricDecay

/-- info: 'SteklovLean.FraserSargentMetricDecay.iteratedDeriv_metricRelativeError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentMetricDecay.iteratedDeriv_metricRelativeError

/-- info: 'SteklovLean.FraserSargentMetricDecay.mixedPartial_metricRelativeError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentMetricDecay.mixedPartial_metricRelativeError

/-- info: 'SteklovLean.FraserSargentMetricDecay.derivativeBound_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentMetricDecay.derivativeBound_nonneg

/-- info: 'SteklovLean.FraserSargentMetricDecay.iteratedDeriv_metricRelativeError_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentMetricDecay.iteratedDeriv_metricRelativeError_bound

/-- info: 'SteklovLean.FraserSargentMetricDecay.derivativeControlledExponentialDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentMetricDecay.derivativeControlledExponentialDecay

/-- info: 'SteklovLean.FraserSargentMetricDecay.metric_normal_form_with_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentMetricDecay.metric_normal_form_with_decay

/-- info: 'SteklovLean.FraserSargentMetricDecay.exists_normalized_metric_with_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentMetricDecay.exists_normalized_metric_with_decay
