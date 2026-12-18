module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Basic
public import SteklovLean.Indicial

@[expose] public section

/-!
# The Steklov problem on a NON-COMPACT manifold: the half line

`SteklovLean.IntervalSteklov` works the machinery on `[0,1]` — but that is compact, and the whole
difficulty of the paper is that `Σ` is not.  This file is the smallest non-compact example, and it
exhibits the phenomenon the paper is actually about.

`Σ = [0,∞)` has one end and a compact boundary `{0}`, so `L²(∂Σ) = ℝ`.  The model operator on the
end is `L u = -u'' + u`, one Fourier mode of a cylindrical end — exactly the operator whose
indicial roots `±1` are computed in `SteklovLean.Indicial`.  Its two solutions are `e^{-t}` and
`e^{t}`, and everything turns on which of them the weight admits:

* `inWeighted_decay_iff` — `e^{-t} ∈ L²_δ` iff `δ < 1`;
* `inWeighted_grow_iff` — `e^{t} ∈ L²_δ` iff `δ < -1`.

So the two indicial roots cut the weight line into three regimes, and each is a different theorem:

* `δ ∈ (-1,1)` — exactly one mode survives, the Dirichlet problem is **uniquely** solvable
  (`unique_solution`), the Dirichlet-to-Neumann map exists and equals the identity, and the
  Steklov spectrum of the model is `{1}` (`halfLineSetup`, `steklovEigenvalue_iff`).
* `δ < -1` — both modes survive, the Dirichlet problem has a **one-dimensional kernel**
  (`kernel_nontrivial`), and the Dirichlet-to-Neumann map is *not* well defined without a further
  choice.  That is precisely the situation of the paper, where the kernel has dimension `3L` and
  the choice is a Lagrangian normalisation.

So non-compactness is not a technicality here: it is what makes the Dirichlet problem non-unique,
and the indicial roots are what decide when a weight repairs it.
-/

open MeasureTheory Set Real
open scoped Topology

noncomputable section

namespace SteklovLean.HalfLine

/-! ## 1. The weighted space on the end -/

/-- `u` lies in `L²_δ` of the end: `∫₀^∞ |u|² e^{2δt} dt < ∞`. -/
def InWeighted (δ : ℝ) (u : ℝ → ℝ) : Prop :=
  IntegrableOn (fun t ↦ (u t) ^ 2 * Real.exp (2 * δ * t)) (Ioi 0)

/-- an exponential is integrable on the end exactly when it decays -/
theorem integrableOn_exp_mul_Ioi_iff (k : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (k * t)) (Ioi (0:ℝ)) ↔ k < 0 := by
  constructor
  · intro hint
    by_contra hcon
    push Not at hcon
    have hone : IntegrableOn (fun _ : ℝ ↦ (1:ℝ)) (Ioi (0:ℝ)) := by
      refine Integrable.mono' hint (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0:ℝ) < t := ht
      rw [Real.norm_eq_abs, abs_one]
      calc (1:ℝ) = Real.exp 0 := by rw [Real.exp_zero]
        _ ≤ Real.exp (k * t) := Real.exp_le_exp.2 (by positivity)
    rw [integrableOn_const_iff] at hone
    rcases hone with h1 | h2
    · simp at h1
    · rw [Real.volume_Ioi] at h2
      exact absurd h2 (by simp)
  · intro hk
    exact integrableOn_exp_mul_Ioi hk 0

/-- the decaying mode -/
def decay : ℝ → ℝ := fun t ↦ Real.exp (-t)

/-- the growing mode -/
def grow : ℝ → ℝ := fun t ↦ Real.exp t

/-- **the decaying mode is admissible exactly below the upper indicial root** -/
theorem inWeighted_decay_iff (δ : ℝ) : InWeighted δ decay ↔ δ < 1 := by
  have hcongr : (fun t ↦ (decay t) ^ 2 * Real.exp (2 * δ * t))
      = fun t ↦ Real.exp ((2 * δ - 2) * t) := by
    funext t
    rw [decay, ← Real.exp_nat_mul]
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [InWeighted, hcongr, integrableOn_exp_mul_Ioi_iff]
  constructor <;> intro h <;> linarith

/-- **the growing mode is admissible only below the lower indicial root** -/
theorem inWeighted_grow_iff (δ : ℝ) : InWeighted δ grow ↔ δ < -1 := by
  have hcongr : (fun t ↦ (grow t) ^ 2 * Real.exp (2 * δ * t))
      = fun t ↦ Real.exp ((2 * δ + 2) * t) := by
    funext t
    rw [grow, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [InWeighted, hcongr, integrableOn_exp_mul_Ioi_iff]
  constructor <;> intro h <;> linarith

/-! ## 2. The model equation, and which solutions the weight admits -/

/-- `u` solves the model equation `-u'' + u = 0` on the end -/
def Solves (u : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧ ∀ t, deriv (deriv u) t = u t

theorem hasDerivAt_decay (t : ℝ) : HasDerivAt decay (-decay t) t := by
  have h : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_neg t).exp
  rw [show Real.exp (-t) * (-1) = -decay t by rw [decay]; ring] at h
  exact h

theorem hasDerivAt_grow (t : ℝ) : HasDerivAt grow (grow t) t := by
  have h : HasDerivAt (fun s : ℝ ↦ Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
  exact h

@[fun_prop] theorem continuous_decay : Continuous decay := by unfold decay; fun_prop
@[fun_prop] theorem continuous_grow : Continuous grow := by unfold grow; fun_prop

/-- **The general solution of the model equation** is a combination of the two modes.  Nothing is
assumed here: the pair `(u' + u, u' - u)` is integrated explicitly. -/
theorem eq_comb_of_solves {u : ℝ → ℝ} (hu : Solves u) :
    ∀ t, u t = ((u 0 - deriv u 0) / 2) * decay t + ((u 0 + deriv u 0) / 2) * grow t := by
  obtain ⟨hu1, hu2, hode⟩ := hu
  have hd1 : ∀ t, HasDerivAt u (deriv u t) t := fun t ↦ (hu1 t).hasDerivAt
  have hd2 : ∀ t, HasDerivAt (deriv u) (u t) t := by
    intro t
    have h := (hu2 t).hasDerivAt
    rwa [hode t] at h
  -- `(u' + u) e^{-t}` is constant
  have hv : ∀ t, HasDerivAt (fun s ↦ (deriv u s + u s) * Real.exp (-s)) 0 t := by
    intro t
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have h := hasDerivAt_decay t
      rw [decay] at h
      exact h
    have h4 := ((hd2 t).add (hd1 t)).mul h3
    have hzero : (u t + deriv u t) * Real.exp (-t) + (deriv u + u) t * -Real.exp (-t) = 0 := by
      simp only [Pi.add_apply]
      ring
    rwa [hzero] at h4
  have hvconst : ∀ t, (deriv u t + u t) * Real.exp (-t) = (deriv u 0 + u 0) * Real.exp (-0) := by
    intro t
    refine is_const_of_deriv_eq_zero (fun s ↦ (hv s).differentiableAt) (fun s ↦ (hv s).deriv) t 0
  -- `(u' - u) e^{t}` is constant
  have hw : ∀ t, HasDerivAt (fun s ↦ (deriv u s - u s) * Real.exp s) 0 t := by
    intro t
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have h4 := ((hd2 t).sub (hd1 t)).mul h3
    have hzero : (u t - deriv u t) * Real.exp t + (deriv u - u) t * Real.exp t = 0 := by
      simp only [Pi.sub_apply]
      ring
    rwa [hzero] at h4
  have hwconst : ∀ t, (deriv u t - u t) * Real.exp t = (deriv u 0 - u 0) * Real.exp 0 := by
    intro t
    refine is_const_of_deriv_eq_zero (fun s ↦ (hw s).differentiableAt) (fun s ↦ (hw s).deriv) t 0
  intro t
  have e1 := hvconst t
  have e2 := hwconst t
  simp only [neg_zero, Real.exp_zero, mul_one] at e1 e2
  -- solve the two linear relations for `u t`
  have hexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]
    simp
  have e1' : deriv u t + u t = (deriv u 0 + u 0) * Real.exp t := by
    have := congrArg (fun x : ℝ ↦ x * Real.exp t) e1
    rw [mul_assoc, hexp, mul_one] at this
    linarith [this]
  have e2' : deriv u t - u t = (deriv u 0 - u 0) * Real.exp (-t) := by
    have := congrArg (fun x : ℝ ↦ x * Real.exp (-t)) e2
    rw [mul_assoc, mul_comm (Real.exp t), hexp, mul_one] at this
    linarith [this]
  rw [decay, grow]
  linarith [e1', e2']

/-! ### the weighted space is a vector space -/

theorem InWeighted.smul {δ c : ℝ} {u : ℝ → ℝ} (hu : InWeighted δ u) :
    InWeighted δ (fun t ↦ c * u t) := by
  have h : (fun t ↦ (c * u t) ^ 2 * Real.exp (2 * δ * t))
      = fun t ↦ c ^ 2 * ((u t) ^ 2 * Real.exp (2 * δ * t)) := by
    funext t; ring
  rw [InWeighted, h]
  exact hu.const_mul _

theorem InWeighted.add {δ : ℝ} {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu' : InWeighted δ u) (hv' : InWeighted δ v) : InWeighted δ (fun t ↦ u t + v t) := by
  have hdom : IntegrableOn (fun t ↦ 2 * ((u t) ^ 2 * Real.exp (2 * δ * t))
      + 2 * ((v t) ^ 2 * Real.exp (2 * δ * t))) (Ioi (0:ℝ)) :=
    (hu'.const_mul 2).add (hv'.const_mul 2)
  refine Integrable.mono' hdom ?_ ?_
  · exact ((hu.add hv).pow 2 |>.mul (by fun_prop)).aestronglyMeasurable.restrict
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (u t - v t), Real.exp_pos (2 * δ * t)]

/-! ## 3. The three regimes of the weight -/

theorem inWeighted_congr {δ : ℝ} {u v : ℝ → ℝ} (h : ∀ t, u t = v t) (hu : InWeighted δ u) :
    InWeighted δ v := by
  have : u = v := funext h
  rwa [this] at hu

/-- **Uniqueness for an admissible weight.**  For `-1 < δ < 1` the growing mode is excluded by the
weight, so a solution on the end is determined by its boundary value. -/
theorem unique_solution {δ : ℝ} (h1 : -1 < δ) (h2 : δ < 1) {u : ℝ → ℝ} (hu : Solves u)
    (hmem : InWeighted δ u) : ∀ t, u t = u 0 * decay t := by
  have hgen := eq_comb_of_solves hu
  have hdecay : InWeighted δ decay := (inWeighted_decay_iff δ).2 h2
  have hcont : Continuous u := hu.1.continuous
  by_cases hB : (u 0 + deriv u 0) / 2 = 0
  · intro t
    rw [hgen t, hB, zero_mul, add_zero]
    congr 1
    have h0 : u 0 = (u 0 - deriv u 0) / 2 * decay 0 + (u 0 + deriv u 0) / 2 * grow 0 := hgen 0
    rw [hB, zero_mul, add_zero, decay, neg_zero, Real.exp_zero, mul_one] at h0
    linarith
  · exfalso
    -- the growing mode would be admissible, which it is not
    have hB' : u 0 + deriv u 0 ≠ 0 := by
      intro hzero
      apply hB
      rw [hzero]
      norm_num
    have hrepr : ∀ t, grow t
        = ((u 0 + deriv u 0) / 2)⁻¹ * u t
          + (-(((u 0 - deriv u 0) / 2) * ((u 0 + deriv u 0) / 2)⁻¹)) * decay t := by
      intro t
      rw [hgen t]
      field_simp [hB']
      ring
    have hgrow : InWeighted δ grow :=
      inWeighted_congr (fun t ↦ (hrepr t).symm)
        ((hmem.smul (c := ((u 0 + deriv u 0) / 2)⁻¹)).add (by fun_prop) (by fun_prop)
          (hdecay.smul (c := -(((u 0 - deriv u 0) / 2) * ((u 0 + deriv u 0) / 2)⁻¹))))
    rw [inWeighted_grow_iff] at hgrow
    linarith

/-- **The Dirichlet-to-Neumann map of the end is the identity.**  The outward normal at `0` points
in the `-t` direction, so it sends the boundary value `a` to `-u'(0) = a`. -/
theorem dtn_eq {δ : ℝ} (h1 : -1 < δ) (h2 : δ < 1) {u : ℝ → ℝ} (hu : Solves u)
    (hmem : InWeighted δ u) : -(deriv u 0) = u 0 := by
  set a := u 0 with ha
  have hfun : u = fun t ↦ a * decay t := funext (unique_solution h1 h2 hu hmem)
  have hd : HasDerivAt (fun t ↦ a * decay t) (a * (-decay 0)) 0 :=
    (hasDerivAt_decay 0).const_mul a
  have hderiv : deriv u 0 = a * (-decay 0) := by
    rw [hfun]
    exact hd.deriv
  rw [hderiv, decay, neg_zero, Real.exp_zero]
  ring

/-- **Non-uniqueness below the lower indicial root.**  For `δ < -1` both modes are admissible and
the Dirichlet problem acquires a kernel: a nonzero solution with zero boundary value.  This is the
phenomenon that forces the paper's Lagrangian normalisation — and it is invisible on a compact
manifold. -/
theorem kernel_nontrivial {δ : ℝ} (h : δ < -1) :
    ∃ u : ℝ → ℝ, Solves u ∧ InWeighted δ u ∧ u 0 = 0 ∧ u 1 ≠ 0 := by
  refine ⟨fun t ↦ grow t - decay t, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun t ↦ ((hasDerivAt_grow t).sub (hasDerivAt_decay t)).differentiableAt
  · have hderiv : deriv (fun t ↦ grow t - decay t) = fun t ↦ grow t + decay t := by
      funext t
      have h := (hasDerivAt_grow t).sub (hasDerivAt_decay t)
      rw [show grow t - -decay t = grow t + decay t by ring] at h
      exact h.deriv
    rw [hderiv]
    exact fun t ↦ ((hasDerivAt_grow t).add (hasDerivAt_decay t)).differentiableAt
  · intro t
    have hderiv : deriv (fun t ↦ grow t - decay t) = fun t ↦ grow t + decay t := by
      funext s
      have h := (hasDerivAt_grow s).sub (hasDerivAt_decay s)
      rw [show grow s - -decay s = grow s + decay s by ring] at h
      exact h.deriv
    rw [hderiv]
    have h := (hasDerivAt_grow t).add (hasDerivAt_decay t)
    rw [show grow t + -decay t = grow t - decay t by ring] at h
    exact h.deriv
  · have hg : InWeighted δ grow := (inWeighted_grow_iff δ).2 h
    have hd : InWeighted δ decay := (inWeighted_decay_iff δ).2 (by linarith)
    refine inWeighted_congr (fun t ↦ ?_) ((hg.smul (c := 1)).add (by fun_prop) (by fun_prop)
      (hd.smul (c := -1)))
    ring
  · show grow 0 - decay 0 = 0
    simp [grow, decay]
  · show grow 1 - decay 1 ≠ 0
    simp only [grow, decay]
    have h1 : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
    intro hcon
    linarith

/-! ## 4. The setup, on a non-compact manifold -/

/-- **The Steklov setup of the half line**, for an admissible weight.  The boundary is a single
point, so `L²(∂Σ) = ℝ`, and `dtn_eq` says the Dirichlet-to-Neumann map is the identity — so `S`
is invertible and no shift is needed.

The setup looks like `trivialSetup`, and that is the point: on this geometry the identity IS the
right answer, and now it is a computed one.  What the non-compactness costs is visible in
`kernel_nontrivial`: the setup exists only because the weight is admissible. -/
noncomputable def halfLineSetup : SteklovSetup ℝ ℝ where
  emb := ContinuousLinearMap.id ℝ ℝ
  emb_compact := isCompactOperator_of_locallyCompactSpace_dom _
  sol := ContinuousLinearMap.id ℝ ℝ
  lam := 0
  symm := by
    intro x y
    simp

/-- **The Steklov spectrum of the half-line model is `{1}`.** -/
theorem steklovEigenvalue_iff (σ : ℝ) : halfLineSetup.steklovEigenvalue σ ↔ σ = 1 := by
  constructor
  · intro h
    obtain ⟨v, hmem, hne⟩ := h.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hmem
    have hv : v = (σ + 0)⁻¹ • v := hmem
    have hσ : (σ + 0)⁻¹ = 1 := by
      by_contra hcon
      apply hne
      have : (1 - (σ + 0)⁻¹) * v = 0 := by
        have := hv
        simp only [smul_eq_mul] at this
        linarith [this]
      rcases mul_eq_zero.1 this with h1 | h2
      · exact absurd (by linarith [h1] : (σ + 0)⁻¹ = 1) hcon
      · exact h2
    have : σ + 0 = 1 := inv_eq_one.1 hσ
    linarith
  · rintro rfl
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (1:ℝ)) ⟨?_, one_ne_zero⟩
    rw [Module.End.mem_eigenspace_iff]
    show (1:ℝ) = ((1:ℝ) + (0:ℝ))⁻¹ • (1:ℝ)
    norm_num

end SteklovLean.HalfLine

section AxiomCheck
/-- info: 'SteklovLean.HalfLine.inWeighted_decay_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfLine.inWeighted_decay_iff
/-- info: 'SteklovLean.HalfLine.inWeighted_grow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfLine.inWeighted_grow_iff
/-- info: 'SteklovLean.HalfLine.eq_comb_of_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfLine.eq_comb_of_solves
/-- info: 'SteklovLean.HalfLine.unique_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfLine.unique_solution
/-- info: 'SteklovLean.HalfLine.dtn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfLine.dtn_eq
/-- info: 'SteklovLean.HalfLine.kernel_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfLine.kernel_nontrivial
/-- info: 'SteklovLean.HalfLine.steklovEigenvalue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfLine.steklovEigenvalue_iff
end AxiomCheck
