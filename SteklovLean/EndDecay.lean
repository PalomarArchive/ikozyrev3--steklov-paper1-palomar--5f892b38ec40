module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CircleFourierL2
public import SteklovLean.CylindricalEnd
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

/-!
# When the asymptotic data vanishes, the mode decays — on the MODEL cylindrical end

**Scope, stated before any result.**  Everything below is proved on the *flat model* end
`[0,∞) × N`, one angular mode at a time: the equation is the ordinary differential equation
`-u'' + λ_k u = 0` that separation of variables produces from the flat Laplacian `∂_t² + Δ_N`.
The paper's surface `Σ` carries a genuine metric, and the passage from `Σ` to this model is the
conformal structure of a regular end (paper, Lemma `lem:conformal_end`, and Definition
`def:intrinsic_end` at :890--900).  That passage is **not** formalized here and cannot be with the
present Mathlib: there is no Laplace–Beltrami operator and no Sobolev space on a manifold.  So
every theorem below is a theorem about the model, and the geometric input it would need on `Σ` is
exactly the conformal normal form of the end.

Also **not** formalized: that the mode functions of a genuine solution are what §6 and §10 sum.
Those sections are statements about an *arbitrary* family of one-mode solutions, with an explicit
summability hypothesis, paired against numbers `e k` with `|e k| ≤ 1` (the values at one point of
the cross-section eigenfunctions, were they sup-bounded by `1`).  The square-summability of the
real multiplicity-two tail is now derived from an actual unweighted `L²` circle slice; the link
between those coefficients and a family of harmonic modes, and between that family and a solution
on the geometric end, is still assumed, not proved.

## What the paper says, and which coefficients are the data

On the catenoidal end (:341--357, Lemma `lem:harmonic`) a harmonic `u ∈ W^{2,2}_δ` with
`δ ∈ (-3,-2)` expands as
`u = a₀ + b₀ log r + (a₁ cos φ + ã₁ sin φ) r + (c₁ cos φ + c̃₁ sin φ) r^{-1} + O(r^{-2})`,
and the *full asymptotic data* is `q(u) = [u] ∈ 𝓗^ad_j / 𝓗^{-2}_j` (:1140--1150) — exactly those
six numbers; the `O(r^{-2})` remainder is free.  In the cylindrical variable `t = log r`, i.e.
`r = e^t`:

* mode `n = 0`, indicial root `0` (double): the two solutions are `1` and `t`, that is `1` and
  `log r`, the paper's `a₀` and `b₀`.  Neither is `O(r^{-2})`, so BOTH coefficients are data
  (`eq_affine`, `eq_zero_of_affine_data_zero`).
* mode `n = 1`, root `1`: the solutions are `e^{t} = r` and `e^{-t} = r^{-1}`, the paper's
  `a₁, ã₁` and `c₁, c̃₁`.  Neither is `O(r^{-2})`, so BOTH coefficients are data
  (`eq_zero_of_dataZero_of_lt`).
* mode `n ≥ 2`, root `n ≥ 2`: `e^{nt} = r^{n}` is data — and the weight kills it anyway, by
  `CylindricalEnd.CrossSection.inWeighted_growMode_iff` at the cylindrical weight `δ+1 ∈ (-2,-1)`
  — while `e^{-nt} = r^{-n}` IS `O(r^{-2})` and is genuinely FREE (`exists_free_decaying`).

`DataZero thr c u` states that dichotomy once, with the threshold `thr` a parameter: the growing
coefficient vanishes, and the decaying one vanishes exactly on the modes whose root lies below the
threshold.  At `thr = 2` it is the paper's `q(u) = 0`.

## The results

* `decay_of_data_zero` — `|u t| ≤ |u 0| * e^{-thr·t}` for `t ≥ 0`, with that explicit constant.
  At `thr = 2` and `r = e^t` this is `u = O(r^{-2})`.
* `abs_deriv_le_of_data_zero` — `|u' t| ≤ c * |u 0| * e^{-thr·t}`: the SAME exponential rate in
  `t`.  The paper's extra power of `r` is not a better exponent in `t`; it comes from the metric.
  On the end `g = λ(dt² + dθ²)` with `λ = c₀e^{2t}(1 + O(e^{-εt}))`, the metric gradient of a
  `θ`-independent function is `λ^{-1/2}|u'| ≍ e^{-t}|u'|`, and that is the extra `r^{-1}`:
  `eventually_abs_grad_le_of_data_zero_of_conformal_asymptotic` derives that comparison from an
  explicit `O(e^{-εt})` residual. Constructing the conformal factorization and residual from a
  geometric end is still not carried.
* `cutTerm_eq` — on the model end the cut term is conformally invariant: the `√λ` of the length of
  the cut cancels the `λ^{-1/2}` of the gradient exactly, leaving `2π|h||∂_t h|`.  So the decay of
  the cut term comes entirely from the solution, not at all from the geometry.
* `cutTerm_le_of_data_zero`, `tendsto_cutTerm_of_data_zero` — the arithmetic that the exhaustion
  argument needs: at `thr = 2` the cut term of one mode is at most
  `2π * (√λ_k * u(0)²) * r^{-4}`, and it tends to `0`.

## What is reused, and what is new

Reused from `SteklovLean.CylindricalEnd`: the structure `CrossSection` and its `root`, the model
predicate `CrossSection.Solves`, and — the one real input — `CrossSection.two_mul_eq_comb`, the
division-free integration of the mode equation.  All of §1 is read off from that single lemma.
Reused from `SteklovLean.Indicial`: `hasDerivAt_exp_mul`, `deriv_exp_mul`.

Not reused, deliberately: `CrossSection.unique_solution` (and its half-line ancestor
`HalfLine.unique_solution`) already forces the growing coefficient to vanish, but it does so from
membership in the weighted space and only in the window `-c < δ < c`.  That covers the high modes
and says nothing about the low ones, where the growing coefficient is the paper's data `a₀, b₀,
a₁, ã₁`.  `DataZero` assumes the vanishing instead, so the argument runs at every mode.
-/

open MeasureTheory Set Real Filter
open scoped Topology

noncomputable section

namespace SteklovLean.EndDecay

open SteklovLean.CylindricalEnd
open SteklovLean.CylindricalEnd.CrossSection (Solves two_mul_eq_comb)

/-! ## 1. The two coefficients of a mode with a simple indicial root

For `c > 0` the model equation `-u'' + c²u = 0` on the mode has the two solutions `e^{±ct}`, and
a solution is determined by the pair of coefficients.  Both are read off from `u 0` and `u' 0`;
the formulas divide by `2c`, so they are JUNK at the double root `c = 0`, which §2 treats
separately. -/

/-- the coefficient of the growing exponential `e^{ct}` in a solution of `-u'' + c²u = 0`.
Meaningful only for `c ≠ 0`: at `c = 0` the formula divides by zero and Lean returns `0`. -/
def growCoeff (c : ℝ) (u : ℝ → ℝ) : ℝ := (deriv u 0 + c * u 0) / (2 * c)

/-- the coefficient of the decaying exponential `e^{-ct}`.  Same caveat at `c = 0`. -/
def decayCoeff (c : ℝ) (u : ℝ → ℝ) : ℝ := (c * u 0 - deriv u 0) / (2 * c)

/-- **The general solution on a mode with a simple root.**  This is `two_mul_eq_comb` of
`SteklovLean.CylindricalEnd` divided by `2c`; nothing new is assumed. -/
theorem eq_comb {c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u) (t : ℝ) :
    u t = growCoeff c u * Real.exp (c * t) + decayCoeff c u * Real.exp (-c * t) := by
  have h := two_mul_eq_comb hu t
  have hne : (2 : ℝ) * c ≠ 0 := ne_of_gt (by linarith)
  rw [growCoeff, decayCoeff, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
  linear_combination h

/-- the derivative of an explicit combination of the two exponentials -/
theorem hasDerivAt_comb (A B c t : ℝ) :
    HasDerivAt (fun s ↦ A * Real.exp (c * s) + B * Real.exp (-c * s))
      (c * A * Real.exp (c * t) - c * B * Real.exp (-c * t)) t := by
  have h1 := (Indicial.hasDerivAt_exp_mul c t).const_mul A
  have h2 := (Indicial.hasDerivAt_exp_mul (-c) t).const_mul B
  refine (h1.add h2).congr_deriv ?_
  ring

/-- **The expansion may be differentiated** — in the model, where it is an identity and not an
asymptotic statement. -/
theorem hasDerivAt_of_solves {c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u) (t : ℝ) :
    HasDerivAt u (c * growCoeff c u * Real.exp (c * t)
      - c * decayCoeff c u * Real.exp (-c * t)) t :=
  (hasDerivAt_comb (growCoeff c u) (decayCoeff c u) c t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (eq_comb hc hu))

theorem deriv_eq {c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u) (t : ℝ) :
    deriv u t = c * growCoeff c u * Real.exp (c * t)
      - c * decayCoeff c u * Real.exp (-c * t) :=
  (hasDerivAt_of_solves hc hu t).deriv

/-- once the growing coefficient is gone, the remaining coefficient IS the boundary value -/
theorem decayCoeff_eq_of_growCoeff_zero {c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u)
    (h0 : growCoeff c u = 0) : decayCoeff c u = u 0 := by
  have h := eq_comb hc hu 0
  rw [h0] at h
  simpa using h.symm

/-- A separated mode converging to zero on the positive cylinder end has no growing
exponential coefficient.  This is an ODE statement; it neither supplies a flat PDE nor
identifies a geometric end. -/
theorem growCoeff_eq_zero_of_tendsto_zero {c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u)
    (hlim : Tendsto u atTop (𝓝 0)) : growCoeff c u = 0 := by
  have htendsto_exp_neg (a : ℝ) (ha : 0 < a) :
      Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) := by
    have hlinear : Tendsto (fun t : ℝ ↦ a * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha tendsto_id
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear
    exact h.congr (fun t ↦ by simp only [Function.comp_apply, neg_mul])
  have hscaled : Tendsto (fun t : ℝ ↦ u t * Real.exp (-c * t)) atTop (𝓝 0) := by
    simpa using hlim.mul (htendsto_exp_neg c hc)
  have hdecay : Tendsto (fun t : ℝ ↦ decayCoeff c u * Real.exp (-(2 * c) * t)) atTop (𝓝 0) :=
    by simpa using (tendsto_const_nhds.mul (htendsto_exp_neg (2 * c) (by linarith : 0 < 2 * c)))
  have hgrowlim : Tendsto (fun _t : ℝ ↦ growCoeff c u) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun t : ℝ ↦ u t * Real.exp (-c * t) -
        decayCoeff c u * Real.exp (-(2 * c) * t)) atTop (𝓝 0) := by
      simpa using hscaled.sub hdecay
    refine hdiff.congr' (Eventually.of_forall fun t ↦ ?_)
    rw [eq_comb hc hu t]
    change (growCoeff c u * Real.exp (c * t) + decayCoeff c u * Real.exp (-c * t)) *
        Real.exp (-c * t) - decayCoeff c u * Real.exp (-(2 * c) * t) = growCoeff c u
    have hcancel : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
      calc
        _ = Real.exp (c * t + (-c * t)) := by rw [Real.exp_add]
        _ = 1 := by rw [show c * t + (-c * t) = 0 by ring, Real.exp_zero]
    have hdecaySq : Real.exp (-c * t) * Real.exp (-c * t) = Real.exp (-(2 * c) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = growCoeff c u * (Real.exp (c * t) * Real.exp (-c * t)) +
          decayCoeff c u * (Real.exp (-c * t) * Real.exp (-c * t)) -
            decayCoeff c u * Real.exp (-(2 * c) * t) := by ring
      _ = growCoeff c u := by rw [hcancel, hdecaySq]; ring
  exact tendsto_nhds_unique tendsto_const_nhds hgrowlim

/-- A simple-root mode is zero if both its unscaled value and its first decaying-scale value
tend to zero at the positive end.  This is the ODE elimination needed for the root-one Fourier
modes, but it does not itself construct the Fourier ODE or a geometric regular end. -/
theorem eq_zero_of_solves_of_tendsto_zero_of_tendsto_exp_mul_zero
    {c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u)
    (hlim : Tendsto u atTop (𝓝 0))
    (hscaled : Tendsto (fun t : ℝ ↦ Real.exp (c * t) * u t) atTop (𝓝 0))
    (t : ℝ) : u t = 0 := by
  have hgrow : growCoeff c u = 0 := growCoeff_eq_zero_of_tendsto_zero hc hu hlim
  have hdecaylim : Tendsto (fun _t : ℝ ↦ decayCoeff c u) atTop (𝓝 0) := by
    refine hscaled.congr' (Eventually.of_forall fun s ↦ ?_)
    rw [eq_comb hc hu s, hgrow]
    simp only [zero_mul, zero_add]
    have hcancel : Real.exp (c * s) * Real.exp (-c * s) = 1 := by
      calc
        _ = Real.exp (c * s + (-c * s)) := by rw [Real.exp_add]
        _ = 1 := by rw [show c * s + (-c * s) = 0 by ring, Real.exp_zero]
    calc
      _ = decayCoeff c u * (Real.exp (c * s) * Real.exp (-c * s)) := by ring
      _ = decayCoeff c u := by rw [hcancel, mul_one]
  have hdecay : decayCoeff c u = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hdecaylim
  rw [eq_comb hc hu t, hgrow, hdecay]
  ring

/-! ## 2. The double indicial root `c = 0`

On the constant mode of the cross-section the two roots collide and the exponentials degenerate.
The second solution is `t`, which in the polar variable is `log r` — the paper's `b₀ log r`.  This
mirrors `CylindricalEnd.linMode`, where the same function is shown to be admissible under exactly
the condition the growing exponential would need. -/

/-- **The general solution at the double root** is affine: `u = a₀ + b₀ t`, i.e. `a₀ + b₀ log r`. -/
theorem eq_affine {u : ℝ → ℝ} (hu : Solves (0 : ℝ) u) (t : ℝ) : u t = u 0 + deriv u 0 * t := by
  obtain ⟨hu1, hu2, hode⟩ := hu
  have hdd : ∀ s, deriv (deriv u) s = 0 := by
    intro s
    rw [hode s]
    ring
  have hconst : ∀ s, deriv u s = deriv u 0 := fun s ↦ is_const_of_deriv_eq_zero hu2 hdd s 0
  have hv : ∀ s, HasDerivAt (fun x ↦ u x - deriv u 0 * x) 0 s := by
    intro s
    have h1 : HasDerivAt u (deriv u s) s := (hu1 s).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ ↦ deriv u 0 * x) (deriv u 0) s := by
      simpa using (hasDerivAt_id s).const_mul (deriv u 0)
    have h3 := h1.sub h2
    rw [hconst s, sub_self] at h3
    exact h3
  have h := is_const_of_deriv_eq_zero (fun s ↦ (hv s).differentiableAt)
    (fun s ↦ (hv s).deriv) t 0
  simp only [mul_zero, sub_zero] at h
  linarith

/-- **On the constant mode both coefficients are data**, and vanishing data leaves nothing: `1` and
`log r` are the paper's `a₀` and `b₀`, and neither is `O(r^{-2})`. -/
theorem eq_zero_of_affine_data_zero {u : ℝ → ℝ} (hu : Solves (0 : ℝ) u)
    (h0 : u 0 = 0) (h1 : deriv u 0 = 0) (t : ℝ) : u t = 0 := by
  rw [eq_affine hu t, h0, h1]
  ring

/-- A zero-root separated mode which tends to zero on the positive cylinder end is identically
zero.  This supplies the double-root low-mode elimination used by a future harmonic-tail bridge;
it is an ODE statement only and does not identify any geometric asymptotic-data map. -/
theorem eq_zero_of_solves_zero_of_tendsto_zero {u : ℝ → ℝ} (hu : Solves (0 : ℝ) u)
    (hlim : Tendsto u atTop (𝓝 0)) (t : ℝ) : u t = 0 := by
  have hshift : Tendsto (fun s : ℝ ↦ u (s + 1)) atTop (𝓝 0) :=
    hlim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hdiff : Tendsto (fun s : ℝ ↦ u (s + 1) - u s) atTop (𝓝 0) := by
    simpa using hshift.sub hlim
  have hderivlim : Tendsto (fun _s : ℝ ↦ deriv u 0) atTop (𝓝 0) := by
    refine hdiff.congr' (Eventually.of_forall fun s ↦ ?_)
    rw [eq_affine hu (s + 1), eq_affine hu s]
    ring
  have hderiv : deriv u 0 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hderivlim
  have hvaluelim : Tendsto (fun _s : ℝ ↦ u 0) atTop (𝓝 0) := by
    refine hlim.congr' (Eventually.of_forall fun s ↦ ?_)
    rw [eq_affine hu s, hderiv]
    ring
  have hvalue : u 0 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hvaluelim
  exact eq_zero_of_affine_data_zero hu hvalue hderiv t

/-! ## 3. What "the asymptotic data vanishes" means, mode by mode -/

/-- **The asymptotic data of one mode vanishes, at threshold `thr`.**  The data is, by definition,
the coefficients of those model solutions on the mode that are NOT `O(e^{-thr·t})`; the rest is
the free remainder.  At `thr = 2` and `r = e^t` this is the paper's `q(u) = 0`, the class in
`𝓗^ad_j / 𝓗^{-2}_j` (:1140--1150).

This is stated for a simple root `c > 0` only; the double root `c = 0` is §2, where the data is
the pair `(u 0, deriv u 0)`. -/
structure DataZero (thr c : ℝ) (u : ℝ → ℝ) : Prop where
  /-- the coefficient of `e^{ct}` is data at every mode: for `thr ≥ 0` and `c > 0`, `e^{ct}` is
  never `O(e^{-thr·t})` -/
  grow : growCoeff c u = 0
  /-- the coefficient of `e^{-ct}` is data only below the threshold; for `c ≥ thr` it is FREE, and
  `exists_free_decaying` shows that this really is a free direction -/
  decay : c < thr → decayCoeff c u = 0

/-- with the growing coefficient gone, the mode IS the decaying exponential -/
theorem eq_decay_of_dataZero {thr c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u)
    (hd : DataZero thr c u) (t : ℝ) : u t = u 0 * Real.exp (-c * t) := by
  rw [eq_comb hc hu t, hd.grow, decayCoeff_eq_of_growCoeff_zero hc hu hd.grow]
  ring

/-- A vanishing-data mode may be based at any cylinder slice: its remaining decaying coefficient
is exactly the value at that slice. This is still a one-dimensional flat-mode identity. -/
theorem eq_decay_of_dataZero_from {thr c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u)
    (hd : DataZero thr c u) (s t : ℝ) :
    u t = u s * Real.exp (-c * (t - s)) := by
  rw [eq_decay_of_dataZero hc hu hd t, eq_decay_of_dataZero hc hu hd s, mul_assoc,
    ← Real.exp_add]
  congr 1
  ring

/-- **Below the threshold, vanishing data kills the mode outright.**  With `thr = 2` this is the
paper's modes `n = 1` (root `1`): both `r` and `r^{-1}` are data, so nothing is left. -/
theorem eq_zero_of_dataZero_of_lt {thr c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u)
    (hd : DataZero thr c u) (hlt : c < thr) (t : ℝ) : u t = 0 := by
  have h0 : u 0 = 0 := by
    rw [← decayCoeff_eq_of_growCoeff_zero hc hu hd.grow]
    exact hd.decay hlt
  rw [eq_decay_of_dataZero hc hu hd t, h0]
  ring

/-! ## 4. The explicit decay bound, and the derivative -/

/-- **The decay at the next rate down, with an explicit constant.**  If the asymptotic data of the
mode vanishes at threshold `thr`, then for `t ≥ 0`

`|u t| ≤ |u 0| * e^{-thr·t}`,

whatever the indicial root `c > 0` is: below the threshold because the mode vanishes identically,
above it because the surviving exponential decays at least as fast.  At `thr = 2` and `r = e^t`
this is the paper's `u = O(r^{-2})`, with `C = |u 0|`. -/
theorem decay_of_data_zero {thr c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u)
    (hd : DataZero thr c u) {t : ℝ} (ht : 0 ≤ t) :
    |u t| ≤ |u 0| * Real.exp (-thr * t) := by
  by_cases hlt : c < thr
  · rw [eq_zero_of_dataZero_of_lt hc hu hd hlt t, abs_zero]
    positivity
  · push Not at hlt
    rw [eq_decay_of_dataZero hc hu hd t, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (abs_nonneg _)

/-- The same mode estimate, measured from an arbitrary base slice rather than from `0`. -/
theorem decay_of_data_zero_from {thr c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u)
    (hd : DataZero thr c u) {s t : ℝ} (hst : s ≤ t) :
    |u t| ≤ |u s| * Real.exp (-thr * (t - s)) := by
  by_cases hlt : c < thr
  · rw [eq_zero_of_dataZero_of_lt hc hu hd hlt t, abs_zero]
    positivity
  · push Not at hlt
    rw [eq_decay_of_dataZero_from hc hu hd s t, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (abs_nonneg _)

theorem deriv_eq_decay_of_dataZero {thr c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u)
    (hd : DataZero thr c u) (t : ℝ) : deriv u t = -(c * u 0 * Real.exp (-c * t)) := by
  rw [deriv_eq hc hu t, hd.grow, decayCoeff_eq_of_growCoeff_zero hc hu hd.grow]
  ring

/-- **The derivative decays at the SAME exponential rate**, with constant `c|u 0|`.  Note what
this does and does not say: in the cylindrical variable `t` there is no gain, and the paper's
"one more power of `r`" is a statement about the metric gradient, not about `∂_t` — see
`abs_grad_le_of_data_zero`. -/
theorem abs_deriv_le_of_data_zero {thr c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u)
    (hd : DataZero thr c u) {t : ℝ} (ht : 0 ≤ t) :
    |deriv u t| ≤ c * |u 0| * Real.exp (-thr * t) := by
  by_cases hlt : c < thr
  · have h0 : u 0 = 0 := eq_zero_of_dataZero_of_lt hc hu hd hlt 0
    rw [deriv_eq_decay_of_dataZero hc hu hd t, h0]
    simp
  · push Not at hlt
    rw [deriv_eq_decay_of_dataZero hc hu hd t, abs_neg, abs_mul, abs_mul, abs_of_pos hc,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)

/-- The longitudinal derivative estimate from an arbitrary base slice.  The coefficient costs
one indicial root exactly as in the zero-based estimate. -/
theorem abs_deriv_le_of_data_zero_from {thr c : ℝ} (hc : 0 < c) {u : ℝ → ℝ}
    (hu : Solves c u) (hd : DataZero thr c u) {s t : ℝ} (hst : s ≤ t) :
    |deriv u t| ≤ c * |u s| * Real.exp (-thr * (t - s)) := by
  by_cases hlt : c < thr
  · have hzero : u = 0 := funext (eq_zero_of_dataZero_of_lt hc hu hd hlt)
    simp [hzero]
  · push Not at hlt
    rw [deriv_eq_decay_of_dataZero hc hu hd t, eq_decay_of_dataZero hc hu hd s,
      abs_neg, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (Real.exp_pos _), abs_mul,
      abs_of_pos (Real.exp_pos _)]
    rw [show Real.exp (-c * t) = Real.exp (-c * s) * Real.exp (-c * (t - s)) by
      rw [← Real.exp_add]
      congr 1
      ring]
    ring_nf
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)

/-! ## 5. The polar dictionary `r = e^t`, and where the extra power of `r` comes from -/

/-- the dictionary itself: `e^{-μt} = r^{-μ}` for `r = e^t` -/
theorem exp_neg_mul_eq_rpow (μ t : ℝ) : Real.exp (-μ * t) = Real.exp t ^ (-μ) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
  congr 1
  ring

/-- **`u = O(r^{-thr})`**, the decay bound of §4 in the polar variable. -/
theorem decay_polar_of_data_zero {thr c : ℝ} (hc : 0 < c) {u : ℝ → ℝ} (hu : Solves c u)
    (hd : DataZero thr c u) {t : ℝ} (ht : 0 ≤ t) :
    |u t| ≤ |u 0| * Real.exp t ^ (-thr) := by
  rw [← exp_neg_mul_eq_rpow]
  exact decay_of_data_zero hc hu hd ht

/-- `√(c₀ e^{2t}) = √c₀ · e^t`: the conformal factor of the model end of multiplicity one -/
theorem sqrt_conformal {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (t : ℝ) :
    Real.sqrt (c₀ * Real.exp (2 * t)) = Real.sqrt c₀ * Real.exp t := by
  rw [Real.sqrt_mul hc₀]
  congr 1
  have h : Real.exp (2 * t) = Real.exp t ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [h]
  exact Real.sqrt_sq (Real.exp_pos t).le

/-- **The metric gradient gains one power of `r` in the exact conformal model.**  The following
lower-comparison theorem extends this estimate to a supplied regular-end lower bound.  For
a `θ`-independent function the `g`-norm of the gradient is `λ^{-1/2}|u'|`, and the bound

`|∇_g u|_g ≤ (c|u 0| / √c₀) * r^{-(thr+1)}`

is the paper's "each `∂_r` improves the remainder by one order of `r`" — at `thr = 2` it is the
`O(r^{-3})` the exhaustion argument uses. -/
theorem abs_grad_le_of_data_zero {thr c c₀ : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀) {u : ℝ → ℝ}
    (hu : Solves c u) (hd : DataZero thr c u) {t : ℝ} (ht : 0 ≤ t) :
    |deriv u t| / Real.sqrt (c₀ * Real.exp (2 * t))
      ≤ c * |u 0| / Real.sqrt c₀ * Real.exp t ^ (-(thr + 1)) := by
  have hs : (0 : ℝ) < Real.sqrt c₀ := Real.sqrt_pos.2 hc₀
  have hsne : Real.sqrt c₀ ≠ 0 := ne_of_gt hs
  rw [sqrt_conformal hc₀.le, ← exp_neg_mul_eq_rpow,
    div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt c₀ * Real.exp t)]
  have hsplit : Real.exp (-(thr + 1) * t) * Real.exp t = Real.exp (-thr * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have key : c * |u 0| / Real.sqrt c₀ * Real.exp (-(thr + 1) * t) * (Real.sqrt c₀ * Real.exp t)
      = c * |u 0| * (Real.exp (-(thr + 1) * t) * Real.exp t) := by
    field_simp
  rw [key, hsplit]
  exact abs_deriv_le_of_data_zero hc hu hd ht

/-- The one-mode gradient decay estimate needs only a lower comparison for the conformal factor,
not the exact model equality.  This is the metric-factor part of passing from the exact cylinder
to an intrinsic regular end: a derivative-controlled asymptotic
`λ = c e^(2t) (1 + O(e^(-εt)))` supplies such a lower comparison on a sufficiently far tail.

This theorem remains one-dimensional and conditional on the displayed comparison; it neither
constructs a regular-end chart nor controls angular derivatives or a Fourier synthesis. -/
theorem abs_grad_le_of_data_zero_of_conformal_lower
    {thr c c₀ : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀) {u : ℝ → ℝ}
    (hu : Solves c u) (hd : DataZero thr c u) {lam : ℝ → ℝ} {t : ℝ}
    (hlam : c₀ * Real.exp (2 * t) ≤ lam t) (ht : 0 ≤ t) :
    |deriv u t| / Real.sqrt (lam t)
      ≤ c * |u 0| / Real.sqrt c₀ * Real.exp t ^ (-(thr + 1)) := by
  have hmodel_pos : 0 < c₀ * Real.exp (2 * t) :=
    mul_pos hc₀ (Real.exp_pos _)
  have hlam_sqrt : Real.sqrt (c₀ * Real.exp (2 * t)) ≤ Real.sqrt (lam t) :=
    Real.sqrt_le_sqrt hlam
  calc
    |deriv u t| / Real.sqrt (lam t) ≤
        |deriv u t| / Real.sqrt (c₀ * Real.exp (2 * t)) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.2 hmodel_pos) hlam_sqrt
    _ ≤ c * |u 0| / Real.sqrt c₀ * Real.exp t ^ (-(thr + 1)) :=
      abs_grad_le_of_data_zero hc hc₀ hu hd ht

/-- A two-coordinate flat derivative estimate has the corresponding rate after division by a
conformal metric factor with the stated lower comparison.  The inputs `a` and `b` stand only for
nonnegative coordinate derivative sizes; this is not a construction of a Riemannian gradient or
of an end chart. -/
theorem coordinate_sum_le_of_conformal_lower
    {a b K c₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc₀ : 0 < c₀)
    {lam : ℝ → ℝ} {t : ℝ}
    (hlam : c₀ * Real.exp (2 * t) ≤ lam t)
    (hcoord : a + b ≤ K * Real.exp (-2 * t)) :
    (a + b) / Real.sqrt (lam t) ≤
      K / Real.sqrt c₀ * Real.exp t ^ (-3 : ℝ) := by
  have hmodel_pos : 0 < c₀ * Real.exp (2 * t) :=
    mul_pos hc₀ (Real.exp_pos _)
  have hsqrt : Real.sqrt (c₀ * Real.exp (2 * t)) ≤ Real.sqrt (lam t) :=
    Real.sqrt_le_sqrt hlam
  calc
    (a + b) / Real.sqrt (lam t) ≤
        (a + b) / Real.sqrt (c₀ * Real.exp (2 * t)) :=
      div_le_div_of_nonneg_left (add_nonneg ha hb) (Real.sqrt_pos.2 hmodel_pos) hsqrt
    _ ≤ K / Real.sqrt c₀ * Real.exp t ^ (-3 : ℝ) := by
      rw [sqrt_conformal hc₀.le, ← exp_neg_mul_eq_rpow]
      apply (div_le_iff₀ (by positivity : 0 < Real.sqrt c₀ * Real.exp t)).mpr
      calc
        a + b ≤ K * Real.exp (-2 * t) := hcoord
        _ = (K / Real.sqrt c₀ * Real.exp (-3 * t)) *
            (Real.sqrt c₀ * Real.exp t) := by
          field_simp
          rw [mul_assoc, ← Real.exp_add]
          congr 1
          ring

/-- A conformal residual tending to zero supplies the eventual one-sided lower comparison used
by `abs_grad_le_of_data_zero_of_conformal_lower`.  This is the scalar tail consequence of the
intrinsic regular-end form `λ = c e^(2t) (1 + ε(t))`; the theorem does not construct `ε` from a
geometric end or use its differentiated decay. -/
theorem eventually_conformal_lower_of_tendsto_zero
    {c : ℝ} (hc : 0 < c) {ε : ℝ → ℝ}
    (hε : Filter.Tendsto ε Filter.atTop (𝓝 0)) :
    ∀ᶠ t in Filter.atTop,
      (c / 2) * Real.exp (2 * t) ≤ c * Real.exp (2 * t) * (1 + ε t) := by
  filter_upwards [hε.eventually (Ioi_mem_nhds (by norm_num : (-(1 / 2 : ℝ)) < 0))]
    with t ht
  have hhalf : (1 / 2 : ℝ) ≤ 1 + ε t := by linarith
  calc
    (c / 2) * Real.exp (2 * t) = (c * Real.exp (2 * t)) * (1 / 2) := by ring
    _ ≤ (c * Real.exp (2 * t)) * (1 + ε t) :=
      mul_le_mul_of_nonneg_left hhalf (mul_nonneg hc.le (Real.exp_nonneg _))

/-- The exponential residual appearing in the intrinsic regular-end definition tends to zero,
so its standard big-O form already yields the lower conformal comparison on a tail.  This is
only the scalar consequence of that definition; no conformal chart, angular uniformity, or
geometric metric has been constructed. -/
theorem eventually_conformal_lower_of_isBigO_exp_neg
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) {ε : ℝ → ℝ}
    (hε : Asymptotics.IsBigO Filter.atTop ε (fun t ↦ Real.exp (-μ * t))) :
    ∀ᶠ t in Filter.atTop,
      (c / 2) * Real.exp (2 * t) ≤ c * Real.exp (2 * t) * (1 + ε t) := by
  have hlinear : Filter.Tendsto (fun t : ℝ ↦ μ * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hμ tendsto_id
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) Filter.atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear).congr fun t ↦ by
      simp only [Function.comp_apply, neg_mul]
  exact eventually_conformal_lower_of_tendsto_zero hc (hε.trans_tendsto hexp)

/-- A separated mode with vanishing data has the paper's eventual metric-gradient rate under
the scalar conformal asymptotic of an intrinsic regular end.  The proof uses only the displayed
exact factorization and `O(e^(-μt))` residual, and records the conclusion as eventual for that
reason.  It does not produce the factorization from a surface, include angular derivatives, or
identify a mode sum with a geometric harmonic function. -/
theorem eventually_abs_grad_le_of_data_zero_of_conformal_asymptotic
    {thr c c₀ μ : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀) (hμ : 0 < μ) {u : ℝ → ℝ}
    (hu : Solves c u) (hd : DataZero thr c u) {lam ε : ℝ → ℝ}
    (hlam : ∀ t, lam t = c₀ * Real.exp (2 * t) * (1 + ε t))
    (hε : Asymptotics.IsBigO Filter.atTop ε (fun t ↦ Real.exp (-μ * t))) :
    ∀ᶠ t in Filter.atTop,
      |deriv u t| / Real.sqrt (lam t)
        ≤ c * |u 0| / Real.sqrt (c₀ / 2) * Real.exp t ^ (-(thr + 1)) := by
  filter_upwards [eventually_conformal_lower_of_isBigO_exp_neg hc₀ hμ hε,
    Filter.eventually_ge_atTop (0 : ℝ)] with t htail ht
  have hc₀half : 0 < c₀ / 2 := by linarith
  have hlower : (c₀ / 2) * Real.exp (2 * t) ≤ lam t := by
    rw [hlam t]
    exact htail
  exact abs_grad_le_of_data_zero_of_conformal_lower hc hc₀half hu hd hlower ht

/-! ## 6. Summing the modes

**The summability hypothesis is not decoration.**  In Lean an unsummable family has `∑'` equal to
`0`, so a bound on a `tsum` with no summability hypothesis can be true for the wrong reason.  Both
statements below carry the hypothesis explicitly, and `summable_modes` proves the summability that
makes the second one mean what it says. -/

theorem abs_mode_le {X : CrossSection} {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {thr : ℝ}
    (hpos : ∀ k, 0 < X.root k) (hu : ∀ k, Solves (X.root k) (u k))
    (hd : ∀ k, DataZero thr (X.root k) (u k)) (he : ∀ k, |e k| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    |u k t * e k| ≤ |u k 0| * Real.exp (-thr * t) := by
  rw [abs_mul]
  calc |u k t| * |e k| ≤ |u k t| * 1 := mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)
    _ = |u k t| := mul_one _
    _ ≤ |u k 0| * Real.exp (-thr * t) := decay_of_data_zero (hpos k) (hu k) (hd k) ht

/-- **The mode sum converges**, given that the boundary values are absolutely summable.  Nothing
here says the sum is a solution on the end: that is the unformalized link named in the header. -/
theorem summable_modes {X : CrossSection} {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {thr : ℝ}
    (hpos : ∀ k, 0 < X.root k) (hu : ∀ k, Solves (X.root k) (u k))
    (hd : ∀ k, DataZero thr (X.root k) (u k)) (he : ∀ k, |e k| ≤ 1)
    (hsum : Summable fun k ↦ |u k 0|) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun k ↦ u k t * e k := by
  have hdom : Summable fun k ↦ |u k 0| * Real.exp (-thr * t) := hsum.mul_right _
  have habs : Summable fun k ↦ |u k t * e k| :=
    Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) (abs_mode_le hpos hu hd he ht) hdom
  exact habs.of_abs

/-- **The assembled decay.**  If every mode has vanishing data at threshold `thr` and the boundary
values are absolutely summable, the sum decays at the rate `thr` with the explicit constant
`∑' |u k 0|`. -/
theorem abs_tsum_modes_le {X : CrossSection} {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {thr : ℝ}
    (hpos : ∀ k, 0 < X.root k) (hu : ∀ k, Solves (X.root k) (u k))
    (hd : ∀ k, DataZero thr (X.root k) (u k)) (he : ∀ k, |e k| ≤ 1)
    (hsum : Summable fun k ↦ |u k 0|) {t : ℝ} (ht : 0 ≤ t) :
    |∑' k, u k t * e k| ≤ (∑' k, |u k 0|) * Real.exp (-thr * t) := by
  have hdom : Summable fun k ↦ |u k 0| * Real.exp (-thr * t) := hsum.mul_right _
  have habs : Summable fun k ↦ |u k t * e k| :=
    Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) (abs_mode_le hpos hu hd he ht) hdom
  have hnorm : Summable fun k ↦ ‖u k t * e k‖ := by simpa [Real.norm_eq_abs] using habs
  calc |∑' k, u k t * e k| ≤ ∑' k, |u k t * e k| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, |u k 0| * Real.exp (-thr * t) :=
        Summable.tsum_le_tsum (abs_mode_le hpos hu hd he ht) habs hdom
    _ = (∑' k, |u k 0|) * Real.exp (-thr * t) := tsum_mul_right

/-! ## 7. The cut term

`cutTerm lam h d` is the product `|h| · |∇_g h|_g · length` evaluated AT one cut `{t} × S¹` of the
model end `g = λ(dt² + dθ²)`, with `h` and `d = ∂_t h` the values there and `λ = lam` the (constant
along the cut) conformal factor.  The cross-section is the unit circle, so its length in `g` is
`2π√λ`, and for a function of `t` alone the `g`-norm of the gradient is `λ^{-1/2}|∂_t h|`.  For a
single angular mode multiplied by a cross-section eigenfunction bounded by `1` this dominates the
integrand of the paper's boundary term; that domination is arithmetic, not formalized geometry. -/

/-- the length of the cut `{t} × S¹` in the model metric `g = λ (dt² + dθ²)` -/
def cutLength (lam : ℝ) : ℝ := 2 * Real.pi * Real.sqrt lam

/-- the `g`-norm of the gradient of a `θ`-independent function, from its `∂_t` derivative -/
def gradNorm (lam d : ℝ) : ℝ := |d| / Real.sqrt lam

/-- the cut term `|h| · |∇_g h|_g · length(cut)` at one cut -/
def cutTerm (lam h d : ℝ) : ℝ := |h| * gradNorm lam d * cutLength lam

/-- **The cut term is conformally invariant.**  The `√λ` in the length of the cut cancels the
`λ^{-1/2}` in the gradient exactly, leaving `2π|h||∂_t h|` — no `λ` at all.  This is why the whole
question is one of decay in the cylindrical variable and not one of the geometry of the end, and
it is the reason the exhaustion argument survives the transfer through the conformal map. -/
theorem cutTerm_eq {lam : ℝ} (hlam : 0 < lam) (h d : ℝ) :
    cutTerm lam h d = 2 * Real.pi * (|h| * |d|) := by
  have hs : Real.sqrt lam ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hlam)
  rw [cutTerm, gradNorm, cutLength]
  field_simp

theorem cutTerm_nonneg {lam : ℝ} (hlam : 0 < lam) (h d : ℝ) : 0 ≤ cutTerm lam h d := by
  rw [cutTerm_eq hlam]
  positivity

/-- **The exponent bookkeeping.**  Two bounds at rate `thr` multiply to one bound at rate `2·thr`:
the cut term is `≤ 2π C C' e^{-2·thr·t}`.  With `thr = 2` this is `r^{-4}`. -/
theorem cutTerm_le {lam C C' thr t : ℝ} (hlam : 0 < lam) {h d : ℝ}
    (hh : |h| ≤ C * Real.exp (-thr * t)) (hd : |d| ≤ C' * Real.exp (-thr * t)) :
    cutTerm lam h d ≤ 2 * Real.pi * (C * C') * Real.exp (-(2 * thr) * t) := by
  have hC : 0 ≤ C * Real.exp (-thr * t) := le_trans (abs_nonneg h) hh
  have hprod : |h| * |d| ≤ C * Real.exp (-thr * t) * (C' * Real.exp (-thr * t)) :=
    mul_le_mul hh hd (abs_nonneg d) hC
  have hexp : Real.exp (-thr * t) * Real.exp (-thr * t) = Real.exp (-(2 * thr) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [cutTerm_eq hlam]
  calc 2 * Real.pi * (|h| * |d|)
      ≤ 2 * Real.pi * (C * Real.exp (-thr * t) * (C' * Real.exp (-thr * t))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 * Real.pi * (C * C') * (Real.exp (-thr * t) * Real.exp (-thr * t)) := by ring
    _ = 2 * Real.pi * (C * C') * Real.exp (-(2 * thr) * t) := by rw [hexp]

theorem tendsto_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ a * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha tendsto_id
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  exact h2.congr (fun t ↦ by simp only [Function.comp_apply, neg_mul])

/-- **The cut term vanishes in the limit.**  Given the two decay bounds at a positive rate, the
cut term along the exhaustion tends to `0`.  The conformal factor `lam` is only required to be
positive: by `cutTerm_eq` it has already cancelled. -/
theorem tendsto_cutTerm {thr C C' : ℝ} (hthr : 0 < thr) {lam h d : ℝ → ℝ}
    (hlam : ∀ t, 0 < lam t)
    (hh : ∀ t, 0 ≤ t → |h t| ≤ C * Real.exp (-thr * t))
    (hd : ∀ t, 0 ≤ t → |d t| ≤ C' * Real.exp (-thr * t)) :
    Tendsto (fun t ↦ cutTerm (lam t) (h t) (d t)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t ↦ 2 * Real.pi * (C * C') * Real.exp (-(2 * thr) * t))
      atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_mul (a := 2 * thr) (by linarith)).const_mul
      (2 * Real.pi * (C * C'))
    simpa using h
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    exact cutTerm_nonneg (hlam t) _ _
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact cutTerm_le (hlam t) (hh t ht) (hd t ht)

/-- **The consequence the exhaustion argument needs, with the exponent written out.**  One mode
whose asymptotic data vanishes at the paper's threshold `2` has cut term at most

`2π * (√λ_k * u(0)²) * r^{-4}`   with `r = e^t`,

the arithmetic being `r^{-2}` (the solution) times `r^{-3}` (the metric gradient) times `r` (the
length of the cut). -/
theorem cutTerm_le_of_data_zero {X : CrossSection} {k : ℕ} (hk : 0 < X.root k)
    {u : ℝ → ℝ} (hu : Solves (X.root k) u) (hd : DataZero 2 (X.root k) u)
    {lam : ℝ → ℝ} (hlam : ∀ t, 0 < lam t) {t : ℝ} (ht : 0 ≤ t) :
    cutTerm (lam t) (u t) (deriv u t)
      ≤ 2 * Real.pi * (X.root k * u 0 ^ 2) * Real.exp t ^ (-(4 : ℝ)) := by
  have h1 := cutTerm_le (hlam t) (decay_of_data_zero hk hu hd ht)
    (abs_deriv_le_of_data_zero hk hu hd ht)
  have habs : |u 0| * (X.root k * |u 0|) = X.root k * u 0 ^ 2 := by
    rw [← sq_abs]
    ring
  rw [← exp_neg_mul_eq_rpow]
  calc cutTerm (lam t) (u t) (deriv u t)
      ≤ 2 * Real.pi * (|u 0| * (X.root k * |u 0|)) * Real.exp (-(2 * 2) * t) := h1
    _ = 2 * Real.pi * (X.root k * u 0 ^ 2) * Real.exp (-(4 : ℝ) * t) := by
        rw [habs]
        norm_num

/-- **… and it tends to zero.**  The single-mode statement, which is the form the exhaustion
argument can be fed mode by mode. -/
theorem tendsto_cutTerm_of_data_zero {X : CrossSection} {k : ℕ} (hk : 0 < X.root k)
    {u : ℝ → ℝ} (hu : Solves (X.root k) u) (hd : DataZero 2 (X.root k) u)
    {lam : ℝ → ℝ} (hlam : ∀ t, 0 < lam t) :
    Tendsto (fun t ↦ cutTerm (lam t) (u t) (deriv u t)) atTop (𝓝 0) :=
  tendsto_cutTerm (by norm_num) hlam (fun _t ht ↦ decay_of_data_zero hk hu hd ht)
    (fun _t ht ↦ abs_deriv_le_of_data_zero hk hu hd ht)

/-! ## 8. The catenoidal cross-section, and the paper's six data coefficients -/

/-- The cross-section of a catenoidal end is the round circle, whose Laplace spectrum is `n²` with
`n = 0` once and every `n ≥ 1` twice.  This is NOT the `circleCS` of `SteklovLean.HalfCylinder`:
that one lists the roots `1,1,2,2,…` and deliberately omits the constant mode, because there
`λ = 0` would make the Dirichlet-to-Neumann eigenvalue `√λ` fail to be invertible.  The harmonic
expansion needs the constant mode, since `1` and `log r` live on it. -/
def fullCircleCS : CrossSection where
  lam k := (((k + 1) / 2 : ℕ) : ℝ) ^ 2
  lam_nonneg k := sq_nonneg _
  tendsto_lam := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k + 1) / 2 : ℕ)) atTop atTop := by
      refine tendsto_atTop_atTop.2 (fun b ↦ ⟨2 * b, fun k hk ↦ ?_⟩)
      omega
    have h2 : Tendsto (fun k : ℕ ↦ (((k + 1) / 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp h1
    exact (tendsto_pow_atTop (n := 2) (by norm_num)).comp h2

@[simp] theorem fullCircleCS_root (k : ℕ) : fullCircleCS.root k = (((k + 1) / 2 : ℕ) : ℝ) := by
  show Real.sqrt ((((k + 1) / 2 : ℕ) : ℝ) ^ 2) = _
  exact Real.sqrt_sq (by positivity)

/-- the double root, carrying `1` and `log r` -/
theorem fullCircleCS_root_zero : fullCircleCS.root 0 = 0 := by norm_num

/-- The full circle mode family cannot be passed to `HalfCylinder.halfCylinderSetup`: its
constant mode is a genuine zero root and must be handled by the affine zero-mode analysis. -/
theorem fullCircleCS_not_root_pos : ¬ ∀ k, 0 < fullCircleCS.root k := by
  intro h
  simpa [fullCircleCS_root_zero] using h 0

/-- the first angular mode, carrying `r cos φ` and `r^{-1} cos φ` -/
theorem fullCircleCS_root_one : fullCircleCS.root 1 = 1 := by norm_num

/-- and its partner, carrying `r sin φ` and `r^{-1} sin φ` -/
theorem fullCircleCS_root_two : fullCircleCS.root 2 = 1 := by norm_num

/-- from the third mode on, the decaying solution is already `O(r^{-2})` and is free -/
theorem fullCircleCS_two_le_root {k : ℕ} (hk : 3 ≤ k) : 2 ≤ fullCircleCS.root k := by
  rw [fullCircleCS_root]
  have h : 2 ≤ ((k + 1) / 2 : ℕ) := by omega
  exact_mod_cast h

/-- **Exactly three modes lie below the paper's threshold `2`.** -/
theorem fullCircleCS_dataModes : {k : ℕ | fullCircleCS.root k < 2} = {0, 1, 2} := by
  ext k
  rw [Set.mem_ofPred_eq, fullCircleCS_root]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h' : ((k + 1) / 2 : ℕ) < 2 := by exact_mod_cast h
    omega
  · intro h
    have h' : ((k + 1) / 2 : ℕ) < 2 := by omega
    exact_mod_cast h'

theorem fullCircleCS_dataModes_ncard : {k : ℕ | fullCircleCS.root k < 2}.ncard = 3 := by
  rw [fullCircleCS_dataModes]
  exact Set.ncard_eq_three.2 ⟨0, 1, 2, by norm_num, by norm_num, by norm_num, rfl⟩

/-- **The count matches the paper's `𝓐_j ≅ ℝ⁶`** (:1145--1150): three modes below the threshold,
two coefficients on each, is six real numbers — `a₀, b₀, a₁, ã₁, c₁, c̃₁`.  This is a count of
model solutions, not an isomorphism of function spaces; no quotient `𝓗^ad / 𝓗^{-2}` is
constructed here. -/
theorem fullCircleCS_dataDim : 2 * {k : ℕ | fullCircleCS.root k < 2}.ncard = 6 := by
  rw [fullCircleCS_dataModes_ncard]

/-! ### 8.1 The positive tail and exact low-mode expansion

The following declarations separate the zero/root-one head from the pole-free tail.  They still
start from a supplied family of mode solutions and explicit absolute-summability hypotheses.  No
claim is made that an arbitrary harmonic function on the paper's end has been Fourier-expanded
into this family; that geometric and Fourier-synthesis bridge remains outside this model file.
-/

/-- The full-circle modes after indices `0,1,2`, reindexed with roots `2,2,3,3,…`.

LIMITATION: this is only an eigenvalue enumeration for the flat circle model. -/
def fullCircleTailCS : CrossSection where
  lam k := fullCircleCS.lam (k + 3)
  lam_nonneg k := fullCircleCS.lam_nonneg (k + 3)
  tendsto_lam := by
    apply fullCircleCS.tendsto_lam.comp
    refine tendsto_atTop_atTop.2 (fun b ↦ ⟨b, fun k hk ↦ ?_⟩)
    omega

/-- Reindexing the tail does not change its roots.

LIMITATION: this identifies model indices only; it is not a Fourier completeness theorem. -/
@[simp] theorem fullCircleTailCS_root (k : ℕ) :
    fullCircleTailCS.root k = fullCircleCS.root (k + 3) := rfl

/-- Every tail root lies at or above the paper's remainder threshold `2`.

LIMITATION: the conclusion concerns the flat-circle spectrum, not an operator on `Σ`. -/
theorem fullCircleTailCS_root_ge_two (k : ℕ) : 2 ≤ fullCircleTailCS.root k := by
  rw [fullCircleTailCS_root]
  apply fullCircleCS_two_le_root
  omega

/-- In particular the tail is pole-free and may use the positive-root mode analysis.

LIMITATION: the zero mode has been removed, so this does not license applying a reciprocal
resolver to `fullCircleCS` itself. -/
theorem fullCircleTailCS_root_pos (k : ℕ) : 0 < fullCircleTailCS.root k :=
  lt_of_lt_of_le (by norm_num) (fullCircleTailCS_root_ge_two k)

/-- Reindex the positive complex Fourier tail as the two real modes at each angular frequency.

At index `2n` this is the real part of the coefficient of frequency `n + 2`, and at `2n + 1`
it is the imaginary part.  This is the real multiplicity-two enumeration used by
`fullCircleTailCS`; it deliberately starts after the six asymptotic-data modes. -/
def fullCircleTailCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    (k : ℕ) : ℝ :=
  if Even k then
    (fourierCoeff f (↑(k / 2 + 2) : ℤ)).re
  else
    (fourierCoeff f (↑(k / 2 + 2) : ℤ)).im

/-- The two real multiplicity-two coordinates extracted from an actual `L²` circle slice
reconstruct its positive complex Fourier coefficient.  This is an identity for the input slice
itself, before any one-sided tail synthesis or decay claim. -/
theorem fullCircleTailCoeff_pair_eq_fourierCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact)) (k : ℕ) :
    (fullCircleTailCoeff f (2 * k) : ℂ) +
      fullCircleTailCoeff f (2 * k + 1) * Complex.I =
        fourierCoeff f (↑(k + 2) : ℤ) := by
  have heven : (2 * k) / 2 + 2 = k + 2 := by omega
  have hodd : (2 * k + 1) / 2 + 2 = k + 2 := by omega
  rw [fullCircleTailCoeff, ite_eq_left (even_two_mul k), heven]
  rw [fullCircleTailCoeff, ite_eq_right (Nat.not_even_two_mul_add_one k), hodd]
  exact Complex.re_add_im _

/-- The actual `L²` Fourier tail is square-summable in the real multiplicity-two enumeration.

This connects an actual circle slice to the coefficient input of the positive-time model tail
estimates.  It still does not show that the coefficients vary as harmonic cylinder modes or that
their series synthesizes a function on the geometric end. -/
theorem summable_sq_fullCircleTailCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact)) :
    Summable fun k : ℕ ↦ |fullCircleTailCoeff f k| ^ (2 : ℕ) := by
  have htail := CircleFourierL2.summable_sq_circle_fourierCoeff_positiveTail f
  have hre : Summable fun n : ℕ ↦ (fourierCoeff f (↑(n + 2) : ℤ)).re ^ (2 : ℕ) :=
    htail.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ by
      simpa only [pow_two, Complex.normSq_eq_norm_sq] using
        Complex.re_sq_le_normSq (fourierCoeff f (↑(n + 2) : ℤ)))
  have him : Summable fun n : ℕ ↦ (fourierCoeff f (↑(n + 2) : ℤ)).im ^ (2 : ℕ) :=
    htail.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ by
      simpa only [pow_two, Complex.normSq_eq_norm_sq] using
        Complex.im_sq_le_normSq (fourierCoeff f (↑(n + 2) : ℤ)))
  apply Summable.even_add_odd
  · simpa [fullCircleTailCoeff, sq_abs] using hre
  · have hindex (k : ℕ) : (2 * k + 1) / 2 + 2 = k + 2 := by omega
    simpa [fullCircleTailCoeff, sq_abs, hindex] using him


/-- The positive-frequency coefficient of the actual synthesized L2 tail is exactly the pair of
real multiplicity-two coefficients used by the decaying model tail. -/
theorem fourierCoeff_positiveTailSynthesize_eq_fullCircleTailCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact)) (k : ℕ) :
    fourierCoeff (CircleFourierL2.positiveTailSynthesize f) (↑(k + 2) : ℤ) =
      (fullCircleTailCoeff f (2 * k) : ℂ) +
        fullCircleTailCoeff f (2 * k + 1) * Complex.I := by
  rw [CircleFourierL2.fourierCoeff_positiveTailSynthesize]
  have hfreq : (2 : ℤ) ≤ ↑(k + 2) := by omega
  rw [ite_eq_left hfreq]
  have heven : (2 * k) / 2 + 2 = k + 2 := by omega
  have hodd : (2 * k + 1) / 2 + 2 = k + 2 := by omega
  rw [fullCircleTailCoeff, ite_eq_left (even_two_mul k), heven]
  rw [fullCircleTailCoeff, ite_eq_right (Nat.not_even_two_mul_add_one k), hodd]
  exact (Complex.re_add_im _).symm

/-- **The exact six-coefficient head of the model expansion.**  The zero mode is affine and each
of the two root-one modes is a combination of `e^t` and `e⁻ᵗ`.

LIMITATION: `u 1` and `u 2` are merely the two supplied real root-one mode coefficients.  This
does not prove that they arise by taking the cosine and sine Fourier coefficients of a harmonic
function on the paper's end. -/
theorem fullCircle_low_mode_expansion {u : ℕ → ℝ → ℝ}
    (h0 : Solves 0 (u 0))
    (h1 : Solves 1 (u 1))
    (h2 : Solves 1 (u 2)) (t : ℝ) :
    u 0 t = u 0 0 + deriv (u 0) 0 * t ∧
    u 1 t = growCoeff 1 (u 1) * Real.exp t + decayCoeff 1 (u 1) * Real.exp (-t) ∧
    u 2 t = growCoeff 1 (u 2) * Real.exp t + decayCoeff 1 (u 2) * Real.exp (-t) := by
  refine ⟨eq_affine h0 t, ?_, ?_⟩
  · simpa [one_mul, neg_one_mul] using eq_comb (c := 1) (by norm_num) h1 t
  · simpa [one_mul, neg_one_mul] using eq_comb (c := 1) (by norm_num) h2 t

/-! ### 8.2 Positive-time smoothing of a supplied square-summable tail

These are fixed-`t`, strictly-positive-time estimates for the flat-circle MODEL.  They close one
specific gap between a supplied square-summable coefficient sequence and the absolute
summability premises used by the tail assembly below.  They make no claim at `t = 0`: for example,
`a k = 1/(k+1)` is square-summable but not absolutely summable, and the root-weighted sequence
does not even tend to zero there.

Nothing in this section constructs Fourier coefficients, proves Parseval from a Sobolev norm,
identifies a series with a harmonic function, proves uniform convergence on `t ≥ epsilon`,
interchanges `deriv` with `tsum`, controls angular/higher derivatives, or establishes the paper's
full `O(e⁻²ᵗ)` geometric remainder.  The missing Fourier-synthesis and conformal-end bridge at
`paper:1361-1385` remains load-bearing.
-/

/-- The reindexed tail root grows at least linearly.

LIMITATION: this is an elementary bound for the enumeration `2,2,3,3,…`, not a spectral estimate
for the paper's surface. -/
theorem fullCircleTailCS_root_lower (k : ℕ) :
    (k : ℝ) / 2 ≤ fullCircleTailCS.root k := by
  rw [fullCircleTailCS_root, fullCircleCS_root]
  have h : k ≤ 2 * ((k + 3 + 1) / 2) := by omega
  have hreal : (k : ℝ) ≤ 2 * (((k + 3 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h
  nlinarith

/-- The reindexed tail root also has a linear upper bound.

LIMITATION: the deliberately loose constant serves only the model summability comparison. -/
theorem fullCircleTailCS_root_upper (k : ℕ) :
    fullCircleTailCS.root k ≤ (k : ℝ) + 2 := by
  rw [fullCircleTailCS_root, fullCircleCS_root]
  have h : (k + 4) / 2 ≤ k + 2 := by omega
  exact_mod_cast h

/-- At every fixed strictly positive cylinder time, the value-decay weights form an `l2`
sequence.

LIMITATION: `0 < t` is load-bearing; the theorem says nothing at the boundary time `t = 0`. -/
theorem summable_fullCircleTail_exp_sq {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦ (Real.exp (-fullCircleTailCS.root k * t)) ^ 2 := by
  have hgeom : Summable fun k : ℕ ↦ Real.exp ((k : ℝ) * (-t)) :=
    Real.summable_exp_nat_mul_iff.mpr (by linarith)
  refine hgeom.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
  rw [pow_two, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hroot := fullCircleTailCS_root_lower k
  nlinarith

/-- At every fixed strictly positive cylinder time, the longitudinal-derivative decay weights
also form an `l2` sequence.

LIMITATION: this is a first longitudinal-derivative weight only; it controls neither angular nor
higher derivatives and has no `t = 0` endpoint conclusion. -/
theorem summable_fullCircleTail_root_mul_exp_sq {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦
      (fullCircleTailCS.root k * Real.exp (-fullCircleTailCS.root k * t)) ^ 2 := by
  have hpow : Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * Real.exp ((k : ℝ) * (-t)) := by
    simpa [mul_comm] using Real.summable_pow_mul_exp_neg_nat_mul 2 ht
  have hgeom : Summable fun k : ℕ ↦ Real.exp ((k : ℝ) * (-t)) :=
    Real.summable_exp_nat_mul_iff.mpr (by linarith)
  have hdom : Summable fun k : ℕ ↦
      8 * ((k : ℝ) ^ 2 + 1) * Real.exp ((k : ℝ) * (-t)) := by
    refine (hpow.add hgeom).mul_left 8 |>.congr ?_
    intro k
    ring
  refine hdom.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
  have hrootLow := fullCircleTailCS_root_lower k
  have hrootUp := fullCircleTailCS_root_upper k
  have hrootNn := fullCircleTailCS.root_nonneg k
  have hknn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : fullCircleTailCS.root k ^ 2 ≤ 8 * ((k : ℝ) ^ 2 + 1) := by
    nlinarith [sq_nonneg ((k : ℝ) - 2 / 7)]
  have hexp : Real.exp (-2 * fullCircleTailCS.root k * t)
      ≤ Real.exp ((k : ℝ) * (-t)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    (fullCircleTailCS.root k * Real.exp (-fullCircleTailCS.root k * t)) ^ 2
        = fullCircleTailCS.root k ^ 2 * Real.exp (-2 * fullCircleTailCS.root k * t) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          ring
    _ ≤ 8 * ((k : ℝ) ^ 2 + 1) * Real.exp ((k : ℝ) * (-t)) :=
      mul_le_mul hsq hexp (Real.exp_nonneg _) (by positivity)

/-- At every fixed strictly positive cylinder time, the second-longitudinal-derivative decay
weights also form an `l2` sequence.  This is the missing second-order scalar weight behind the
flat tail: it is still neither an angular derivative nor a two-dimensional `W^(2,2)` theorem. -/
theorem summable_fullCircleTail_root_sq_mul_exp_sq {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦
      (fullCircleTailCS.root k ^ 2 * Real.exp (-fullCircleTailCS.root k * t)) ^ 2 := by
  have hpow : Summable fun k : ℕ ↦ (k : ℝ) ^ 4 * Real.exp ((k : ℝ) * (-t)) := by
    simpa [mul_comm] using Real.summable_pow_mul_exp_neg_nat_mul 4 ht
  have hgeom : Summable fun k : ℕ ↦ Real.exp ((k : ℝ) * (-t)) :=
    Real.summable_exp_nat_mul_iff.mpr (by linarith)
  have hdom : Summable fun k : ℕ ↦
      128 * ((k : ℝ) ^ 4 + 1) * Real.exp ((k : ℝ) * (-t)) := by
    refine (hpow.add hgeom).mul_left 128 |>.congr ?_
    intro k
    ring
  refine hdom.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
  have hrootLow := fullCircleTailCS_root_lower k
  have hrootUp := fullCircleTailCS_root_upper k
  have hrootNn := fullCircleTailCS.root_nonneg k
  have hknn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hrootSq : fullCircleTailCS.root k ^ 2 ≤ 8 * ((k : ℝ) ^ 2 + 1) := by
    nlinarith [sq_nonneg ((k : ℝ) - 2 / 7)]
  have hrootFourth : fullCircleTailCS.root k ^ 4 ≤ 128 * ((k : ℝ) ^ 4 + 1) := by
    calc
      fullCircleTailCS.root k ^ 4 = (fullCircleTailCS.root k ^ 2) ^ 2 := by ring
      _ ≤ (8 * ((k : ℝ) ^ 2 + 1)) ^ 2 :=
        (sq_le_sq₀ (sq_nonneg _) (by positivity)).mpr hrootSq
      _ ≤ 128 * ((k : ℝ) ^ 4 + 1) := by
        nlinarith [sq_nonneg ((k : ℝ) ^ 2 - 1)]
  have hexp : Real.exp (-2 * fullCircleTailCS.root k * t)
      ≤ Real.exp ((k : ℝ) * (-t)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    (fullCircleTailCS.root k ^ 2 * Real.exp (-fullCircleTailCS.root k * t)) ^ 2
        = fullCircleTailCS.root k ^ 4 * Real.exp (-2 * fullCircleTailCS.root k * t) := by
          rw [mul_pow]
          rw [show (fullCircleTailCS.root k ^ 2) ^ 2 = fullCircleTailCS.root k ^ 4 by ring]
          rw [show Real.exp (-fullCircleTailCS.root k * t) ^ 2 =
            Real.exp (-2 * fullCircleTailCS.root k * t) by
              rw [← Real.exp_nat_mul]
              congr 1
              ring]
    _ ≤ 128 * ((k : ℝ) ^ 4 + 1) * Real.exp ((k : ℝ) * (-t)) :=
      mul_le_mul hrootFourth hexp (Real.exp_nonneg _) (by positivity)

/-- Cauchy--Schwarz turns supplied square-summable coefficients into absolutely summable value
and first-longitudinal-derivative tails at every fixed `t > 0`, with explicit `tsum` bounds.

LIMITATION: `a` is an arbitrary supplied real sequence.  `CircleFourierL2` now obtains
square-summability for the complex coefficients of an actual unweighted `L²` circle slice and its
positive tail, but this theorem still does not construct the real mode reindexing, identify a
weighted Sobolev trace, synthesize a Fourier series, or justify differentiation of a sum. -/
theorem summable_fullCircleTail_from_square_coefficients {a : ℕ → ℝ} {t : ℝ}
    (ha : Summable fun k ↦ |a k| ^ 2) (ht : 0 < t) :
    (Summable fun k ↦ |a k| * Real.exp (-fullCircleTailCS.root k * t)) ∧
    (Summable fun k ↦ fullCircleTailCS.root k * |a k| *
      Real.exp (-fullCircleTailCS.root k * t)) ∧
    (∑' k, |a k| * Real.exp (-fullCircleTailCS.root k * t))
      ≤ (∑' k, |a k| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
        (∑' k, (Real.exp (-fullCircleTailCS.root k * t)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ∧
    (∑' k, fullCircleTailCS.root k * |a k| * Real.exp (-fullCircleTailCS.root k * t))
      ≤ (∑' k, |a k| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
        (∑' k, (fullCircleTailCS.root k *
          Real.exp (-fullCircleTailCS.root k * t)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hholder : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have ha' : Summable fun k ↦ |a k| ^ (2 : ℝ) := by
    simpa [Real.rpow_two] using ha
  have hweight : Summable fun k ↦
      (Real.exp (-fullCircleTailCS.root k * t)) ^ (2 : ℝ) := by
    simpa [Real.rpow_two] using summable_fullCircleTail_exp_sq ht
  have hderivWeight : Summable fun k ↦
      (fullCircleTailCS.root k * Real.exp (-fullCircleTailCS.root k * t)) ^ (2 : ℝ) := by
    simpa [Real.rpow_two] using summable_fullCircleTail_root_mul_exp_sq ht
  have hvalue := summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hholder
    (fun k ↦ abs_nonneg (a k)) (fun _k ↦ Real.exp_nonneg _) ha' hweight
  have hderiv := summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hholder
    (fun k ↦ abs_nonneg (a k))
    (fun k ↦ mul_nonneg (fullCircleTailCS.root_nonneg k) (Real.exp_nonneg _))
    ha' hderivWeight
  have hderivTsum :
      (∑' k, fullCircleTailCS.root k * |a k| * Real.exp (-fullCircleTailCS.root k * t)) =
        ∑' k, |a k| * (fullCircleTailCS.root k *
          Real.exp (-fullCircleTailCS.root k * t)) := tsum_congr fun k ↦ by ring
  refine ⟨hvalue.1, hderiv.1.congr (fun k ↦ by ring), hvalue.2, ?_⟩
  rw [hderivTsum]
  exact hderiv.2

/-- Cauchy--Schwarz also controls the scalar second-longitudinal-derivative weights of a supplied
square-summable tail at every positive time.  It is a one-coordinate estimate only: no angular
weak derivative, two-variable Laplacian, or `W^(2,2)` carrier is asserted. -/
theorem summable_fullCircleTail_second_from_square_coefficients {a : ℕ → ℝ} {t : ℝ}
    (ha : Summable fun k ↦ |a k| ^ 2) (ht : 0 < t) :
    Summable fun k ↦ fullCircleTailCS.root k ^ 2 * |a k| *
      Real.exp (-fullCircleTailCS.root k * t) := by
  have hholder : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have ha' : Summable fun k ↦ |a k| ^ (2 : ℝ) := by
    simpa [Real.rpow_two] using ha
  have hweight : Summable fun k ↦
      (fullCircleTailCS.root k ^ 2 * Real.exp (-fullCircleTailCS.root k * t)) ^ (2 : ℝ) := by
    simpa [Real.rpow_two] using summable_fullCircleTail_root_sq_mul_exp_sq ht
  have hsecond := summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hholder
    (fun k ↦ abs_nonneg (a k))
    (fun k ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) ha' hweight
  exact hsecond.1.congr fun k ↦ by ring

/-- For a supplied family of decaying model ODE modes with square-summable initial coefficients,
the values and longitudinal derivatives are absolutely summable at each fixed `t > 0`.

LIMITATION: the premises do not follow here from a harmonic function or a Sobolev norm, and the
conclusion is not an equality between a Fourier series and such a function. -/
theorem summable_fullCircleTail_mode_values_and_derivs_from_l2
    {u : ℕ → ℝ → ℝ} {t : ℝ}
    (hu : ∀ k, Solves (fullCircleTailCS.root k) (u k))
    (hdata : ∀ k, DataZero 2 (fullCircleTailCS.root k) (u k))
    (ha : Summable fun k ↦ |u k 0| ^ 2) (ht : 0 < t) :
    (Summable fun k ↦ |u k t|) ∧ (Summable fun k ↦ |deriv (u k) t|) := by
  obtain ⟨hvalue, hderiv, -, -⟩ :=
    summable_fullCircleTail_from_square_coefficients (a := fun k ↦ u k 0) ha ht
  refine ⟨hvalue.congr fun k ↦ ?_, hderiv.congr fun k ↦ ?_⟩
  · rw [eq_decay_of_dataZero (fullCircleTailCS_root_pos k) (hu k) (hdata k) t,
      abs_mul, abs_of_pos (Real.exp_pos _)]
  · rw [deriv_eq_decay_of_dataZero (fullCircleTailCS_root_pos k) (hu k) (hdata k) t,
      abs_neg, abs_mul, abs_mul, abs_of_pos (fullCircleTailCS_root_pos k),
      abs_of_pos (Real.exp_pos _)]

/-- A decaying family of flat tail modes with square-summable initial values has absolutely
summable second longitudinal derivatives at every positive time.  This is the scalar radial
second-order portion of the flat model, not a two-dimensional `W^(2,2)` result. -/
theorem summable_fullCircleTail_secondDeriv_from_l2
    {u : ℕ → ℝ → ℝ} {t : ℝ}
    (hu : ∀ k, Solves (fullCircleTailCS.root k) (u k))
    (hdata : ∀ k, DataZero 2 (fullCircleTailCS.root k) (u k))
    (ha : Summable fun k ↦ |u k 0| ^ 2) (ht : 0 < t) :
    Summable fun k ↦ |deriv (deriv (u k)) t| := by
  have hsum := summable_fullCircleTail_second_from_square_coefficients
    (a := fun k ↦ u k 0) ha ht
  exact hsum.congr fun k ↦ by
    symm
    rw [(hu k).2.2, eq_decay_of_dataZero (fullCircleTailCS_root_pos k) (hu k) (hdata k) t,
      abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (Real.exp_pos _)]
    ring

/-- An actual `L²` circle slice supplies the square-summability premise for the decaying
full-circle model tail, once its real Fourier coefficients are identified with the supplied
mode values at `t = 0`.

The equality `hcoeff` is deliberately explicit: this theorem does not derive the harmonic
mode family from a cylinder function, nor does it identify a geometric regular end with the
flat cylinder. -/
theorem summable_fullCircleTail_mode_values_and_derivs_from_circleSlice
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {u : ℕ → ℝ → ℝ} {t : ℝ}
    (hu : ∀ k, Solves (fullCircleTailCS.root k) (u k))
    (hdata : ∀ k, DataZero 2 (fullCircleTailCS.root k) (u k))
    (hcoeff : ∀ k, u k 0 = fullCircleTailCoeff f k) (ht : 0 < t) :
    (Summable fun k ↦ |u k t|) ∧ (Summable fun k ↦ |deriv (u k) t|) := by
  have hsq : Summable fun k ↦ |u k 0| ^ 2 := by
    simpa only [hcoeff] using summable_sq_fullCircleTailCoeff f
  exact summable_fullCircleTail_mode_values_and_derivs_from_l2 hu hdata hsq ht

/-- A weighted square-summability premise with weights at least one supplies the same two
positive-time absolute-summability conclusions.

LIMITATION: no existing bridge in this package derives this premise from the paper's geometric
`W^(2,2)_delta` space or from `BoundaryCircle.Hs`. -/
theorem summable_fullCircleTail_from_weighted_square_coefficients
    {a w : ℕ → ℝ} {t : ℝ} (hw : ∀ k, 1 ≤ w k)
    (ha : Summable fun k ↦ w k * |a k| ^ 2) (ht : 0 < t) :
    (Summable fun k ↦ |a k| * Real.exp (-fullCircleTailCS.root k * t)) ∧
    (Summable fun k ↦ fullCircleTailCS.root k * |a k| *
      Real.exp (-fullCircleTailCS.root k * t)) := by
  have hsquare : Summable fun k ↦ |a k| ^ 2 := by
    refine ha.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
    simpa using mul_le_mul_of_nonneg_right (hw k) (sq_nonneg (|a k|))
  obtain ⟨hvalue, hderiv, -, -⟩ :=
    summable_fullCircleTail_from_square_coefficients hsquare ht
  exact ⟨hvalue, hderiv⟩

/-- Bounded point-evaluation factors preserve the supplied-mode value and longitudinal-derivative
summability at fixed `t > 0`.

LIMITATION: `e` is only a supplied scalar sequence with `|e k| ≤ 1`; this does not construct or
bound actual circle eigenfunctions, synthesize a Fourier series, or interchange `deriv` and
`tsum`. -/
theorem summable_fullCircleTail_mode_times_bounded_eval_from_l2
    {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {t : ℝ}
    (hu : ∀ k, Solves (fullCircleTailCS.root k) (u k))
    (hdata : ∀ k, DataZero 2 (fullCircleTailCS.root k) (u k))
    (he : ∀ k, |e k| ≤ 1)
    (ha : Summable fun k ↦ |u k 0| ^ 2) (ht : 0 < t) :
    (Summable fun k ↦ u k t * e k) ∧
    (Summable fun k ↦ deriv (u k) t * e k) := by
  obtain ⟨hvalue, hderiv⟩ :=
    summable_fullCircleTail_mode_values_and_derivs_from_l2 hu hdata ha ht
  have hvalueAbs : Summable fun k ↦ |u k t * e k| :=
    hvalue.of_nonneg_of_le (fun k ↦ abs_nonneg _) (fun k ↦ by
      rw [abs_mul]
      calc |u k t| * |e k| ≤ |u k t| * 1 :=
            mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)
        _ = |u k t| := mul_one _)
  have hderivAbs : Summable fun k ↦ |deriv (u k) t * e k| :=
    hderiv.of_nonneg_of_le (fun k ↦ abs_nonneg _) (fun k ↦ by
      rw [abs_mul]
      calc |deriv (u k) t| * |e k| ≤ |deriv (u k) t| * 1 :=
            mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)
        _ = |deriv (u k) t| := mul_one _)
  exact ⟨hvalueAbs.of_abs, hderivAbs.of_abs⟩

/-! ## 9. The free direction: `DataZero` is not vacuous -/

theorem solves_expNeg (c : ℝ) : Solves c (fun t ↦ Real.exp (-c * t)) := by
  refine ⟨by fun_prop, ?_, fun t ↦ ?_⟩
  · rw [Indicial.deriv_exp_mul]
    fun_prop
  · rw [Indicial.deriv_exp_mul]
    have h := (Indicial.hasDerivAt_exp_mul (-c) t).const_mul (-c)
    rw [h.deriv]
    ring

theorem growCoeff_expNeg (c : ℝ) : growCoeff c (fun t ↦ Real.exp (-c * t)) = 0 := by
  rw [growCoeff, Indicial.deriv_exp_mul]
  simp

/-- **Above the threshold the decaying coefficient really is free.**  On a mode with `thr ≤ c`
there is a nonzero solution whose asymptotic data vanishes — so `decay_of_data_zero` is not
proving decay of the zero function, and the remainder class `𝓗^{-2}` of the paper is genuinely
nontrivial on those modes. -/
theorem exists_free_decaying {thr c : ℝ} (hc : 0 < c) (hthr : thr ≤ c) :
    ∃ u : ℝ → ℝ, Solves c u ∧ DataZero thr c u ∧ u 0 ≠ 0 ∧
      ∀ t, 0 ≤ t → |u t| ≤ |u 0| * Real.exp (-thr * t) := by
  have hdz : DataZero thr c (fun t ↦ Real.exp (-c * t)) :=
    ⟨growCoeff_expNeg c, fun h ↦ absurd hthr (not_le.2 h)⟩
  exact ⟨fun t ↦ Real.exp (-c * t), solves_expNeg c, hdz, by simp,
    fun t ht ↦ decay_of_data_zero hc (solves_expNeg c) hdz ht⟩

/-! ## 10. The summed gradient, and the assembled cut term -/

/-- Constant multiples of model solutions solve the same model equation. -/
theorem solves_const_mul {a c : ℝ} {u : ℝ → ℝ} (hu : Solves c u) :
    Solves c (fun t ↦ a * u t) := by
  have hderiv : ∀ t, deriv (fun s ↦ a * u s) t = a * deriv u t := fun t ↦
    ((hu.1 t).hasDerivAt.const_mul a).deriv
  have hfun : deriv (fun s ↦ a * u s) = fun t ↦ a * deriv u t := funext hderiv
  refine ⟨hu.1.const_mul a, ?_, ?_⟩
  · rw [hfun]
    exact hu.2.1.const_mul a
  · rw [hfun]
    intro t
    have hsecond : deriv (fun s ↦ a * deriv u s) t = a * deriv (deriv u) t :=
      ((hu.2.1 t).hasDerivAt.const_mul a).deriv
    rw [hsecond, hu.2.2]
    ring

/-- The canonical real multiplicity-two decaying model tail synthesized from an actual
complex `L²` circle slice.  This is an ODE-mode family, not yet a Fourier-series equality on a
cylinder or on the paper's geometric end. -/
def fullCircleTailMode
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    (k : ℕ) (t : ℝ) : ℝ :=
  fullCircleTailCoeff f k * Real.exp (-fullCircleTailCS.root k * t)

theorem growCoeff_const_mul_expNeg (a c : ℝ) :
    growCoeff c (fun t ↦ a * Real.exp (-c * t)) = 0 := by
  have hderiv : deriv (fun t : ℝ ↦ a * Real.exp (-c * t)) 0 =
      a * (-c * Real.exp (-c * 0)) :=
    ((Indicial.hasDerivAt_exp_mul (-c) 0).const_mul a).deriv
  rw [growCoeff, hderiv]
  by_cases hc : c = 0
  · subst c
    simp
  · field_simp
    ring

theorem solves_fullCircleTailMode
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact)) (k : ℕ) :
    Solves (fullCircleTailCS.root k) (fullCircleTailMode f k) := by
  exact solves_const_mul (solves_expNeg (fullCircleTailCS.root k))

theorem dataZero_fullCircleTailMode
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact)) (k : ℕ) :
    DataZero 2 (fullCircleTailCS.root k) (fullCircleTailMode f k) := by
  refine ⟨?_, ?_⟩
  · exact growCoeff_const_mul_expNeg (fullCircleTailCoeff f k) (fullCircleTailCS.root k)
  · intro hlt
    exact False.elim ((not_lt_of_ge (fullCircleTailCS_root_ge_two k)) hlt)

@[simp] theorem fullCircleTailMode_zero
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact)) (k : ℕ) :
    fullCircleTailMode f k 0 = fullCircleTailCoeff f k := by
  simp [fullCircleTailMode]

/-- At every positive cylinder time, the canonical tail made directly from an actual `L²`
circle slice has absolutely summable values and longitudinal derivatives.

The conclusion is still only about the explicitly defined flat-model modes.  Identifying their
sum with a harmonic function, or with a regular end of the paper surface, remains open. -/
theorem summable_fullCircleTailMode_values_and_derivs
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {t : ℝ} (ht : 0 < t) :
    (Summable fun k ↦ |fullCircleTailMode f k t|) ∧

      (Summable fun k ↦ |deriv (fullCircleTailMode f k) t|) := by
  exact summable_fullCircleTail_mode_values_and_derivs_from_circleSlice f
    (solves_fullCircleTailMode f) (dataZero_fullCircleTailMode f)
    (fullCircleTailMode_zero f) ht

/-- The same canonical tail from an actual `L²` circle slice has absolutely summable second
longitudinal derivatives at every positive cylinder time.  This is only the scalar radial
second-order part of the explicitly defined flat model; it neither defines an angular weak
derivative nor identifies a two-dimensional Sobolev or harmonic function. -/
theorem summable_fullCircleTailMode_secondDeriv
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {t : ℝ} (ht : 0 < t) :
    Summable fun k ↦ |deriv (deriv (fullCircleTailMode f k)) t| := by
  have hsq : Summable fun k ↦ |fullCircleTailMode f k 0| ^ 2 := by
    simpa only [fullCircleTailMode_zero] using summable_sq_fullCircleTailCoeff f
  exact summable_fullCircleTail_secondDeriv_from_l2
    (solves_fullCircleTailMode f) (dataZero_fullCircleTailMode f) hsq ht


/-- At nonnegative time, the synthesized positive L2 tail has coefficient `k + 2` equal to the
two canonical real decaying modes combined into one complex Fourier coefficient. -/
theorem fourierCoeff_positiveTailDampedSynthesize_eq_fullCircleTailMode
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    fourierCoeff (CircleFourierL2.positiveTailDampedSynthesize f t ht) (↑(k + 2) : ℤ) =
      (fullCircleTailMode f (2 * k) t : ℂ) +
        fullCircleTailMode f (2 * k + 1) t * Complex.I := by
  rw [CircleFourierL2.fourierCoeff_positiveTailDampedSynthesize,
    CircleFourierL2.positiveTailDampedCoeff]
  have hfreq : (2 : ℤ) ≤ ↑(k + 2) := by omega
  rw [ite_eq_left hfreq]
  have hrootEven : fullCircleTailCS.root (2 * k) = (k + 2 : ℝ) := by
    rw [fullCircleTailCS_root, fullCircleCS_root]
    norm_cast
    omega
  have hrootOdd : fullCircleTailCS.root (2 * k + 1) = (k + 2 : ℝ) := by
    rw [fullCircleTailCS_root, fullCircleCS_root]
    norm_cast
    omega
  have heven : (2 * k) / 2 + 2 = k + 2 := by omega
  have hodd : (2 * k + 1) / 2 + 2 = k + 2 := by omega
  rw [fullCircleTailMode, fullCircleTailMode, hrootEven, hrootOdd]
  rw [fullCircleTailCoeff, ite_eq_left (even_two_mul k), heven]
  rw [fullCircleTailCoeff, ite_eq_right (Nat.not_even_two_mul_add_one k), hodd]
  conv_lhs => rw [← Complex.re_add_im (fourierCoeff f (↑(k + 2) : ℤ))]
  push_cast
  ring

/-- Pairing the real multiplicity-two flat tail reconstructs the complex damped Fourier
coefficient at the corresponding positive frequency. This is an exact algebraic identification
inside the flat circle model, not a geometric-end Fourier expansion. -/
theorem fullCircleTailMode_pair_eq_positiveTailDampedCoeff
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    (t : ℝ) (k : ℕ) :
    (fullCircleTailMode f (2 * k) t : ℂ) +
        fullCircleTailMode f (2 * k + 1) t * Complex.I =
      (Real.exp (-((k + 2 : ℕ) : ℝ) * t) : ℂ) *
        fourierCoeff f (↑(k + 2) : ℤ) := by
  have hrootEven : fullCircleTailCS.root (2 * k) = (k + 2 : ℝ) := by
    rw [fullCircleTailCS_root, fullCircleCS_root]
    norm_cast
    omega
  have hrootOdd : fullCircleTailCS.root (2 * k + 1) = (k + 2 : ℝ) := by
    rw [fullCircleTailCS_root, fullCircleCS_root]
    norm_cast
    omega
  have heven : (2 * k) / 2 + 2 = k + 2 := by omega
  have hodd : (2 * k + 1) / 2 + 2 = k + 2 := by omega
  rw [fullCircleTailMode, fullCircleTailMode, hrootEven, hrootOdd]
  rw [fullCircleTailCoeff, ite_eq_left (even_two_mul k), heven]
  rw [fullCircleTailCoeff, ite_eq_right (Nat.not_even_two_mul_add_one k), hodd]
  conv_rhs => rw [← Complex.re_add_im (fourierCoeff f (↑(k + 2) : ℤ))]
  push_cast
  ring

/-- The paired real full-circle tail synthesizes pointwise to the explicit positive-frequency
Fourier representative. It identifies only the flat model's series, not a harmonic function on a
regular geometric end. -/
theorem positiveTailDampedFourierPointwise_eq_tsum_fullCircleTailMode
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    CircleFourierL2.positiveTailDampedFourierPointwise f t θ =
      ∑' k : ℕ,
        ((fullCircleTailMode f (2 * k) t : ℂ) +
          fullCircleTailMode f (2 * k + 1) t * Complex.I) *
          fourier (↑(k + 2) : ℤ) θ := by
  rw [CircleFourierL2.positiveTailDampedFourierPointwise]
  apply tsum_congr
  intro k
  rw [← fullCircleTailMode_pair_eq_positiveTailDampedCoeff f t k]

/-!
Same warning as in §6: the summability hypothesis is explicit, and here it is the stronger one
`Summable (fun k ↦ √λ_k * |u k 0|)`, because differentiating a mode costs a factor of its indicial
root. -/

theorem abs_deriv_mode_le {X : CrossSection} {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {thr : ℝ}
    (hpos : ∀ k, 0 < X.root k) (hu : ∀ k, Solves (X.root k) (u k))
    (hd : ∀ k, DataZero thr (X.root k) (u k)) (he : ∀ k, |e k| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    |deriv (u k) t * e k| ≤ X.root k * |u k 0| * Real.exp (-thr * t) := by
  rw [abs_mul]
  calc |deriv (u k) t| * |e k| ≤ |deriv (u k) t| * 1 :=
        mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)
    _ = |deriv (u k) t| := mul_one _
    _ ≤ X.root k * |u k 0| * Real.exp (-thr * t) :=
        abs_deriv_le_of_data_zero (hpos k) (hu k) (hd k) ht

theorem summable_deriv_modes {X : CrossSection} {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {thr : ℝ}
    (hpos : ∀ k, 0 < X.root k) (hu : ∀ k, Solves (X.root k) (u k))
    (hd : ∀ k, DataZero thr (X.root k) (u k)) (he : ∀ k, |e k| ≤ 1)
    (hsum : Summable fun k ↦ X.root k * |u k 0|) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun k ↦ deriv (u k) t * e k := by
  have hdom : Summable fun k ↦ X.root k * |u k 0| * Real.exp (-thr * t) := hsum.mul_right _
  have habs : Summable fun k ↦ |deriv (u k) t * e k| :=
    Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) (abs_deriv_mode_le hpos hu hd he ht) hdom
  exact habs.of_abs

/-- **The assembled gradient bound**, at the same rate `thr` and with the constant
`∑' √λ_k |u k 0|`. -/
theorem abs_tsum_deriv_modes_le {X : CrossSection} {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {thr : ℝ}
    (hpos : ∀ k, 0 < X.root k) (hu : ∀ k, Solves (X.root k) (u k))
    (hd : ∀ k, DataZero thr (X.root k) (u k)) (he : ∀ k, |e k| ≤ 1)
    (hsum : Summable fun k ↦ X.root k * |u k 0|) {t : ℝ} (ht : 0 ≤ t) :
    |∑' k, deriv (u k) t * e k| ≤ (∑' k, X.root k * |u k 0|) * Real.exp (-thr * t) := by
  have hdom : Summable fun k ↦ X.root k * |u k 0| * Real.exp (-thr * t) := hsum.mul_right _
  have habs : Summable fun k ↦ |deriv (u k) t * e k| :=
    Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) (abs_deriv_mode_le hpos hu hd he ht) hdom
  have hnorm : Summable fun k ↦ ‖deriv (u k) t * e k‖ := by simpa [Real.norm_eq_abs] using habs
  calc |∑' k, deriv (u k) t * e k| ≤ ∑' k, |deriv (u k) t * e k| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, X.root k * |u k 0| * Real.exp (-thr * t) :=
        Summable.tsum_le_tsum (abs_deriv_mode_le hpos hu hd he ht) habs hdom
    _ = (∑' k, X.root k * |u k 0|) * Real.exp (-thr * t) := tsum_mul_right

/-! ### 10.1 Model-only assembly of the full-circle tail -/

/-- Package the already proved value and longitudinal-derivative estimates for a positive mode
tail, retaining both load-bearing summability hypotheses.

LIMITATION: the theorem bounds the displayed `tsum`s; it does not identify them with a harmonic
function unless a separate Fourier-synthesis theorem supplies that equality. -/
theorem positive_tail_remainder
    {X : CrossSection} {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {thr : ℝ}
    (hpos : ∀ k, 0 < X.root k)
    (hu : ∀ k, Solves (X.root k) (u k))
    (hdata : ∀ k, DataZero thr (X.root k) (u k))
    (he : ∀ k, |e k| ≤ 1)
    (hsum : Summable fun k ↦ |u k 0|)
    (hsum' : Summable fun k ↦ X.root k * |u k 0|)
    {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k ↦ u k t * e k) ∧
    Summable (fun k ↦ deriv (u k) t * e k) ∧
    |∑' k, u k t * e k| ≤ (∑' k, |u k 0|) * Real.exp (-thr * t) ∧
    |∑' k, deriv (u k) t * e k|
      ≤ (∑' k, X.root k * |u k 0|) * Real.exp (-thr * t) := by
  exact ⟨summable_modes hpos hu hdata he hsum ht,
    summable_deriv_modes hpos hu hdata he hsum' ht,
    abs_tsum_modes_le hpos hu hdata he hsum ht,
    abs_tsum_deriv_modes_le hpos hu hdata he hsum' ht⟩

/-- The same flat positive-tail assembly from an arbitrary cylinder slice.  This is useful when
the only available circle-slice control starts strictly inside the end.  It remains an estimate
for supplied separated modes and does not identify either displayed series with a geometric
harmonic function. -/
theorem positive_tail_remainder_from
    {X : CrossSection} {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {thr : ℝ}
    (hpos : ∀ k, 0 < X.root k)
    (hu : ∀ k, Solves (X.root k) (u k))
    (hdata : ∀ k, DataZero thr (X.root k) (u k))
    (he : ∀ k, |e k| ≤ 1)
    {s t : ℝ} (hst : s ≤ t)
    (hsum : Summable fun k ↦ |u k s|)
    (hsum' : Summable fun k ↦ X.root k * |u k s|) :
    Summable (fun k ↦ u k t * e k) ∧
    Summable (fun k ↦ deriv (u k) t * e k) ∧
    |∑' k, u k t * e k| ≤ (∑' k, |u k s|) * Real.exp (-thr * (t - s)) ∧
    |∑' k, deriv (u k) t * e k|
      ≤ (∑' k, X.root k * |u k s|) * Real.exp (-thr * (t - s)) := by
  have hvalueMode : ∀ k, |u k t * e k| ≤ |u k s| * Real.exp (-thr * (t - s)) := by
    intro k
    rw [abs_mul]
    calc
      |u k t| * |e k| ≤ |u k t| * 1 :=
        mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)
      _ = |u k t| := mul_one _
      _ ≤ |u k s| * Real.exp (-thr * (t - s)) :=
        decay_of_data_zero_from (hpos k) (hu k) (hdata k) hst
  have hderivMode : ∀ k, |deriv (u k) t * e k|
      ≤ X.root k * |u k s| * Real.exp (-thr * (t - s)) := by
    intro k
    rw [abs_mul]
    calc
      |deriv (u k) t| * |e k| ≤ |deriv (u k) t| * 1 :=
        mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)
      _ = |deriv (u k) t| := mul_one _
      _ ≤ X.root k * |u k s| * Real.exp (-thr * (t - s)) :=
        abs_deriv_le_of_data_zero_from (hpos k) (hu k) (hdata k) hst
  have hvalueDom : Summable fun k ↦ |u k s| * Real.exp (-thr * (t - s)) :=
    hsum.mul_right _
  have hderivDom : Summable fun k ↦ X.root k * |u k s| * Real.exp (-thr * (t - s)) :=
    hsum'.mul_right _
  have hvalueAbs : Summable fun k ↦ |u k t * e k| :=
    Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) hvalueMode hvalueDom
  have hderivAbs : Summable fun k ↦ |deriv (u k) t * e k| :=
    Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) hderivMode hderivDom
  have hvalueNorm : Summable fun k ↦ ‖u k t * e k‖ := by
    simpa [Real.norm_eq_abs] using hvalueAbs
  have hderivNorm : Summable fun k ↦ ‖deriv (u k) t * e k‖ := by
    simpa [Real.norm_eq_abs] using hderivAbs
  refine ⟨hvalueAbs.of_abs, hderivAbs.of_abs, ?_, ?_⟩
  · calc
      |∑' k, u k t * e k| ≤ ∑' k, |u k t * e k| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hvalueNorm
      _ ≤ ∑' k, |u k s| * Real.exp (-thr * (t - s)) :=
        Summable.tsum_le_tsum hvalueMode hvalueAbs hvalueDom
      _ = (∑' k, |u k s|) * Real.exp (-thr * (t - s)) := tsum_mul_right
  · calc
      |∑' k, deriv (u k) t * e k| ≤ ∑' k, |deriv (u k) t * e k| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hderivNorm
      _ ≤ ∑' k, X.root k * |u k s| * Real.exp (-thr * (t - s)) :=
        Summable.tsum_le_tsum hderivMode hderivAbs hderivDom
      _ = (∑' k, X.root k * |u k s|) * Real.exp (-thr * (t - s)) := tsum_mul_right

/-- **Model full-circle assembly when all six asymptotic data coefficients vanish.**  The affine
zero mode and the two root-one modes vanish identically, while the reindexed positive tail and its
longitudinal derivative are summable and bounded by `e⁻²ᵗ`.

LIMITATION: `hzero_*`, `hcos_data`, `hsin_data`, `htail_data`, and the two summability premises are
explicit inputs.  In particular this theorem does not derive them from membership in
`W^{2,2}_δ(Σ)` and does not construct `Paper1AnalyticInput.q`. -/
theorem fullCircle_data_zero_assembly
    {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ}
    (hzero : Solves 0 (u 0)) (hzero_val : u 0 0 = 0) (hzero_deriv : deriv (u 0) 0 = 0)
    (hcos : Solves 1 (u 1)) (hcos_data : DataZero 2 1 (u 1))
    (hsin : Solves 1 (u 2)) (hsin_data : DataZero 2 1 (u 2))
    (htail : ∀ k, Solves (fullCircleTailCS.root k) (u (k + 3)))
    (htail_data : ∀ k, DataZero 2 (fullCircleTailCS.root k) (u (k + 3)))
    (he : ∀ k, |e k| ≤ 1)
    (hsum : Summable fun k ↦ |u (k + 3) 0|)
    (hsum' : Summable fun k ↦ fullCircleTailCS.root k * |u (k + 3) 0|)
    {t : ℝ} (ht : 0 ≤ t) :
    u 0 t = 0 ∧ u 1 t = 0 ∧ u 2 t = 0 ∧
    Summable (fun k ↦ u (k + 3) t * e (k + 3)) ∧
    Summable (fun k ↦ deriv (u (k + 3)) t * e (k + 3)) ∧
    |∑' k, u (k + 3) t * e (k + 3)|
      ≤ (∑' k, |u (k + 3) 0|) * Real.exp (-2 * t) ∧
    |∑' k, deriv (u (k + 3)) t * e (k + 3)|
      ≤ (∑' k, fullCircleTailCS.root k * |u (k + 3) 0|) * Real.exp (-2 * t) := by
  have htail_assembled := positive_tail_remainder
    (X := fullCircleTailCS) (u := fun k ↦ u (k + 3)) (e := fun k ↦ e (k + 3))
    (thr := 2) fullCircleTailCS_root_pos htail htail_data (fun k ↦ he (k + 3)) hsum hsum' ht
  refine ⟨eq_zero_of_affine_data_zero hzero hzero_val hzero_deriv t,
    eq_zero_of_dataZero_of_lt (by norm_num) hcos hcos_data (by norm_num) t,
    eq_zero_of_dataZero_of_lt (by norm_num) hsin hsin_data (by norm_num) t, ?_⟩
  exact htail_assembled

/-- **The same model assembly for the original full `ℕ`-indexed series.**  Once the first three
modes vanish, each full `tsum` equals its reindexed tail and inherits the `e⁻²ᵗ` value and
longitudinal-derivative bounds.

LIMITATION: summability is proved here from the supplied tail hypotheses, but identification of
this series with a harmonic function on a geometric end still requires the missing Fourier
synthesis and conformal-end bridge. -/
theorem fullCircle_data_zero_full_tsum
    {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ}
    (hzero : Solves 0 (u 0)) (hzero_val : u 0 0 = 0) (hzero_deriv : deriv (u 0) 0 = 0)
    (hcos : Solves 1 (u 1)) (hcos_data : DataZero 2 1 (u 1))
    (hsin : Solves 1 (u 2)) (hsin_data : DataZero 2 1 (u 2))
    (htail : ∀ k, Solves (fullCircleTailCS.root k) (u (k + 3)))
    (htail_data : ∀ k, DataZero 2 (fullCircleTailCS.root k) (u (k + 3)))
    (he : ∀ k, |e k| ≤ 1)
    (hsum : Summable fun k ↦ |u (k + 3) 0|)
    (hsum' : Summable fun k ↦ fullCircleTailCS.root k * |u (k + 3) 0|)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑' k, u k t * e k) = ∑' k, u (k + 3) t * e (k + 3) ∧
    (∑' k, deriv (u k) t * e k) = ∑' k, deriv (u (k + 3)) t * e (k + 3) ∧
    |∑' k, u k t * e k| ≤ (∑' k, |u (k + 3) 0|) * Real.exp (-2 * t) ∧
    |∑' k, deriv (u k) t * e k|
      ≤ (∑' k, fullCircleTailCS.root k * |u (k + 3) 0|) * Real.exp (-2 * t) := by
  obtain ⟨-, -, -, htailSum, htailDerivSum, htailBound, htailDerivBound⟩ :=
    fullCircle_data_zero_assembly hzero hzero_val hzero_deriv hcos hcos_data hsin hsin_data
      htail htail_data he hsum hsum' ht
  have hu0fun : u 0 = 0 := funext (eq_zero_of_affine_data_zero hzero hzero_val hzero_deriv)
  have hu1fun : u 1 = 0 := funext (eq_zero_of_dataZero_of_lt (by norm_num) hcos hcos_data
    (by norm_num))
  have hu2fun : u 2 = 0 := funext (eq_zero_of_dataZero_of_lt (by norm_num) hsin hsin_data
    (by norm_num))
  have hsumFull : Summable (fun k ↦ u k t * e k) :=
    (summable_nat_add_iff 3).mp htailSum
  have hsumDerivFull : Summable (fun k ↦ deriv (u k) t * e k) :=
    (summable_nat_add_iff 3).mp htailDerivSum
  have hhead : ∑ i ∈ Finset.range 3, u i t * e i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by
      have : i < 3 := Finset.mem_range.mp hi
      omega
    rcases hcases with rfl | rfl | rfl <;> simp [hu0fun, hu1fun, hu2fun]
  have hheadDeriv : ∑ i ∈ Finset.range 3, deriv (u i) t * e i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by
      have : i < 3 := Finset.mem_range.mp hi
      omega
    rcases hcases with rfl | rfl | rfl <;> simp [hu0fun, hu1fun, hu2fun]
  have hsplit := hsumFull.sum_add_tsum_nat_add 3
  have hsplitDeriv := hsumDerivFull.sum_add_tsum_nat_add 3
  rw [hhead, zero_add] at hsplit
  rw [hheadDeriv, zero_add] at hsplitDeriv
  exact ⟨hsplit.symm, hsplitDeriv.symm, by rwa [← hsplit], by rwa [← hsplitDeriv]⟩

/-- **The cut term of the assembled sum tends to zero**, under both summability hypotheses.  Read
this as a statement about the two `tsum`s named in it: that they are the restriction of a solution
of the end is the unformalized link named in the header. -/
theorem tendsto_cutTerm_tsum {X : CrossSection} {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {thr : ℝ}
    (hthr : 0 < thr) (hpos : ∀ k, 0 < X.root k) (hu : ∀ k, Solves (X.root k) (u k))
    (hd : ∀ k, DataZero thr (X.root k) (u k)) (he : ∀ k, |e k| ≤ 1)
    (hsum : Summable fun k ↦ |u k 0|) (hsum' : Summable fun k ↦ X.root k * |u k 0|)
    {lam : ℝ → ℝ} (hlam : ∀ t, 0 < lam t) :
    Tendsto (fun t ↦ cutTerm (lam t) (∑' k, u k t * e k) (∑' k, deriv (u k) t * e k))
      atTop (𝓝 0) :=
  tendsto_cutTerm hthr hlam (fun _t ht ↦ abs_tsum_modes_le hpos hu hd he hsum ht)
    (fun _t ht ↦ abs_tsum_deriv_modes_le hpos hu hd he hsum' ht)

/-- The assembled cut term of the canonical real multiplicity-two tail from an actual circle
`L²` slice tends to zero after every strictly positive cylinder slice. The result uses only the
explicit decaying mode family and a supplied positive conformal factor; it does not identify this
model cut term with a geometric end or construct `ExhaustionSetup.decay`. -/
theorem tendsto_cutTerm_fullCircleTailMode_from
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {s : ℝ} (hs : 0 < s) {e : ℕ → ℝ} (he : ∀ k, |e k| ≤ 1)
    {lam : ℝ → ℝ} (hlam : ∀ t, 0 < lam t) :
    Tendsto (fun r ↦ cutTerm (lam (r + s))
      (∑' k, fullCircleTailMode f k (r + s) * e k)
      (∑' k, deriv (fullCircleTailMode f k) (r + s) * e k)) atTop (𝓝 0) := by
  obtain ⟨hvalue, hderiv⟩ := summable_fullCircleTailMode_values_and_derivs f hs
  have hroot : Summable fun k ↦ fullCircleTailCS.root k * |fullCircleTailMode f k s| :=
    hderiv.congr fun k ↦ by
      rw [deriv_eq_decay_of_dataZero (fullCircleTailCS_root_pos k)
          (solves_fullCircleTailMode f k) (dataZero_fullCircleTailMode f k) s,
        eq_decay_of_dataZero (fullCircleTailCS_root_pos k)
          (solves_fullCircleTailMode f k) (dataZero_fullCircleTailMode f k) s,
        abs_neg, abs_mul, abs_mul, abs_of_pos (fullCircleTailCS_root_pos k),
        abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
      ring
  apply tendsto_cutTerm (thr := 2) (by norm_num) (fun r ↦ hlam (r + s))
  · intro r hr
    obtain ⟨-, -, hbound, -⟩ := positive_tail_remainder_from
      fullCircleTailCS_root_pos (solves_fullCircleTailMode f) (dataZero_fullCircleTailMode f)
      he (by linarith : s ≤ r + s) hvalue hroot
    convert hbound using 1
    all_goals ring
  · intro r hr
    obtain ⟨-, -, -, hbound⟩ := positive_tail_remainder_from
      fullCircleTailCS_root_pos (solves_fullCircleTailMode f) (dataZero_fullCircleTailMode f)
      he (by linarith : s ≤ r + s) hvalue hroot
    convert hbound using 1
    all_goals ring

/-! ## 11. The polar dictionary, mode by mode -/

/-- the growing solution on the first angular mode is `r` -/
theorem polar_growMode (t : ℝ) : Real.exp (1 * t) = Real.exp t :=
  congrArg Real.exp (one_mul t)

/-- and the decaying one is `r^{-1}` -/
theorem polar_decayMode (t : ℝ) : Real.exp (-1 * t) = (Real.exp t)⁻¹ := by
  rw [neg_one_mul t, Real.exp_neg]

/-- while the second solution at the double root is `log r` -/
theorem polar_linMode (t : ℝ) : t = Real.log (Real.exp t) := (Real.log_exp t).symm

/-- the assembled decay in the polar variable: `O(r^{-thr})` -/
theorem abs_tsum_modes_polar {X : CrossSection} {u : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {thr : ℝ}
    (hpos : ∀ k, 0 < X.root k) (hu : ∀ k, Solves (X.root k) (u k))
    (hd : ∀ k, DataZero thr (X.root k) (u k)) (he : ∀ k, |e k| ≤ 1)
    (hsum : Summable fun k ↦ |u k 0|) {t : ℝ} (ht : 0 ≤ t) :
    |∑' k, u k t * e k| ≤ (∑' k, |u k 0|) * Real.exp t ^ (-thr) := by
  rw [← exp_neg_mul_eq_rpow]
  exact abs_tsum_modes_le hpos hu hd he hsum ht

end SteklovLean.EndDecay

section AxiomCheck
/-- info: 'SteklovLean.EndDecay.eq_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.eq_comb
/-- info: 'SteklovLean.EndDecay.eq_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.eq_affine
/-- info: 'SteklovLean.EndDecay.eq_zero_of_affine_data_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.eq_zero_of_affine_data_zero
/-- info: 'SteklovLean.EndDecay.eq_zero_of_solves_zero_of_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.eq_zero_of_solves_zero_of_tendsto_zero
/-- info: 'SteklovLean.EndDecay.growCoeff_eq_zero_of_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.growCoeff_eq_zero_of_tendsto_zero
/-- info: 'SteklovLean.EndDecay.eq_zero_of_solves_of_tendsto_zero_of_tendsto_exp_mul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.eq_zero_of_solves_of_tendsto_zero_of_tendsto_exp_mul_zero
/-- info: 'SteklovLean.EndDecay.eq_zero_of_dataZero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.eq_zero_of_dataZero_of_lt
/-- info: 'SteklovLean.EndDecay.decay_of_data_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.decay_of_data_zero
/-- info: 'SteklovLean.EndDecay.abs_deriv_le_of_data_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.abs_deriv_le_of_data_zero
/-- info: 'SteklovLean.EndDecay.decay_polar_of_data_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.decay_polar_of_data_zero
/-- info: 'SteklovLean.EndDecay.abs_grad_le_of_data_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.abs_grad_le_of_data_zero
/-- info: 'SteklovLean.EndDecay.abs_grad_le_of_data_zero_of_conformal_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.abs_grad_le_of_data_zero_of_conformal_lower
/-- info: 'SteklovLean.EndDecay.coordinate_sum_le_of_conformal_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.coordinate_sum_le_of_conformal_lower
/-- info: 'SteklovLean.EndDecay.eventually_conformal_lower_of_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.eventually_conformal_lower_of_tendsto_zero
/-- info: 'SteklovLean.EndDecay.eventually_conformal_lower_of_isBigO_exp_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.eventually_conformal_lower_of_isBigO_exp_neg
/-- info: 'SteklovLean.EndDecay.eventually_abs_grad_le_of_data_zero_of_conformal_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.eventually_abs_grad_le_of_data_zero_of_conformal_asymptotic
/-- info: 'SteklovLean.EndDecay.exists_free_decaying' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.exists_free_decaying
/-- info: 'SteklovLean.EndDecay.solves_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.solves_const_mul
/-- info: 'SteklovLean.EndDecay.fullCircleTailMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleTailMode
/-- info: 'SteklovLean.EndDecay.growCoeff_const_mul_expNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.growCoeff_const_mul_expNeg
/-- info: 'SteklovLean.EndDecay.solves_fullCircleTailMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.solves_fullCircleTailMode
/-- info: 'SteklovLean.EndDecay.dataZero_fullCircleTailMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.dataZero_fullCircleTailMode
/-- info: 'SteklovLean.EndDecay.fullCircleTailMode_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleTailMode_zero
/-- info: 'SteklovLean.EndDecay.summable_fullCircleTailMode_values_and_derivs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_fullCircleTailMode_values_and_derivs
/-- info: 'SteklovLean.EndDecay.summable_fullCircleTailMode_secondDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_fullCircleTailMode_secondDeriv
/-- info: 'SteklovLean.EndDecay.summable_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_modes
/-- info: 'SteklovLean.EndDecay.abs_tsum_modes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.abs_tsum_modes_le
/-- info: 'SteklovLean.EndDecay.summable_deriv_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_deriv_modes
/-- info: 'SteklovLean.EndDecay.abs_tsum_deriv_modes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.abs_tsum_deriv_modes_le
/-- info: 'SteklovLean.EndDecay.cutTerm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.cutTerm_eq
/-- info: 'SteklovLean.EndDecay.cutTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.cutTerm_le
/-- info: 'SteklovLean.EndDecay.tendsto_cutTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.tendsto_cutTerm
/-- info: 'SteklovLean.EndDecay.cutTerm_le_of_data_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.cutTerm_le_of_data_zero
/-- info: 'SteklovLean.EndDecay.tendsto_cutTerm_of_data_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.tendsto_cutTerm_of_data_zero
/-- info: 'SteklovLean.EndDecay.tendsto_cutTerm_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.tendsto_cutTerm_tsum
/-- info: 'SteklovLean.EndDecay.tendsto_cutTerm_fullCircleTailMode_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.tendsto_cutTerm_fullCircleTailMode_from
/-- info: 'SteklovLean.EndDecay.fullCircleCS_dataModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleCS_dataModes
/-- info: 'SteklovLean.EndDecay.fullCircleCS_not_root_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleCS_not_root_pos
/-- info: 'SteklovLean.EndDecay.fullCircleCS_dataDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleCS_dataDim
/-- info: 'SteklovLean.EndDecay.fullCircleTailCS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleTailCS
/-- info: 'SteklovLean.EndDecay.fullCircleTailCS_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleTailCS_root
/-- info: 'SteklovLean.EndDecay.fullCircleTailCS_root_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleTailCS_root_ge_two
/-- info: 'SteklovLean.EndDecay.fullCircleTailCS_root_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleTailCS_root_pos
/-- info: 'SteklovLean.EndDecay.fullCircleTailCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleTailCoeff
/-- info: 'SteklovLean.EndDecay.summable_sq_fullCircleTailCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_sq_fullCircleTailCoeff
/-- info: 'SteklovLean.EndDecay.fourierCoeff_positiveTailSynthesize_eq_fullCircleTailCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fourierCoeff_positiveTailSynthesize_eq_fullCircleTailCoeff
/-- info: 'SteklovLean.EndDecay.fourierCoeff_positiveTailDampedSynthesize_eq_fullCircleTailMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fourierCoeff_positiveTailDampedSynthesize_eq_fullCircleTailMode

/-- info: 'SteklovLean.EndDecay.fullCircleTailMode_pair_eq_positiveTailDampedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleTailMode_pair_eq_positiveTailDampedCoeff

/-- info: 'SteklovLean.EndDecay.positiveTailDampedFourierPointwise_eq_tsum_fullCircleTailMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.positiveTailDampedFourierPointwise_eq_tsum_fullCircleTailMode

/-- info: 'SteklovLean.EndDecay.fullCircle_low_mode_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircle_low_mode_expansion
/-- info: 'SteklovLean.EndDecay.fullCircleTailCS_root_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleTailCS_root_lower
/-- info: 'SteklovLean.EndDecay.fullCircleTailCS_root_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleTailCS_root_upper
/-- info: 'SteklovLean.EndDecay.summable_fullCircleTail_exp_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_fullCircleTail_exp_sq
/-- info: 'SteklovLean.EndDecay.summable_fullCircleTail_root_mul_exp_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_fullCircleTail_root_mul_exp_sq
/-- info: 'SteklovLean.EndDecay.summable_fullCircleTail_root_sq_mul_exp_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_fullCircleTail_root_sq_mul_exp_sq
/-- info: 'SteklovLean.EndDecay.summable_fullCircleTail_from_square_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_fullCircleTail_from_square_coefficients
/-- info: 'SteklovLean.EndDecay.summable_fullCircleTail_second_from_square_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_fullCircleTail_second_from_square_coefficients
/-- info: 'SteklovLean.EndDecay.summable_fullCircleTail_mode_values_and_derivs_from_l2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_fullCircleTail_mode_values_and_derivs_from_l2
/-- info: 'SteklovLean.EndDecay.summable_fullCircleTail_secondDeriv_from_l2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_fullCircleTail_secondDeriv_from_l2
/-- info: 'SteklovLean.EndDecay.summable_fullCircleTail_mode_values_and_derivs_from_circleSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_fullCircleTail_mode_values_and_derivs_from_circleSlice
/-- info: 'SteklovLean.EndDecay.summable_fullCircleTail_from_weighted_square_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_fullCircleTail_from_weighted_square_coefficients
/-- info: 'SteklovLean.EndDecay.summable_fullCircleTail_mode_times_bounded_eval_from_l2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.summable_fullCircleTail_mode_times_bounded_eval_from_l2
/-- info: 'SteklovLean.EndDecay.positive_tail_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.positive_tail_remainder
/-- info: 'SteklovLean.EndDecay.fullCircle_data_zero_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircle_data_zero_assembly
/-- info: 'SteklovLean.EndDecay.fullCircle_data_zero_full_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircle_data_zero_full_tsum
/-- info: 'SteklovLean.EndDecay.eq_decay_of_dataZero_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.eq_decay_of_dataZero_from
/-- info: 'SteklovLean.EndDecay.decay_of_data_zero_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.decay_of_data_zero_from
/-- info: 'SteklovLean.EndDecay.abs_deriv_le_of_data_zero_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.abs_deriv_le_of_data_zero_from
/-- info: 'SteklovLean.EndDecay.positive_tail_remainder_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.positive_tail_remainder_from
/-- info: 'SteklovLean.EndDecay.fullCircleTailCoeff_pair_eq_fourierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndDecay.fullCircleTailCoeff_pair_eq_fourierCoeff
end AxiomCheck
