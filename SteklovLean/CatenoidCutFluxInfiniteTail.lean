module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidCutFluxRepIndependence
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Infinite-Fourier-tail representative independence of the geometric cut-flux (field 6, `om`)

**Scope, stated before any declaration.**  `SteklovLean.CatenoidCutFluxRepIndependence` proved
representative independence of the geometric cut-flux `catenoidCutFlux` for same-data catenoid
fields differing by a **single** admissible decaying higher mode `decayMode k α β`
(`catenoidCutFlux_representative_independence`), equivalently by any *finite* superposition of such
modes.  The residual it explicitly left (ledger row 6,
`next_closure_theorem: catenoidCutFlux_representative_independence_infinite_fourier_tail`) was the
**infinite** Fourier tail: interchanging the `L²`-`HasSum` mode synthesis with the cut-flux
`θ`-integral and the `R → ∞` limit — a genuine dominated-convergence argument on the weighted tail.

This file closes that interchange for the class of **admissible convergent tails**
`AdmissibleTail`: an infinite sequence of decaying higher modes `decayMode (k j) (α j) (β j)`,
`k j ≥ 2`, whose coefficients decay fast enough that the weighted sum
`∑ j, (k j)·exp(-(k j)σ₀)·(|α j| + |β j|)` converges for some margin `σ₀`.  This is exactly the
summable domination that makes the tail, its termwise `σ`-derivative, and the cut-flux integrand
genuine uniformly/`L¹`-dominated series; the interchange is then Mathlib's
`hasDerivAt_tsum_of_isPreconnected` (termwise differentiation, step (i)) followed by
`intervalIntegral.hasSum_integral_of_dominated_convergence` (`∑'`–`∫` exchange, step (ii)).

## What is proved

* `tailField T σ θ = ∑' j, decayMode (T.k j) (T.α j) (T.β j) σ θ` — the genuine infinite Fourier
  tail, its slice value (`hasSum_tailField_val`, `continuous_tailField_val`) and its termwise
  `σ`-derivative (`hasDerivAt_tailField_σ`, `hasSum_tailField_deriv`, `continuous_tailField_deriv`)
  as convergent `HasSum` series at every cut radius `R > σ₀`.
* `catenoidCutFlux_fixed_tailField_hasSum` — **the interchange**: for a fixed field `W` with
  continuous slice value and slice derivative at `R`, the cut-flux against the infinite tail is the
  `HasSum` of the per-mode cut-fluxes, `HasSum (fun j => catenoidCutFlux W (decayMode …) R)
  (catenoidCutFlux W (tailField T) R)`, by dominated convergence.
* `catenoidCutFlux_headField_tailField`, `catenoidCutFlux_tailField_tailField` — head–tail and
  tail–tail cut-flux against an **infinite** tail vanish at every `R > σ₀` (the `HasSum` of the
  per-mode vanishing lemmas, all `0`).
* `catenoidCutFlux_representative_independence_infinite_fourier_tail` — representative independence
  for same-data fields perturbed by admissible **infinite** Fourier tails; and
  `paper1_cut_flux_limit_eq_endAsymptoticData_omega_infinite_fourier_tail` — its `R → ∞` cut-limit
  equals the transported symplectic form `catenoidAdataOmega`.

**LIMITATION (the exact remaining residual, before the results).**  The tail class handled here is
the *admissible convergent* one (summable weighted domination `AdmissibleTail.hsum`), which is
genuinely infinite (`witnessTail` below has a nonzero coefficient at every frequency and is exhibited
via `catenoidCutFlux_representative_independence_infinite_fourier_tail_nonvacuous`).  What is **not**
proved here is that *every* same-data weak-`W²·²` field decomposes as a head representative plus such
an admissible convergent tail — that abstract regularity/decomposition (elliptic regularity + mode
decay giving the summable domination) is a separate theorem, so row 6 stays `reduction` with its
residual narrowed to exactly that decomposition.  Nothing is faked: `decayMode` is a genuine
harmonic mode (`catLap2_decayMode`), the interchange is a real dominated-convergence argument (no
summability-free `∑'`), the tails carry no `n = 0, 1` data (same six coefficients), and
`catenoidCutFlux_zero_mode_pair_ne_zero` exhibits a nonzero flux.
-/

open Real intervalIntegral MeasureTheory Filter Topology Set
open scoped Real

noncomputable section

namespace SteklovLean.CatenoidCutFluxInfiniteTail

open SteklovLean.EndAsymptoticData
open SteklovLean.FlatEndDataMap
open SteklovLean.CatenoidHarmonicEndData
open SteklovLean.CatenoidFourierSynthesis
open SteklovLean.CatenoidCutFlux
open SteklovLean.CatenoidCutFluxRepIndependence

/-! ## Part 1 — the admissible convergent tail and its summable domination -/

/-- **An admissible convergent Fourier tail.**  An infinite sequence of decaying higher modes
`decayMode (k j) (α j) (β j)` of angular frequency `k j ≥ 2`, whose coefficients decay fast enough
that the weighted sum `∑ j, (k j)·exp(-(k j)σ₀)·(|α j| + |β j|)` converges for a margin `σ₀`.  This
summable domination is exactly the dominated-convergence hypothesis for the interchange. -/
structure AdmissibleTail where
  /-- The angular frequencies of the tail modes (each `≥ 2`, so above the head modes `0, 1`). -/
  k : ℕ → ℤ
  /-- The cosine coefficients of the tail modes. -/
  α : ℕ → ℝ
  /-- The sine coefficients of the tail modes. -/
  β : ℕ → ℝ
  /-- The convergence margin: the tail is admissible on `{σ > σ₀}`. -/
  σ₀ : ℝ
  /-- Each tail frequency is at least `2` (above the head frequencies `0, 1`). -/
  hk : ∀ j, 2 ≤ k j
  /-- The summable weighted domination pinning the tail as an admissible (weighted-`L²`/decay)
  convergent series. -/
  hsum : Summable fun j => (k j : ℝ) * Real.exp (-(k j : ℝ) * σ₀) * (|α j| + |β j|)

variable (T : AdmissibleTail)

/-- The **infinite Fourier tail**: the pointwise sum of the admissible decaying higher modes. -/
def tailField : ℝ → ℝ → ℝ := fun σ θ => ∑' j, decayMode (T.k j) (T.α j) (T.β j) σ θ

/-- Each tail frequency is a positive real. -/
theorem tail_k_pos (j : ℕ) : (0 : ℝ) < (T.k j : ℝ) := by
  have : (0 : ℤ) < T.k j := by have := T.hk j; omega
  exact_mod_cast this

/-- The `exp`-decay bound is monotone in the exponent: for `σ₀ ≤ y`, `exp(-(k j)·y) ≤ exp(-(k j)·σ₀)`. -/
theorem tail_exp_le {y : ℝ} (j : ℕ) (hy : T.σ₀ ≤ y) :
    Real.exp (-(T.k j : ℝ) * y) ≤ Real.exp (-(T.k j : ℝ) * T.σ₀) := by
  apply Real.exp_le_exp.mpr
  have hk := (tail_k_pos T j).le
  nlinarith [tail_k_pos T j]

/-- Absolute-value bound on a tail mode at any `y ≥ σ₀`, dominated by the summand of `hsum`. -/
theorem abs_decayMode_le {y θ : ℝ} (j : ℕ) (hy : T.σ₀ ≤ y) :
    |decayMode (T.k j) (T.α j) (T.β j) y θ|
      ≤ (T.k j : ℝ) * Real.exp (-(T.k j : ℝ) * T.σ₀) * (|T.α j| + |T.β j|) := by
  have hexp : Real.exp (-(T.k j : ℝ) * y) ≤ Real.exp (-(T.k j : ℝ) * T.σ₀) := tail_exp_le T j hy
  have hk1 : (1 : ℝ) ≤ (T.k j : ℝ) := by
    have : (1 : ℤ) ≤ T.k j := by have := T.hk j; omega
    exact_mod_cast this
  have hang : |T.α j * Real.cos ((T.k j : ℝ) * θ) + T.β j * Real.sin ((T.k j : ℝ) * θ)|
      ≤ |T.α j| + |T.β j| := by
    calc |T.α j * Real.cos ((T.k j : ℝ) * θ) + T.β j * Real.sin ((T.k j : ℝ) * θ)|
        ≤ |T.α j * Real.cos ((T.k j : ℝ) * θ)| + |T.β j * Real.sin ((T.k j : ℝ) * θ)| :=
          abs_add_le _ _
      _ = |T.α j| * |Real.cos ((T.k j : ℝ) * θ)| + |T.β j| * |Real.sin ((T.k j : ℝ) * θ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |T.α j| * 1 + |T.β j| * 1 := by
          gcongr <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _]
      _ = |T.α j| + |T.β j| := by ring
  rw [decayMode, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(T.k j : ℝ) * y)
          * |T.α j * Real.cos ((T.k j : ℝ) * θ) + T.β j * Real.sin ((T.k j : ℝ) * θ)|
      ≤ Real.exp (-(T.k j : ℝ) * T.σ₀) * (|T.α j| + |T.β j|) :=
        mul_le_mul hexp hang (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ (T.k j : ℝ) * Real.exp (-(T.k j : ℝ) * T.σ₀) * (|T.α j| + |T.β j|) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hk1

/-- Absolute-value bound on the `σ`-derivative of a tail mode at any `y ≥ σ₀`, dominated by the
summand of `hsum`. -/
theorem abs_deriv_decayMode_le {y θ : ℝ} (j : ℕ) (hy : T.σ₀ ≤ y) :
    |deriv (fun σ => decayMode (T.k j) (T.α j) (T.β j) σ θ) y|
      ≤ (T.k j : ℝ) * Real.exp (-(T.k j : ℝ) * T.σ₀) * (|T.α j| + |T.β j|) := by
  have hexp : Real.exp (-(T.k j : ℝ) * y) ≤ Real.exp (-(T.k j : ℝ) * T.σ₀) := tail_exp_le T j hy
  have hang : |T.α j * Real.cos ((T.k j : ℝ) * θ) + T.β j * Real.sin ((T.k j : ℝ) * θ)|
      ≤ |T.α j| + |T.β j| := by
    calc |T.α j * Real.cos ((T.k j : ℝ) * θ) + T.β j * Real.sin ((T.k j : ℝ) * θ)|
        ≤ |T.α j * Real.cos ((T.k j : ℝ) * θ)| + |T.β j * Real.sin ((T.k j : ℝ) * θ)| :=
          abs_add_le _ _
      _ = |T.α j| * |Real.cos ((T.k j : ℝ) * θ)| + |T.β j| * |Real.sin ((T.k j : ℝ) * θ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |T.α j| * 1 + |T.β j| * 1 := by
          gcongr <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _]
      _ = |T.α j| + |T.β j| := by ring
  rw [deriv_decayMode_σ]
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (tail_k_pos T j), abs_of_pos (Real.exp_pos _)]
  calc (T.k j : ℝ) * Real.exp (-(T.k j : ℝ) * y)
          * |T.α j * Real.cos ((T.k j : ℝ) * θ) + T.β j * Real.sin ((T.k j : ℝ) * θ)|
      ≤ (T.k j : ℝ) * Real.exp (-(T.k j : ℝ) * T.σ₀) * (|T.α j| + |T.β j|) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hexp (tail_k_pos T j).le) hang (abs_nonneg _)
          (mul_nonneg (tail_k_pos T j).le (Real.exp_pos _).le)

/-! ## Part 2 — the tail slice value and slice `σ`-derivative as convergent `HasSum` series -/

/-- At every cut radius `R > σ₀` the tail-mode slice values are summable (dominated by `hsum`). -/
theorem summable_tailField_val {R θ : ℝ} (hR : T.σ₀ < R) :
    Summable (fun j => decayMode (T.k j) (T.α j) (T.β j) R θ) :=
  Summable.of_norm_bounded T.hsum (fun j => by
    rw [Real.norm_eq_abs]; exact abs_decayMode_le T j hR.le)

/-- The tail slice value is the `HasSum` of its modes' slice values at every `R > σ₀`. -/
theorem hasSum_tailField_val {R θ : ℝ} (hR : T.σ₀ < R) :
    HasSum (fun j => decayMode (T.k j) (T.α j) (T.β j) R θ) (tailField T R θ) :=
  (summable_tailField_val T hR).hasSum

/-- The tail slice value is continuous in `θ` at every `R > σ₀` (uniform convergence). -/
theorem continuous_tailField_val {R : ℝ} (hR : T.σ₀ < R) :
    Continuous (fun θ => tailField T R θ) :=
  continuous_tsum (fun j => continuous_decayMode_val (T.k j) (T.α j) (T.β j) R) T.hsum
    (fun j θ => by rw [Real.norm_eq_abs]; exact abs_decayMode_le T j hR.le)

/-- **Termwise `σ`-differentiation of the tail (interchange step (i)).**  For `R > σ₀` the tail slice
`σ ↦ tailField T σ θ` is differentiable at `R`, with derivative the sum of the per-mode derivatives —
via `hasDerivAt_tsum_of_isPreconnected` on the open set `{σ > σ₀}`, dominated by `hsum`. -/
theorem hasDerivAt_tailField_σ {R θ : ℝ} (hR : T.σ₀ < R) :
    HasDerivAt (fun σ => tailField T σ θ)
      (∑' j, deriv (fun σ => decayMode (T.k j) (T.α j) (T.β j) σ θ) R) R :=
  hasDerivAt_tsum_of_isPreconnected (u := fun j =>
        (T.k j : ℝ) * Real.exp (-(T.k j : ℝ) * T.σ₀) * (|T.α j| + |T.β j|))
    T.hsum isOpen_Ioi isPreconnected_Ioi
    (g := fun n σ => decayMode (T.k n) (T.α n) (T.β n) σ θ)
    (fun n y _ => (differentiableAt_decayMode_σ (T.k n) (T.α n) (T.β n) θ y).hasDerivAt)
    (fun n y hy => by rw [Real.norm_eq_abs]; exact abs_deriv_decayMode_le T n (le_of_lt hy))
    (mem_Ioi.mpr hR) (summable_tailField_val T hR) (mem_Ioi.mpr hR)

/-- The tail slice `σ`-derivative at `R > σ₀` is the `HasSum` of the per-mode slice derivatives. -/
theorem hasSum_tailField_deriv {R θ : ℝ} (hR : T.σ₀ < R) :
    HasSum (fun j => deriv (fun σ => decayMode (T.k j) (T.α j) (T.β j) σ θ) R)
      (deriv (fun σ => tailField T σ θ) R) := by
  have hsummable : Summable (fun j => deriv (fun σ => decayMode (T.k j) (T.α j) (T.β j) σ θ) R) :=
    Summable.of_norm_bounded T.hsum (fun j => by
      rw [Real.norm_eq_abs]; exact abs_deriv_decayMode_le T j hR.le)
  rw [(hasDerivAt_tailField_σ T hR).deriv]
  exact hsummable.hasSum

/-- The tail slice `σ`-derivative is continuous in `θ` at every `R > σ₀`. -/
theorem continuous_tailField_deriv {R : ℝ} (hR : T.σ₀ < R) :
    Continuous (fun θ => deriv (fun σ => tailField T σ θ) R) := by
  have hfun : (fun θ => deriv (fun σ => tailField T σ θ) R)
      = fun θ => ∑' j, deriv (fun σ => decayMode (T.k j) (T.α j) (T.β j) σ θ) R := by
    funext θ; exact (hasDerivAt_tailField_σ T hR).deriv
  rw [hfun]
  refine continuous_tsum (fun j => ?_) T.hsum (fun j θ => by
    rw [Real.norm_eq_abs]; exact abs_deriv_decayMode_le T j hR.le)
  simp only [deriv_decayMode_σ]; fun_prop

/-- The tail slice is differentiable at every `R > σ₀`. -/
theorem differentiableAt_tailField_σ {R θ : ℝ} (hR : T.σ₀ < R) :
    DifferentiableAt ℝ (fun σ => tailField T σ θ) R :=
  (hasDerivAt_tailField_σ T hR).differentiableAt

/-! ## Part 3 — the cut-flux/`∑'` interchange by dominated convergence -/

/-- **The infinite-tail cut-flux interchange (steps (i)–(ii)).**  For a fixed field `W` whose slice
value and slice `σ`-derivative at `R` are continuous in `θ`, the geometric cut-flux of `W` against
the infinite admissible tail `tailField T` (at any `R > σ₀`) is the **`HasSum` of the per-mode
cut-fluxes**.  This is a genuine dominated-convergence argument: the cut-flux integrand of `W`
against the whole tail is the pointwise `HasSum` of the per-mode integrands
(`hasSum_tailField_val`, `hasSum_tailField_deriv`), dominated uniformly in `θ` by the summable
sequence `2·(T.k j)·exp(-(T.k j)σ₀)·(|α j| + |β j|)` times the continuous factor
`|W R θ| + |∂σ W R θ|`; `intervalIntegral.hasSum_integral_of_dominated_convergence` then exchanges
the sum with the `θ`-integral. -/
theorem catenoidCutFlux_fixed_tailField_hasSum
    (W : ℝ → ℝ → ℝ) {R : ℝ} (hR : T.σ₀ < R)
    (hWval : Continuous (fun θ => W R θ))
    (hWder : Continuous (fun θ => deriv (fun σ => W σ θ) R)) :
    HasSum (fun j => catenoidCutFlux W (decayMode (T.k j) (T.α j) (T.β j)) R)
      (catenoidCutFlux W (tailField T) R) := by
  set F : ℕ → ℝ → ℝ := fun j θ =>
    decayMode (T.k j) (T.α j) (T.β j) R θ * deriv (fun σ => W σ θ) R
      - W R θ * deriv (fun σ => decayMode (T.k j) (T.α j) (T.β j) σ θ) R with hFdef
  set f : ℝ → ℝ := fun θ =>
    tailField T R θ * deriv (fun σ => W σ θ) R - W R θ * deriv (fun σ => tailField T σ θ) R with hfdef
  have hFint : (fun j => catenoidCutFlux W (decayMode (T.k j) (T.α j) (T.β j)) R)
      = fun j => ∫ θ in (0:ℝ)..(2 * Real.pi), F j θ := by
    funext j; rw [catenoidCutFlux]
  have hfint : catenoidCutFlux W (tailField T) R = ∫ θ in (0:ℝ)..(2 * Real.pi), f θ := by
    rw [catenoidCutFlux]
  rw [hFint, hfint]
  set c : ℕ → ℝ := fun j => (T.k j : ℝ) * Real.exp (-(T.k j : ℝ) * T.σ₀) * (|T.α j| + |T.β j|) with hcdef
  set P : ℝ → ℝ := fun θ => |W R θ| + |deriv (fun σ => W σ θ) R| with hPdef
  set bound : ℕ → ℝ → ℝ := fun j θ => (c j + c j) * P θ with hbounddef
  apply intervalIntegral.hasSum_integral_of_dominated_convergence bound
  · -- each integrand is (a.e.-strongly) measurable
    intro j
    apply Continuous.aestronglyMeasurable
    have h2 : Continuous (fun θ => deriv (fun σ => decayMode (T.k j) (T.α j) (T.β j) σ θ) R) := by
      simp only [deriv_decayMode_σ]; fun_prop
    have h1 : Continuous (fun θ => decayMode (T.k j) (T.α j) (T.β j) R θ) :=
      continuous_decayMode_val (T.k j) (T.α j) (T.β j) R
    rw [hFdef]; fun_prop
  · -- domination bound
    intro j
    refine ae_of_all _ (fun θ _ => ?_)
    rw [hFdef, hbounddef, Real.norm_eq_abs]
    have hb1 : |decayMode (T.k j) (T.α j) (T.β j) R θ| ≤ c j := abs_decayMode_le T j hR.le
    have hb2 : |deriv (fun σ => decayMode (T.k j) (T.α j) (T.β j) σ θ) R| ≤ c j :=
      abs_deriv_decayMode_le T j hR.le
    have hc0 : 0 ≤ c j := le_trans (abs_nonneg _) hb1
    calc |decayMode (T.k j) (T.α j) (T.β j) R θ * deriv (fun σ => W σ θ) R
            - W R θ * deriv (fun σ => decayMode (T.k j) (T.α j) (T.β j) σ θ) R|
        ≤ |decayMode (T.k j) (T.α j) (T.β j) R θ * deriv (fun σ => W σ θ) R|
            + |W R θ * deriv (fun σ => decayMode (T.k j) (T.α j) (T.β j) σ θ) R| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ = |decayMode (T.k j) (T.α j) (T.β j) R θ| * |deriv (fun σ => W σ θ) R|
            + |W R θ| * |deriv (fun σ => decayMode (T.k j) (T.α j) (T.β j) σ θ) R| := by
          rw [abs_mul, abs_mul]
      _ ≤ c j * |deriv (fun σ => W σ θ) R| + |W R θ| * c j := by gcongr
      _ ≤ (c j + c j) * P θ := by
          rw [hPdef]
          nlinarith [mul_nonneg hc0 (abs_nonneg (W R θ)),
            mul_nonneg hc0 (abs_nonneg (deriv (fun σ => W σ θ) R))]
  · -- the bound is summable in j
    refine ae_of_all _ (fun θ _ => ?_)
    rw [hbounddef]
    exact (T.hsum.add T.hsum).mul_right (P θ)
  · -- the summed bound is interval-integrable
    have hrw : (fun θ => ∑' j, bound j θ) = fun θ => (∑' j, (c j + c j)) * P θ := by
      funext θ; rw [hbounddef]; exact tsum_mul_right
    rw [hrw, hPdef]
    exact (by fun_prop : Continuous fun θ => (∑' j, (c j + c j)) * (|W R θ| + |deriv (fun σ => W σ θ) R|)).intervalIntegrable _ _
  · -- pointwise HasSum of the integrands
    refine ae_of_all _ (fun θ _ => ?_)
    rw [hFdef, hfdef]
    have hval := (hasSum_tailField_val T hR (θ := θ)).mul_right (deriv (fun σ => W σ θ) R)
    have hder := (hasSum_tailField_deriv T hR (θ := θ)).mul_left (W R θ)
    exact hval.sub hder

/-! ## Part 4 — head–tail and tail–tail cut-flux against an infinite tail vanish -/

/-- **Head–tail cut-flux against an infinite tail vanishes.**  At every `R > σ₀` the geometric
cut-flux of a head representative against the whole infinite admissible tail is `0`: each per-mode
head–tail cut-flux is `0` (`catenoidCutFlux_headField_decayMode`, angular orthogonality of
frequencies `≥ 2` against the head frequencies `0, 1`), so the `HasSum` of the interchange is a sum
of zeros. -/
theorem catenoidCutFlux_headField_tailField
    (a₀ b₀ a₁ c₁ at₁ ct₁ : ℝ) {R : ℝ} (hR : T.σ₀ < R) :
    catenoidCutFlux (headField a₀ b₀ a₁ c₁ at₁ ct₁) (tailField T) R = 0 := by
  have hWder : Continuous (fun θ => deriv (fun σ => headField a₀ b₀ a₁ c₁ at₁ ct₁ σ θ) R) := by
    simp only [deriv_headField_σ]; fun_prop
  have hHS := catenoidCutFlux_fixed_tailField_hasSum T (headField a₀ b₀ a₁ c₁ at₁ ct₁) hR
    (continuous_headField_val a₀ b₀ a₁ c₁ at₁ ct₁ R) hWder
  have hz : (fun j => catenoidCutFlux (headField a₀ b₀ a₁ c₁ at₁ ct₁)
      (decayMode (T.k j) (T.α j) (T.β j)) R) = fun _ => 0 := by
    funext j
    exact catenoidCutFlux_headField_decayMode a₀ b₀ a₁ c₁ at₁ ct₁ (T.hk j) (T.α j) (T.β j) R
  rw [hz] at hHS
  exact hHS.unique hasSum_zero

/-- **Tail–tail cut-flux of two infinite tails vanishes.**  At every `R` exceeding both convergence
margins the geometric cut-flux of two infinite admissible tails is `0`: expanding the second slot by
the interchange, each `catenoidCutFlux (tailField T) (decayMode …)` is (by antisymmetry and a second
interchange on the first slot) a sum of per-mode tail–tail cut-fluxes, all `0`
(`catenoidCutFlux_decayMode_decayMode`). -/
theorem catenoidCutFlux_tailField_tailField (T' : AdmissibleTail) {R : ℝ}
    (hR : T.σ₀ < R) (hR' : T'.σ₀ < R) :
    catenoidCutFlux (tailField T) (tailField T') R = 0 := by
  have hHS := catenoidCutFlux_fixed_tailField_hasSum T' (tailField T) hR'
    (continuous_tailField_val T hR) (continuous_tailField_deriv T hR)
  have hz : (fun j => catenoidCutFlux (tailField T)
      (decayMode (T'.k j) (T'.α j) (T'.β j)) R) = fun _ => 0 := by
    funext j
    rw [catenoidCutFlux_swap (decayMode (T'.k j) (T'.α j) (T'.β j)) (tailField T) R]
    have hWder_j : Continuous
        (fun θ => deriv (fun σ => decayMode (T'.k j) (T'.α j) (T'.β j) σ θ) R) := by
      simp only [deriv_decayMode_σ]; fun_prop
    have hHS2 := catenoidCutFlux_fixed_tailField_hasSum T
      (decayMode (T'.k j) (T'.α j) (T'.β j)) hR
      (continuous_decayMode_val (T'.k j) (T'.α j) (T'.β j) R) hWder_j
    have hz2 : (fun i => catenoidCutFlux (decayMode (T'.k j) (T'.α j) (T'.β j))
        (decayMode (T.k i) (T.α i) (T.β i)) R) = fun _ => 0 := by
      funext i
      exact catenoidCutFlux_decayMode_decayMode (T'.hk j) (T.hk i)
        (T'.α j) (T'.β j) (T.α i) (T.β i) R
    rw [hz2] at hHS2
    rw [hHS2.unique hasSum_zero, neg_zero]
  rw [hz] at hHS
  exact hHS.unique hasSum_zero

/-! ## Part 5 — representative independence for infinite Fourier tails -/

/-- **Representative independence of the geometric cut-flux for infinite Fourier tails (field 6,
`om`).**  For same-data catenoid fields — head representatives `headField _` perturbed by admissible
**infinite** Fourier tails `tailField T`, `tailField T'` (each an `L²`-convergent superposition of
decaying higher modes of frequency `≥ 2`, carrying no `n = 0, 1` data, hence realising the *same* six
coefficients) — the geometric cut-flux over `{σ = R} × S¹` equals the head–head cut-flux at every cut
radius `R` exceeding both convergence margins.  The infinite higher-mode Wronskian cut-flux drops out
entirely by the dominated-convergence interchange (`catenoidCutFlux_headField_tailField`,
`catenoidCutFlux_tailField_tailField`) and bilinearity. -/
theorem catenoidCutFlux_representative_independence_infinite_fourier_tail
    (a₀ b₀ a₁ c₁ at₁ ct₁ A₀ B₀ A₁ C₁ At₁ Ct₁ : ℝ) (T' : AdmissibleTail) {R : ℝ}
    (hR : T.σ₀ < R) (hR' : T'.σ₀ < R) :
    catenoidCutFlux
        (fun σ θ => headField a₀ b₀ a₁ c₁ at₁ ct₁ σ θ + tailField T σ θ)
        (fun σ θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + tailField T' σ θ) R
      = catenoidCutFlux (headField a₀ b₀ a₁ c₁ at₁ ct₁) (headField A₀ B₀ A₁ C₁ At₁ Ct₁) R := by
  -- value/derivative continuities of the four building fields
  have ca := continuous_headField_val a₀ b₀ a₁ c₁ at₁ ct₁ R
  have cA := continuous_headField_val A₀ B₀ A₁ C₁ At₁ Ct₁ R
  have cTu := continuous_tailField_val T hR
  have cTv := continuous_tailField_val T' hR'
  have cda : Continuous (fun θ => deriv (fun σ => headField a₀ b₀ a₁ c₁ at₁ ct₁ σ θ) R) := by
    simp only [deriv_headField_σ]; fun_prop
  have cdA : Continuous (fun θ => deriv (fun σ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ) R) := by
    simp only [deriv_headField_σ]; fun_prop
  have cdTu := continuous_tailField_deriv T hR
  have cdTv := continuous_tailField_deriv T' hR'
  -- the assembled second field's value and derivative continuities
  have cVval : Continuous
      (fun θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ R θ + tailField T' R θ) := cA.add cTv
  have cVderiv : Continuous
      (fun θ => deriv (fun σ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + tailField T' σ θ) R) := by
    have heq : (fun θ => deriv (fun σ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + tailField T' σ θ) R)
        = fun θ => deriv (fun σ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ) R
            + deriv (fun σ => tailField T' σ θ) R := by
      funext θ
      exact deriv_add (differentiableAt_headField_σ A₀ B₀ A₁ C₁ At₁ Ct₁ θ R)
        (differentiableAt_tailField_σ T' hR')
    rw [heq]; exact cdA.add cdTv
  -- bilinear expansion: split the first field, then each resulting second field
  rw [catenoidCutFlux_add_left (headField a₀ b₀ a₁ c₁ at₁ ct₁) (tailField T)
        (fun σ θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + tailField T' σ θ) R
        (fun θ => differentiableAt_headField_σ a₀ b₀ a₁ c₁ at₁ ct₁ θ R)
        (fun _ => differentiableAt_tailField_σ T hR)
        (fluxIntegrable (headField a₀ b₀ a₁ c₁ at₁ ct₁)
          (fun σ θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + tailField T' σ θ) R
          (fun θ => deriv (fun σ => headField a₀ b₀ a₁ c₁ at₁ ct₁ σ θ) R)
          (fun θ => deriv (fun σ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + tailField T' σ θ) R)
          (fun _ => rfl) (fun _ => rfl) ca cVval cda cVderiv)
        (fluxIntegrable (tailField T)
          (fun σ θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + tailField T' σ θ) R
          (fun θ => deriv (fun σ => tailField T σ θ) R)
          (fun θ => deriv (fun σ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + tailField T' σ θ) R)
          (fun _ => rfl) (fun _ => rfl) cTu cVval cdTu cVderiv),
      catenoidCutFlux_add_right (headField a₀ b₀ a₁ c₁ at₁ ct₁) (headField A₀ B₀ A₁ C₁ At₁ Ct₁)
        (tailField T') R
        (fun θ => differentiableAt_headField_σ A₀ B₀ A₁ C₁ At₁ Ct₁ θ R)
        (fun _ => differentiableAt_tailField_σ T' hR')
        (fluxIntegrable (headField A₀ B₀ A₁ C₁ At₁ Ct₁) (headField a₀ b₀ a₁ c₁ at₁ ct₁) R
          (fun θ => deriv (fun σ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ) R)
          (fun θ => deriv (fun σ => headField a₀ b₀ a₁ c₁ at₁ ct₁ σ θ) R)
          (fun _ => rfl) (fun _ => rfl) cA ca cdA cda)
        (fluxIntegrable (tailField T') (headField a₀ b₀ a₁ c₁ at₁ ct₁) R
          (fun θ => deriv (fun σ => tailField T' σ θ) R)
          (fun θ => deriv (fun σ => headField a₀ b₀ a₁ c₁ at₁ ct₁ σ θ) R)
          (fun _ => rfl) (fun _ => rfl) cTv ca cdTv cda),
      catenoidCutFlux_add_right (tailField T) (headField A₀ B₀ A₁ C₁ At₁ Ct₁)
        (tailField T') R
        (fun θ => differentiableAt_headField_σ A₀ B₀ A₁ C₁ At₁ Ct₁ θ R)
        (fun _ => differentiableAt_tailField_σ T' hR')
        (fluxIntegrable (headField A₀ B₀ A₁ C₁ At₁ Ct₁) (tailField T) R
          (fun θ => deriv (fun σ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ) R)
          (fun θ => deriv (fun σ => tailField T σ θ) R)
          (fun _ => rfl) (fun _ => rfl) cA cTu cdA cdTu)
        (fluxIntegrable (tailField T') (tailField T) R
          (fun θ => deriv (fun σ => tailField T' σ θ) R)
          (fun θ => deriv (fun σ => tailField T σ θ) R)
          (fun _ => rfl) (fun _ => rfl) cTv cTu cdTv cdTu)]
  -- the three cross/tail cut-fluxes vanish
  have z1 : catenoidCutFlux (headField a₀ b₀ a₁ c₁ at₁ ct₁) (tailField T') R = 0 :=
    catenoidCutFlux_headField_tailField T' a₀ b₀ a₁ c₁ at₁ ct₁ hR'
  have z2 : catenoidCutFlux (tailField T) (headField A₀ B₀ A₁ C₁ At₁ Ct₁) R = 0 := by
    rw [catenoidCutFlux_swap (headField A₀ B₀ A₁ C₁ At₁ Ct₁) (tailField T) R,
        catenoidCutFlux_headField_tailField T A₀ B₀ A₁ C₁ At₁ Ct₁ hR, neg_zero]
  have z3 : catenoidCutFlux (tailField T) (tailField T') R = 0 :=
    catenoidCutFlux_tailField_tailField T T' hR hR'
  rw [z1, z2, z3]; ring

/-! ## Part 6 — the strengthened cut-limit for infinite Fourier tails -/

/-- **`paper1_cut_flux_limit_eq_endAsymptoticData_omega`, strengthened to infinite Fourier tails.**
The `R → ∞` cut-limit of the geometric flux integral `catenoidCutFlux` over `{σ = R} × S¹`, on two
same-data catenoid fields — head representatives perturbed by admissible **infinite** Fourier tails —
equals the transported asymptotic symplectic form `catenoidAdataOmega` on the shared data classes.
The infinite higher-mode tails drop out at every large `R` by
`catenoidCutFlux_representative_independence_infinite_fourier_tail`, so the limit is that of the
head–head flux (`paper1_cut_flux_limit_eq_endAsymptoticData_omega`).

LIMITATION: the tails are admissible convergent tails (summable weighted domination); that *every*
same-data weak-`W²·²` field decomposes as a head plus such a tail is a separate regularity theorem,
so row 6 stays `reduction`. -/
theorem paper1_cut_flux_limit_eq_endAsymptoticData_omega_infinite_fourier_tail
    (a₀ b₀ a₁ c₁ at₁ ct₁ A₀ B₀ A₁ C₁ At₁ Ct₁ : ℝ) (T' : AdmissibleTail) :
    Tendsto (fun R =>
        catenoidCutFlux
          (fun σ θ => headField a₀ b₀ a₁ c₁ at₁ ct₁ σ θ + tailField T σ θ)
          (fun σ θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + tailField T' σ θ) R)
      atTop
      (𝓝 (catenoidAdataOmega
          (Submodule.Quotient.mk (catenoidToFullCircle.symm (headCoeffs a₀ b₀ a₁ c₁ at₁ ct₁)))
          (Submodule.Quotient.mk (catenoidToFullCircle.symm (headCoeffs A₀ B₀ A₁ C₁ At₁ Ct₁))))) := by
  have hbase := paper1_cut_flux_limit_eq_endAsymptoticData_omega
    a₀ b₀ a₁ c₁ at₁ ct₁ A₀ B₀ A₁ C₁ At₁ Ct₁
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (max T.σ₀ T'.σ₀)] with R hR
  have hRT : T.σ₀ < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hRT' : T'.σ₀ < R := lt_of_le_of_lt (le_max_right _ _) hR
  exact (catenoidCutFlux_representative_independence_infinite_fourier_tail
    T a₀ b₀ a₁ c₁ at₁ ct₁ A₀ B₀ A₁ C₁ At₁ Ct₁ T' hRT hRT').symm

/-! ## Part 7 — a concrete genuinely-infinite admissible tail (non-vacuity) -/

/-- **A concrete genuinely-infinite admissible tail.**  Frequencies `k j = j + 2` (all `≥ 2`,
unbounded), cosine coefficients `α j = (1/2)ʲ` (nonzero at *every* frequency, so the tail has
infinitely many nonzero modes), sine coefficients `0`, margin `σ₀ = 0`.  The weighted domination
`∑ j, (j+2)·(1/2)ʲ` converges (geometric × polynomial), so this is a genuine `AdmissibleTail`. -/
def witnessTail : AdmissibleTail where
  k := fun j => (j : ℤ) + 2
  α := fun j => (1 / 2 : ℝ) ^ j
  β := fun _ => 0
  σ₀ := 0
  hk := fun j => by omega
  hsum := by
    have hgeo : Summable (fun n : ℕ => (n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs]; norm_num)
    have hg2 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum2 : Summable (fun j : ℕ => (j : ℝ) * (1 / 2) ^ j + 2 * (1 / 2) ^ j) := by
      simpa [pow_one] using hgeo.add (hg2.mul_left 2)
    refine hsum2.congr (fun j => ?_)
    rw [mul_zero, Real.exp_zero, abs_of_nonneg (by positivity), abs_zero]
    push_cast; ring

/-- **Non-vacuity of the infinite-Fourier-tail representative-independence class.**  Adjoining the
genuinely-infinite admissible tail `witnessTail` (nonzero coefficient at every frequency) to both
head representatives changes the fields but not the cut-flux: it stays the nonzero head–head zero-mode
pairing `2π` at every `R > 0`.  So the class of same-data fields the interchange ranges over is
non-degenerate and genuinely infinite. -/
theorem catenoidCutFlux_representative_independence_infinite_fourier_tail_nonvacuous {R : ℝ}
    (hR : 0 < R) :
    catenoidCutFlux
        (fun σ θ => headField 0 1 0 0 0 0 σ θ + tailField witnessTail σ θ)
        (fun σ θ => headField 1 0 0 0 0 0 σ θ + tailField witnessTail σ θ) R = 2 * Real.pi := by
  rw [catenoidCutFlux_representative_independence_infinite_fourier_tail
      witnessTail 0 1 0 0 0 0 1 0 0 0 0 0 witnessTail hR hR,
    catenoidCutFlux_zero_mode_pair]

end SteklovLean.CatenoidCutFluxInfiniteTail

section AxiomCheck

open SteklovLean.CatenoidCutFluxInfiniteTail

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.AdmissibleTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.AdmissibleTail

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.tailField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.tailField

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.tail_k_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.tail_k_pos

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.tail_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.tail_exp_le

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.abs_decayMode_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.abs_decayMode_le

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.abs_deriv_decayMode_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.abs_deriv_decayMode_le

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.summable_tailField_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.summable_tailField_val

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.hasSum_tailField_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.hasSum_tailField_val

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.continuous_tailField_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.continuous_tailField_val

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.hasDerivAt_tailField_σ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.hasDerivAt_tailField_σ

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.hasSum_tailField_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.hasSum_tailField_deriv

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.continuous_tailField_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.continuous_tailField_deriv

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.differentiableAt_tailField_σ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.differentiableAt_tailField_σ

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.catenoidCutFlux_fixed_tailField_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.catenoidCutFlux_fixed_tailField_hasSum

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.catenoidCutFlux_headField_tailField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.catenoidCutFlux_headField_tailField

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.catenoidCutFlux_tailField_tailField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.catenoidCutFlux_tailField_tailField

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.catenoidCutFlux_representative_independence_infinite_fourier_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.catenoidCutFlux_representative_independence_infinite_fourier_tail

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.paper1_cut_flux_limit_eq_endAsymptoticData_omega_infinite_fourier_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.paper1_cut_flux_limit_eq_endAsymptoticData_omega_infinite_fourier_tail

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.witnessTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.witnessTail

/-- info: 'SteklovLean.CatenoidCutFluxInfiniteTail.catenoidCutFlux_representative_independence_infinite_fourier_tail_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxInfiniteTail.catenoidCutFlux_representative_independence_infinite_fourier_tail_nonvacuous

end AxiomCheck
