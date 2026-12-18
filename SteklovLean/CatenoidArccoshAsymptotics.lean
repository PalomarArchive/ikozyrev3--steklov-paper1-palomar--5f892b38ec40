module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

/-!
# The large-argument asymptotic expansion of `Real.arcosh`

## Scope and limitations (read before the results)

This module proves the **scalar** large-argument asymptotics of the inverse hyperbolic cosine
`Real.arcosh`.  It does **not** build the catenoidal `C2RegularGraphEndDatum`, does **not** prove
minimality of any immersion, and does **not** produce a `Paper1CoordinateCarrierFields` on curved
geometry.  It supplies exactly the one analytic ingredient that the prior `CatenoidEndWitness` wave
named as *absent from Mathlib*: the `arccosh` large-argument expansion, without which the literal
minimal catenoid `f(x) = arccosh‖x‖` cannot be pushed through the regular-end interface.

The literal minimal-catenoid graph height is `f(x) = arccosh ‖x‖` (neck scale `1`), whose regular-end
residual against the logarithmic leading term is

  `R_f(x) = arccosh ‖x‖ − log ‖x‖ − log 2`.

Unlike the smooth model `(1/2)·log(1+‖x‖²)` used by `CatenoidEndWitness` (which is **not** a minimal
graph), `arccosh ‖x‖` **is** the minimal catenoid graph on the exterior `‖x‖ > 1`.  Mathlib provides
`Real.arcosh` and its derivative on `Set.Ioi 1`, but no asymptotic estimate.  This module closes that
gap:

* `abs_arcosh_residual_le` — the residual bound `|arccosh r − log(2r)| ≤ 1/r²` for `r > 1` (the
  genuine `A0 = 1` residual constant, from the honest identity `R_f = log((1+√(1−r⁻²))/2)`);
* `hasDerivAt_arcosh_residual` / `arcosh_residual_deriv_bounds` — the residual derivative and its
  `O(1/r²)` decay on any exterior `r ≥ R > 1`;
* `arcosh_deriv_le` — the slope bound `(√(r²−1))⁻¹ ≤ (√(R²−1))⁻¹`, giving the `Cslope` datum field;
* `contDiffOn_arcosh_norm` — `arccosh ‖·‖` is `C²` **on the exterior** `{1 < ‖y‖}`.

The remaining obstructions to the full curved-geometry witness are documented in the module's
AGENT_REPORT: (a) a global `C²` neck-extension of `arccosh ‖·‖` across `‖x‖ ≤ 1` (the interface
`C2RegularGraphEndDatum` demands a globally `C²` height, but the residual/slope estimates here only
need the exterior values), and (b) proving `IsMinimalImmersion` of the resulting graph, which
requires a trace (mean-curvature) reduction that the tree currently lacks (only the Hilbert–Schmidt
sum-of-squares transport is built).  Neither is attempted here; a `sorry`- and `axiom`-free scalar
API is the honest fragment.
-/

open Real

noncomputable section

namespace SteklovLean.CatenoidArccoshAsymptotics

/-! ### The exterior radial identity `√(r²−1) = r·√(1−r⁻²)` -/

/-- For `r > 1`, `√(r² − 1) = r·√(1 − r⁻²)`.  This is the factorization that exhibits the
logarithmic leading term of `arccosh`. -/
theorem sqrt_sq_sub_one {r : ℝ} (hr : 1 < r) :
    Real.sqrt (r ^ 2 - 1) = r * Real.sqrt (1 - r⁻¹ ^ 2) := by
  have hr0 : (0 : ℝ) < r := lt_trans one_pos hr
  have hfac : r ^ 2 - 1 = r ^ 2 * (1 - r⁻¹ ^ 2) := by field_simp
  rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]

/-! ### The residual identity and its `O(1/r²)` bound -/

/-- The exact regular-end residual of the minimal catenoid graph height against the logarithmic
leading term (coefficient `1`, constant `log 2`):
`arccosh r − log(2r) = log((1 + √(1 − r⁻²))/2)`.  The right-hand side is manifestly `≤ 0` and of
order `−1/(4r²)`. -/
theorem arcosh_residual_eq {r : ℝ} (hr : 1 < r) :
    Real.arcosh r - Real.log (2 * r) = Real.log ((1 + Real.sqrt (1 - r⁻¹ ^ 2)) / 2) := by
  have hr0 : (0 : ℝ) < r := lt_trans one_pos hr
  have hsq := sqrt_sq_sub_one hr
  have harc : Real.arcosh r = Real.log (r + r * Real.sqrt (1 - r⁻¹ ^ 2)) := by
    rw [Real.arcosh, hsq]
  rw [harc]
  have hfac : r + r * Real.sqrt (1 - r⁻¹ ^ 2) = r * (1 + Real.sqrt (1 - r⁻¹ ^ 2)) := by ring
  rw [hfac]
  have hs0 : (0 : ℝ) ≤ Real.sqrt (1 - r⁻¹ ^ 2) := Real.sqrt_nonneg _
  rw [Real.log_mul (ne_of_gt hr0) (by positivity)]
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (ne_of_gt hr0)]
  ring

/-- **The `arccosh` large-argument expansion bound** (absent from Mathlib):
`|arccosh r − log(2r)| ≤ 1/r²` for every `r > 1`.  This is the genuine `A0 = 1` residual constant of
the minimal catenoid end, proved from the honest identity `arccosh r − log(2r) =
log((1+√(1−r⁻²))/2)`, not stipulated. -/
theorem abs_arcosh_residual_le {r : ℝ} (hr : 1 < r) :
    |Real.arcosh r - Real.log (2 * r)| ≤ 1 / r ^ 2 := by
  have hr0 : (0 : ℝ) < r := lt_trans one_pos hr
  have ht : (0 : ℝ) < r⁻¹ ^ 2 := by positivity
  have htlt : r⁻¹ ^ 2 < 1 := by
    rw [inv_pow]; rw [inv_lt_one_iff₀]; right; nlinarith
  set t := r⁻¹ ^ 2 with htdef
  have h1t : (0 : ℝ) ≤ 1 - t := by linarith
  set s := Real.sqrt (1 - t) with hsdef
  have hs0 : (0 : ℝ) ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - t := Real.sq_sqrt h1t
  have hs_le_one : s ≤ 1 := by nlinarith [hs2, hs0]
  have hs_ge : 1 - t ≤ s := by nlinarith [hs2, hs0, h1t]
  rw [arcosh_residual_eq hr, ← htdef, ← hsdef]
  have harg_pos : (0 : ℝ) < (1 + s) / 2 := by positivity
  have harg_le_one : (1 + s) / 2 ≤ 1 := by linarith
  have hnonpos : Real.log ((1 + s) / 2) ≤ 0 := Real.log_nonpos harg_pos.le harg_le_one
  have hden : (0 : ℝ) < 1 + s := by linarith
  have hneg : -Real.log ((1 + s) / 2) ≤ t := by
    have hrw : -Real.log ((1 + s) / 2) = Real.log (2 / (1 + s)) := by
      rw [Real.log_div (by norm_num) (ne_of_gt hden),
          Real.log_div (by positivity) (by norm_num)]; ring
    rw [hrw]
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / (1 + s) by positivity)
    have hval : 2 / (1 + s) - 1 = (1 - s) / (1 + s) := by field_simp; ring
    rw [hval] at hle
    refine hle.trans ?_
    have h1 : (1 - s) / (1 + s) ≤ 1 - s := div_le_self (by linarith) (by linarith)
    linarith
  rw [abs_of_nonpos hnonpos]
  have hrewr : r⁻¹ ^ 2 = 1 / r ^ 2 := by rw [inv_pow, one_div]
  rw [htdef, hrewr] at hneg
  exact hneg

/-! ### The residual derivative and its decay -/

/-- The derivative of the catenoidal residual `r ↦ arccosh r − log(2r)` on the exterior `Ioi 1`:
`(√(r²−1))⁻¹ − r⁻¹`. -/
theorem hasDerivAt_arcosh_residual {r : ℝ} (hr : 1 < r) :
    HasDerivAt (fun x => Real.arcosh x - Real.log (2 * x))
      ((Real.sqrt (r ^ 2 - 1))⁻¹ - r⁻¹) r := by
  have h1 : HasDerivAt Real.arcosh (Real.sqrt (r ^ 2 - 1))⁻¹ r :=
    Real.hasDerivAt_arcosh (Set.mem_Ioi.mpr hr)
  have hr0 : (0 : ℝ) < r := lt_trans one_pos hr
  have h2 : HasDerivAt (fun x => Real.log (2 * x)) r⁻¹ r := by
    have hg : HasDerivAt (fun x : ℝ => 2 * x) 2 r := by
      simpa using (hasDerivAt_id r).const_mul 2
    have hcomp : HasDerivAt (fun x => Real.log (2 * x)) ((2 * r)⁻¹ * 2) r :=
      (Real.hasDerivAt_log (show (2 * r) ≠ 0 by positivity)).comp r hg
    have hval : (2 * r)⁻¹ * 2 = r⁻¹ := by field_simp
    rwa [hval] at hcomp
  exact h1.sub h2

/-- **The residual derivative is nonnegative and decays like `O(1/r²)`** on any exterior
`r ≥ R > 1`: `0 ≤ (√(r²−1))⁻¹ − r⁻¹ ≤ (√(R²−1))⁻¹ / r²`.  (The residual is monotone increasing to
its limit `0`, with an `R`-dependent decay constant.) -/
theorem arcosh_residual_deriv_bounds {R r : ℝ} (hR : 1 < R) (hr : R ≤ r) :
    0 ≤ (Real.sqrt (r ^ 2 - 1))⁻¹ - r⁻¹ ∧
      (Real.sqrt (r ^ 2 - 1))⁻¹ - r⁻¹ ≤ (Real.sqrt (R ^ 2 - 1))⁻¹ / r ^ 2 := by
  have hR0 : (0 : ℝ) < R := lt_trans one_pos hR
  have hr1 : 1 < r := lt_of_lt_of_le hR hr
  have hr0 : (0 : ℝ) < r := lt_trans one_pos hr1
  set s := Real.sqrt (r ^ 2 - 1) with hsdef
  have hs2 : s ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs0 : (0 : ℝ) < s := Real.sqrt_pos.mpr (by nlinarith)
  have hsr : s < r := by nlinarith [hs2, hs0, hr0]
  set sR := Real.sqrt (R ^ 2 - 1) with hsRdef
  have hsR0 : (0 : ℝ) < sR := Real.sqrt_pos.mpr (by nlinarith)
  have hsRs : sR ≤ s := by rw [hsRdef, hsdef]; apply Real.sqrt_le_sqrt; nlinarith
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg]; exact inv_anti₀ hs0 hsr.le
  · have hkey : s⁻¹ - r⁻¹ = 1 / ((r + s) * r * s) := by
      field_simp
      nlinarith [hs2]
    have hrw : sR⁻¹ / r ^ 2 = 1 / (r ^ 2 * sR) := by field_simp
    rw [hkey, hrw]
    have hden : r ^ 2 * sR ≤ (r + s) * r * s := by nlinarith [hs0, hsr, hsRs, hr0, hsR0]
    exact one_div_le_one_div_of_le (by positivity) hden

/-- **The slope bound.**  The `arccosh` derivative `(√(r²−1))⁻¹` is decreasing, so on any exterior
`r ≥ R > 1` it is bounded by `(√(R²−1))⁻¹`.  This is the `Cslope` datum constant of the minimal
catenoid graph. -/
theorem arcosh_deriv_le {R r : ℝ} (hR : 1 < R) (hr : R ≤ r) :
    (Real.sqrt (r ^ 2 - 1))⁻¹ ≤ (Real.sqrt (R ^ 2 - 1))⁻¹ := by
  have hR0 : (0 : ℝ) < R := lt_trans one_pos hR
  have hsR : (0 : ℝ) < Real.sqrt (R ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hmono : Real.sqrt (R ^ 2 - 1) ≤ Real.sqrt (r ^ 2 - 1) := by
    apply Real.sqrt_le_sqrt; nlinarith
  gcongr

/-! ### Exterior `C²` regularity of the height `arccosh ‖·‖` -/

section Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The minimal catenoid graph height `y ↦ arccosh ‖y‖` is `C²` **on the exterior** `{1 < ‖y‖}`.
The restriction to the exterior is essential: `Real.arcosh` is only differentiable on `Ioi 1`, so
this height is *not* globally `C²`, which is exactly the neck-extension obstruction to feeding it
through the (globally-`C²`-height) `C2RegularGraphEndDatum` interface. -/
theorem contDiffOn_arcosh_norm :
    ContDiffOn ℝ 2 (fun y : E => Real.arcosh ‖y‖) {y : E | 1 < ‖y‖} := by
  have harc : ContDiffOn ℝ 2 Real.arcosh (Set.Ioi 1) := Real.contDiffOn_arcosh
  have hnorm : ContDiffOn ℝ 2 (fun y : E => ‖y‖) {y : E | 1 < ‖y‖} := by
    apply ContDiffOn.norm ℝ contDiff_id.contDiffOn
    intro y hy
    have : (0 : ℝ) < ‖y‖ := lt_trans one_pos hy
    exact norm_pos_iff.mp this
  exact harc.comp hnorm (fun y hy => Set.mem_Ioi.mpr hy)

end Norm

end SteklovLean.CatenoidArccoshAsymptotics

section AxiomCheck

/-- info: 'SteklovLean.CatenoidArccoshAsymptotics.sqrt_sq_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidArccoshAsymptotics.sqrt_sq_sub_one

/-- info: 'SteklovLean.CatenoidArccoshAsymptotics.arcosh_residual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidArccoshAsymptotics.arcosh_residual_eq

/-- info: 'SteklovLean.CatenoidArccoshAsymptotics.abs_arcosh_residual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidArccoshAsymptotics.abs_arcosh_residual_le

/-- info: 'SteklovLean.CatenoidArccoshAsymptotics.hasDerivAt_arcosh_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidArccoshAsymptotics.hasDerivAt_arcosh_residual

/-- info: 'SteklovLean.CatenoidArccoshAsymptotics.arcosh_residual_deriv_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidArccoshAsymptotics.arcosh_residual_deriv_bounds

/-- info: 'SteklovLean.CatenoidArccoshAsymptotics.arcosh_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidArccoshAsymptotics.arcosh_deriv_le

/-- info: 'SteklovLean.CatenoidArccoshAsymptotics.contDiffOn_arcosh_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidArccoshAsymptotics.contDiffOn_arcosh_norm

end AxiomCheck
