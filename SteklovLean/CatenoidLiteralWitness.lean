module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidArccoshAsymptotics
public import SteklovLean.ExteriorGraphImmersionWitness
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# The literal minimal-catenoid exterior graph immersion (neck-cutoff `C²` height)

## Scope and limitations (read before the results)

The prior `CatenoidEndWitness` wave built its regular-end datum on the **smooth model**
`f(x) = (1/2)·log(1+‖x‖²)`, which is *not* a minimal graph.  The paper's Theorem A is about the
**literal minimal catenoid**, whose exterior graph height is `f(x) = arccosh ‖x‖` (neck scale `1`).
`arccosh ‖·‖` is only `C²` on the exterior `{1 < ‖x‖}` — it is *not* globally `C²` (the neck
disc `‖x‖ ≤ 1`), whereas the immersion/regular-end interface `exteriorGraphC2Immersion` demands a
**globally** `C²` Cartesian height.

This module resolves that global-`C²` obstruction by an honest **`C²` neck cutoff**: the height

  `catenoidLiteralHeight R y = χ(‖y‖²) · arccosh ‖y‖`,

where `χ = Real.smoothTransition ∘ affine` is a `C^∞` transition that is `0` on the neck side
(`‖y‖ ≤ (1+R)/2`) and `1` on the exterior (`‖y‖ ≥ R`).  On the open exterior `{1 < ‖y‖}` the
factor `arccosh ‖·‖` is `C²`, and on the neck side the cutoff kills the product; the two open sets
cover the plane, so the glued height is **globally `C²`** while **agreeing with the literal catenoid
`arccosh ‖·‖` on the entire base** `{R < ‖x‖}` (for `R > 1`).  Feeding it through the existing
`exteriorGraphC2Immersion` gives a genuine `C2Immersion` over `positiveExteriorBase R` whose height
is, on the base, exactly the minimal catenoid — no longer the flat plane or the smooth model.

### What is proved here
* `contDiff_catenoidLiteralHeight` — the neck-cutoff height is globally `C²`;
* `catenoidLiteralHeight_eq_of_lt` — it equals `arccosh ‖·‖` on the exterior `{R < ‖y‖}`;
* `catenoidLiteralImmersion` / `nonempty_catenoidLiteralImmersion` — the resulting concrete
  `C2Immersion` over `positiveExteriorBase R`, the literal minimal-catenoid graph;
* `abs_cartesianRegularResidual_catenoidLiteralHeight_le` — the **honest `A0 = 1`** regular-end
  residual bound `|R_f(x)| ≤ 1/‖x‖²` on the exterior, computed from the genuine `arccosh`
  asymptotics (`abs_arcosh_residual_le`), with log-coefficient `a = 1 ≠ 0` and constant `b = log 2`.

### What is NOT proved here (localized blockers, see the AGENT_REPORT)
* The full `C2RegularGraphEndDatum` is **not** assembled: its `residual_hessian` field requires the
  `O(‖x‖⁻⁴)` bound on the second Fréchet derivative of `arccosh ‖·‖ − log ‖·‖`, which needs the
  tight scalar estimates `|φ'(r)| = O(r⁻³)`, `|φ''(r)| = O(r⁻⁴)` (the existing
  `arcosh_residual_deriv_bounds` only gives the looser `O(r⁻²)`) *and* a general radial-Hessian
  formula for `φ ∘ ‖·‖`, neither of which is in the tree.  Its `slope` field needs the norm's
  Fréchet-derivative operator norm.  Both are named precisely in the report.
* `IsMinimalImmersion` of this immersion is **not** proved: unlike the flat plane (whose chart
  reading is affine, so `II = 0`), the catenoid has `II = O(r⁻²) ≠ 0`, and proving its
  mean-curvature *trace* vanishes needs a graph minimal-surface-equation reduction the tree lacks
  (only the Hilbert–Schmidt sum-of-squares transport is built).  Nothing is fabricated.
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold RealInnerProductSpace InnerProductSpace

noncomputable section

namespace SteklovLean.CatenoidLiteralWitness

open SteklovLean
open SteklovLean.ImmersionCoordinates
open SteklovLean.CatenoidArccoshAsymptotics
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndSmoothParametrization
open SteklovLean.ExteriorGraphImmersionWitness

set_option linter.style.haveILetI false

/-- The planar base `ℝ²` with its `L²` (Euclidean) inner-product norm, as used by the graph
machinery. -/
abbrev Base := WithLp 2 (ℝ × ℝ)

/-! ### The `C²` neck cutoff -/

/-- The inner cutoff radius, strictly between the neck scale `1` and the base radius `R`. -/
def innerRadius (R : ℝ) : ℝ := (1 + R) / 2

theorem one_lt_innerRadius {R : ℝ} (hR : 1 < R) : 1 < innerRadius R := by
  unfold innerRadius; linarith

theorem innerRadius_lt {R : ℝ} (hR : 1 < R) : innerRadius R < R := by
  unfold innerRadius; linarith

theorem innerRadius_pos {R : ℝ} (hR : 1 < R) : 0 < innerRadius R :=
  lt_trans one_pos (one_lt_innerRadius hR)

theorem innerRadius_sq_lt_sq {R : ℝ} (hR : 1 < R) : innerRadius R ^ 2 < R ^ 2 := by
  have h0 := innerRadius_pos hR
  have h1 := innerRadius_lt hR
  nlinarith

/-- The smooth radial cutoff, as a function of the squared radius `s = ‖y‖²`: `0` for
`s ≤ innerRadius²`, `1` for `s ≥ R²`, `C^∞` throughout. -/
def neckCutoff (R : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - innerRadius R ^ 2) / (R ^ 2 - innerRadius R ^ 2))

theorem contDiff_neckCutoff {R : ℝ} (hR : 1 < R) (n : ℕ∞) :
    ContDiff ℝ n (neckCutoff R) := by
  have hden : R ^ 2 - innerRadius R ^ 2 ≠ 0 := ne_of_gt (by
    have := innerRadius_sq_lt_sq hR; linarith)
  unfold neckCutoff
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (R ^ 2 - innerRadius R ^ 2))

theorem neckCutoff_eq_zero {R s : ℝ} (hR : 1 < R) (hs : s ≤ innerRadius R ^ 2) :
    neckCutoff R s = 0 := by
  unfold neckCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have hden : 0 < R ^ 2 - innerRadius R ^ 2 := by
    have := innerRadius_sq_lt_sq hR; linarith
  apply div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le

theorem neckCutoff_eq_one {R s : ℝ} (hR : 1 < R) (hs : R ^ 2 ≤ s) :
    neckCutoff R s = 1 := by
  unfold neckCutoff
  apply Real.smoothTransition.one_of_one_le
  have hden : 0 < R ^ 2 - innerRadius R ^ 2 := by
    have := innerRadius_sq_lt_sq hR; linarith
  rw [le_div_iff₀ hden]; linarith

/-! ### The literal minimal-catenoid neck-cutoff height -/

/-- The literal minimal-catenoid exterior graph height, cut off across the neck to be globally
`C²`: `χ(‖y‖²) · arccosh ‖y‖`.  On the base `{R < ‖y‖}` it equals the literal catenoid
`arccosh ‖y‖`. -/
def catenoidLiteralHeight (R : ℝ) (y : Base) : ℝ :=
  neckCutoff R (‖y‖ ^ 2) * Real.arcosh ‖y‖

/-- **The neck-cutoff height is globally `C²`.**  On the exterior `{1 < ‖y‖}` both factors are
`C²`; on the neck side `{‖y‖ < innerRadius R}` the cutoff factor vanishes, so the product is `0`.
The two open sets cover the plane. -/
theorem contDiff_catenoidLiteralHeight {R : ℝ} (hR : 1 < R) :
    ContDiff ℝ 2 (catenoidLiteralHeight R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 1 < ‖x‖
  · -- exterior side: product of two `C²` functions
    have hcut : ContDiffAt ℝ 2 (fun y : Base => neckCutoff R (‖y‖ ^ 2)) x :=
      ((contDiff_neckCutoff hR 2).comp (contDiff_norm_sq ℝ)).contDiffAt
    have harc : ContDiffAt ℝ 2 (fun y : Base => Real.arcosh ‖y‖) x := by
      have hset : {y : Base | 1 < ‖y‖} ∈ nhds x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hx
      exact (contDiffOn_arcosh_norm (E := Base)).contDiffAt hset
    exact hcut.mul harc
  · -- neck side: the height is eventually `0`
    have hxlt : ‖x‖ < innerRadius R := by
      have : ‖x‖ ≤ 1 := le_of_not_gt hx
      exact lt_of_le_of_lt this (one_lt_innerRadius hR)
    have hev : catenoidLiteralHeight R =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      have hset : {y : Base | ‖y‖ < innerRadius R} ∈ nhds x :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hxlt
      filter_upwards [hset] with y hy
      have hyle : ‖y‖ ^ 2 ≤ innerRadius R ^ 2 := by
        have hy0 : (0 : ℝ) ≤ ‖y‖ := norm_nonneg _
        have hir : (0 : ℝ) ≤ innerRadius R := (innerRadius_pos hR).le
        nlinarith [hy, hy0, hir]
      show neckCutoff R (‖y‖ ^ 2) * Real.arcosh ‖y‖ = 0
      rw [neckCutoff_eq_zero hR hyle, zero_mul]
    exact (contDiffAt_const).congr_of_eventuallyEq hev

/-- **On the exterior base `{R < ‖y‖}` the neck-cutoff height is the literal catenoid.** -/
theorem catenoidLiteralHeight_eq_of_lt {R : ℝ} (hR : 1 < R) {y : Base} (hy : R < ‖y‖) :
    catenoidLiteralHeight R y = Real.arcosh ‖y‖ := by
  have hyR : R ^ 2 ≤ ‖y‖ ^ 2 := by
    have hR0 : (0 : ℝ) ≤ R := le_of_lt (lt_trans one_pos hR)
    nlinarith [hy, hR0, norm_nonneg y]
  show neckCutoff R (‖y‖ ^ 2) * Real.arcosh ‖y‖ = Real.arcosh ‖y‖
  rw [neckCutoff_eq_one hR hyR, one_mul]

/-! ### The concrete literal-catenoid `C2Immersion` -/

/-- **The literal minimal-catenoid exterior graph immersion.**  For every `R > 1`, the graph
`x ↦ (x, arccosh ‖x‖)` of the neck-cutoff catenoid height over `positiveExteriorBase R` is a
genuine `C2Immersion` into Euclidean three-space, whose height on the base is exactly the literal
catenoid `arccosh ‖x‖`. -/
def catenoidLiteralImmersion {R : ℝ} (hR : 1 < R) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    C2Immersion (M := positiveExteriorBase R) positiveExteriorGraphModel :=
  exteriorGraphC2Immersion (R := R) (f := catenoidLiteralHeight R)
    (contDiff_catenoidLiteralHeight hR)

/-- **Non-vacuity.**  The literal-catenoid `C2Immersion` is inhabited for every `R > 1`. -/
theorem nonempty_catenoidLiteralImmersion {R : ℝ} (hR : 1 < R) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    Nonempty (C2Immersion (M := positiveExteriorBase R) positiveExteriorGraphModel) :=
  ⟨catenoidLiteralImmersion hR⟩

/-! ### The honest regular-end residual bound (`A0 = 1`) -/

/-- **The genuine `A0 = 1` residual bound of the literal minimal catenoid.**  With log-coefficient
`a = 1 ≠ 0` and constant `b = log 2` (no dipole), the Cartesian regular-end residual of the
neck-cutoff catenoid height satisfies `|R_f(x)| ≤ 1/‖x‖²` on the exterior base `{R < ‖x‖}`.  This is
the honest catenoidal residual constant, computed from `abs_arcosh_residual_le`, replacing the
smooth model's `A0 = 1/2`. -/
theorem abs_cartesianRegularResidual_catenoidLiteralHeight_le {R : ℝ} (hR : 1 < R)
    (x : exteriorBase R) :
    |cartesianRegularResidual (catenoidLiteralHeight R) 1 (Real.log 2) (0, 0) x.1| ≤
      1 / ‖(x : Base)‖ ^ 2 := by
  have hxR : R < ‖(x : Base)‖ := x.2
  have hx1 : 1 < ‖(x : Base)‖ := lt_trans hR hxR
  have hxpos : (0 : ℝ) < ‖(x : Base)‖ := lt_trans one_pos hx1
  have hheq : catenoidLiteralHeight R x.1 = Real.arcosh ‖(x : Base)‖ :=
    catenoidLiteralHeight_eq_of_lt hR hxR
  have hres : cartesianRegularResidual (catenoidLiteralHeight R) 1 (Real.log 2) (0, 0) x.1 =
      Real.arcosh ‖(x : Base)‖ - Real.log (2 * ‖(x : Base)‖) := by
    unfold cartesianRegularResidual
    rw [hheq]
    rw [Real.log_mul (by norm_num) (ne_of_gt hxpos)]
    simp only [one_mul, zero_mul, add_zero, zero_div]
    ring
  rw [hres]
  exact abs_arcosh_residual_le hx1

end SteklovLean.CatenoidLiteralWitness

section AxiomCheck

/-- info: 'SteklovLean.CatenoidLiteralWitness.contDiff_catenoidLiteralHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralWitness.contDiff_catenoidLiteralHeight

/-- info: 'SteklovLean.CatenoidLiteralWitness.catenoidLiteralHeight_eq_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralWitness.catenoidLiteralHeight_eq_of_lt

/-- info: 'SteklovLean.CatenoidLiteralWitness.catenoidLiteralImmersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralWitness.catenoidLiteralImmersion

/-- info: 'SteklovLean.CatenoidLiteralWitness.nonempty_catenoidLiteralImmersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralWitness.nonempty_catenoidLiteralImmersion

/-- info: 'SteklovLean.CatenoidLiteralWitness.abs_cartesianRegularResidual_catenoidLiteralHeight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralWitness.abs_cartesianRegularResidual_catenoidLiteralHeight_le

end AxiomCheck
