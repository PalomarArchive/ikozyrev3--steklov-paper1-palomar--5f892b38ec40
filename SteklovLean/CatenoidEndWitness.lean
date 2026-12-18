module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

public import SteklovLean.ExteriorGraphLiteralEndWitness

@[expose] public section

/-!
# A catenoidal regular graph-end witness with genuinely nonzero asymptotic constants

The companion module `ExteriorGraphLiteralEndWitness` inhabits `C2RegularGraphEndDatum` and hence
`LiteralRegularGraphEndDatum` for the **flat** exterior plane `f = 0`, whose regular-end residual
vanishes identically, so its asymptotic estimates hold with the trivial constants `A0 = A2 =
Cslope = 0`.  That witnesses the interface but does not reach the paper's geometry.

This module supplies a witness with a **genuinely nonzero, honestly bounded** residual: the
rotationally symmetric logarithmic graph

  `f(x) = (1/2) · log (1 + ‖x‖²)`

over the exterior of a disc.  This is the model catenoidal end: it grows logarithmically
(`f ~ log‖x‖`, log-coefficient `a = 1`, the catenoid's neck-scale-`1` growth), and its residual
against the logarithmic leading term,

  `R_f(x) = (1/2) log (1 + ‖x‖²) − log‖x‖ = (1/2) log (1 + ‖x‖⁻²)`,

is genuinely **nonzero** and decays like `‖x‖⁻²` with the honest constant `A0 = 1/2`; its Hessian
decays like `‖x‖⁻⁴` with the honest constant `A2 = 5` (an essential cancellation between the
`log(1+‖x‖²)` and `log‖x‖` Hessians — each individually only `O(‖x‖⁻²)`); and its slope is bounded
by `Cslope = 1/2`.  These are real asymptotic computations, done — not assumed and not specialized
to vanish.

## Honest scope

This is **not** the literal minimal catenoid `f(x) = c · arccosh(‖x‖/c)`.  Two obstructions block
that height inside the present `C2RegularGraphEndDatum` interface, which demands a **globally** `C²`
Cartesian height `f : ℝ² → ℝ`:

* `arccosh(‖x‖/c)` is undefined on the neck disc `‖x‖ < c`, so it is not globally `C²`; using it
  would require a `C²` extension across the neck (a cutoff/gluing construction);
* its residual `c·arccosh(‖x‖/c) − c·log‖x‖ − c·log(2/c) ~ −c³/(4‖x‖²)` and Hessian asymptotics
  require the `arccosh` large-argument expansion, which Mathlib does not currently package.

The witness here keeps the **essential asymptotic geometry** of a regular catenoidal end — a radial
graph with logarithmic growth, a genuinely nonzero `O(‖x‖⁻²)` residual, an `O(‖x‖⁻⁴)` Hessian, and
a bounded slope — with every constant proved, not stipulated.  The literal `arccosh` catenoid is
left for a future extension/gluing wave; the two blocking estimates are named above.
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold RealInnerProductSpace InnerProductSpace

noncomputable section

namespace SteklovLean.CatenoidEndWitness

open SteklovLean
open SteklovLean.RegularEndGraph
open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionLeviCivita
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndCoordinateGlobalAssembly
open SteklovLean.RegularEndCoordinateAutomaticAssembly
open SteklovLean.RegularEndGraphTransitionVolume
open SteklovLean.RegularEndGraphTransportConstructor
open SteklovLean.RegularEndSmoothParametrization
open SteklovLean.ExteriorGraphImmersionWitness
open SteklovLean.ExteriorGraphEndIdentificationWitness
open SteklovLean.ExteriorGraphLiteralEndWitness

set_option linter.style.haveILetI false

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

/-! ### Exact Fréchet derivatives of `y ↦ log (1 + ‖y‖²)`

These mirror, term for term, the exterior `log‖y‖` and dipole calculus of `RegularEndGraph`, but
with the strictly positive denominator `1 + ‖y‖²`.  Because that denominator never vanishes, all of
the following hold at **every** point (no `x ≠ 0` side condition), and the function is globally
`C²`. -/

section GeneralDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact first derivative of `1 + ‖·‖²`. -/
theorem fderiv_onePlusNormSq_apply {x v : E} :
    fderiv ℝ (fun y : E ↦ 1 + ‖y‖ ^ 2) x v = 2 * ⟪x, v⟫_ℝ := by
  have h : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)
  rw [h.fderiv]
  simp [innerSL_apply_apply, nsmul_eq_mul]

/-- Global `C²` regularity of `y ↦ log (1 + ‖y‖²)`. -/
theorem contDiff_logOnePlusNormSq :
    ContDiff ℝ 2 (fun y : E ↦ Real.log (1 + ‖y‖ ^ 2)) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).log (fun y => by positivity)

/-- The exact first derivative of `log (1 + ‖·‖²)`. -/
theorem fderiv_logOnePlusNormSq_apply {x v : E} :
    fderiv ℝ (fun y : E ↦ Real.log (1 + ‖y‖ ^ 2)) x v =
      (2 * ⟪x, v⟫_ℝ) / (1 + ‖x‖ ^ 2) := by
  have hdiff : DifferentiableAt ℝ (fun y : E ↦ 1 + ‖y‖ ^ 2) x :=
    (differentiableAt_const (1 : ℝ)).add (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hne : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [fderiv.log hdiff hne]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_onePlusNormSq_apply]
  rw [mul_comm, ← div_eq_mul_inv]

/-- The exact first derivative of `(1 + ‖·‖²)⁻¹`. -/
theorem fderiv_inv_onePlusNormSq_apply {x w : E} :
    fderiv ℝ (fun y : E ↦ (1 + ‖y‖ ^ 2)⁻¹) x w =
      -(2 * ⟪x, w⟫_ℝ) / (1 + ‖x‖ ^ 2) ^ 2 := by
  have hdiff : DifferentiableAt ℝ (fun y : E ↦ 1 + ‖y‖ ^ 2) x :=
    (differentiableAt_const (1 : ℝ)).add (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hne : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
  change fderiv ℝ ((fun r : ℝ ↦ r⁻¹) ∘ fun y : E ↦ 1 + ‖y‖ ^ 2) x w = _
  have hcomp := fderiv_comp (x := x) (differentiableAt_inv hne) hdiff
  rw [hcomp, fderiv_inv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_onePlusNormSq_apply]
  field_simp

/-- The exact second directional derivative of `log (1 + ‖·‖²)`, differentiating its first
derivative `y ↦ (2⟪y,v⟫)/(1+‖y‖²)`. -/
theorem fderiv_two_inner_div_onePlusNormSq_apply {x v w : E} :
    fderiv ℝ (fun y : E ↦ ((2 : ℝ) * ⟪y, v⟫_ℝ) / (1 + ‖y‖ ^ 2)) x w =
      ((2 : ℝ) * ⟪w, v⟫_ℝ) / (1 + ‖x‖ ^ 2) -
        ((4 : ℝ) * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) / (1 + ‖x‖ ^ 2) ^ 2 := by
  have hne : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hinv : DifferentiableAt ℝ (fun y : E ↦ (1 + ‖y‖ ^ 2)⁻¹) x :=
    ((differentiableAt_const (1 : ℝ)).add (hasStrictFDerivAt_norm_sq x).differentiableAt).inv hne
  have hinner : DifferentiableAt ℝ (fun y : E ↦ ⟪y, v⟫_ℝ) x :=
    (innerSLFlip ℝ v).differentiableAt
  have hnum : DifferentiableAt ℝ (fun y : E ↦ (2 : ℝ) • ⟪y, v⟫_ℝ) x :=
    hinner.const_smul (2 : ℝ)
  have hnum_mul_fderiv :
      fderiv ℝ (fun y : E ↦ (2 : ℝ) * ⟪y, v⟫_ℝ) x w = (2 : ℝ) * ⟪w, v⟫_ℝ := by
    rw [fderiv_const_mul hinner 2]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [fderiv_inner_right_apply]
  have hrewrite :
      (fun y : E ↦ ((2 : ℝ) * ⟪y, v⟫_ℝ) / (1 + ‖y‖ ^ 2)) =
        fun y : E ↦ (1 + ‖y‖ ^ 2)⁻¹ • ((2 : ℝ) • ⟪y, v⟫_ℝ) := by
    funext y
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hrewrite, fderiv_fun_smul hinv hnum]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [hnum_mul_fderiv, fderiv_inv_onePlusNormSq_apply]
  field_simp
  ring

/-- Differentiating a fixed directional derivative of `log (1 + ‖·‖²)` recovers the second
Fréchet derivative with the two slots reversed. -/
theorem fderiv_fderiv_logOnePlusNormSq_apply_flip {x v w : E} :
    fderiv ℝ (fun y : E ↦ fderiv ℝ (fun z : E ↦ Real.log (1 + ‖z‖ ^ 2)) y v) x w =
      fderiv ℝ (fderiv ℝ (fun z : E ↦ Real.log (1 + ‖z‖ ^ 2))) x w v := by
  have hc : DifferentiableAt ℝ
      (fderiv ℝ (fun z : E ↦ Real.log (1 + ‖z‖ ^ 2))) x :=
    (contDiff_logOnePlusNormSq.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hu : DifferentiableAt ℝ (fun _ : E ↦ v) x := differentiableAt_const _
  have happly := fderiv_clm_apply
    (c := fderiv ℝ (fun z : E ↦ Real.log (1 + ‖z‖ ^ 2))) (u := fun _ : E ↦ v) hc hu
  have happly_w := congrArg (fun L ↦ L w) happly
  calc
    fderiv ℝ (fun y : E ↦ fderiv ℝ (fun z : E ↦ Real.log (1 + ‖z‖ ^ 2)) y v) x w =
        (fderiv ℝ (fun z : E ↦ Real.log (1 + ‖z‖ ^ 2)) x ∘SL
          fderiv ℝ (fun _ : E ↦ v) x +
          (fderiv ℝ (fderiv ℝ (fun z : E ↦ Real.log (1 + ‖z‖ ^ 2))) x).flip v) w := happly_w
    _ = fderiv ℝ (fderiv ℝ (fun z : E ↦ Real.log (1 + ‖z‖ ^ 2))) x w v := by
      rw [ContinuousLinearMap.add_apply, fderiv_const_apply,
        ContinuousLinearMap.comp_zero, zero_apply, zero_add,
        ContinuousLinearMap.flip_apply]

/-- The exact bilinear second Fréchet derivative of `log (1 + ‖·‖²)`. -/
theorem iteratedFDeriv_two_logOnePlusNormSq_apply {x : E} (m : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ Real.log (1 + ‖y‖ ^ 2)) x m =
      (2 * ⟪m 0, m 1⟫_ℝ) / (1 + ‖x‖ ^ 2) -
        (4 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / (1 + ‖x‖ ^ 2) ^ 2 := by
  rw [iteratedFDeriv_two_apply]
  rw [← fderiv_fderiv_logOnePlusNormSq_apply_flip (v := m 1) (w := m 0)]
  have hgh : (fun y : E ↦ fderiv ℝ (fun z : E ↦ Real.log (1 + ‖z‖ ^ 2)) y (m 1)) =
      fun y : E ↦ (2 * ⟪y, m 1⟫_ℝ) / (1 + ‖y‖ ^ 2) := by
    funext y
    exact fderiv_logOnePlusNormSq_apply
  rw [hgh, fderiv_two_inner_div_onePlusNormSq_apply]
  ring

end GeneralDerivatives

/-! ### The catenoidal residual and its exact Hessian -/

section Residual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The regular-end residual of the model catenoidal height `(1/2)·log(1+‖·‖²)` against the
logarithmic leading term `log‖·‖` (log-coefficient `a = 1`). -/
def catenoidResidualFun (x : E) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2) - Real.log ‖x‖

/-- **The residual decays like `‖x‖⁻²` with the genuine constant `A0 = 1/2`.**  In fact
`R_f(x) = (1/2) log(1 + ‖x‖⁻²)`, which is strictly positive (nonzero, not a degenerate estimate)
and bounded above by `(1/2)/‖x‖²`. -/
theorem abs_catenoidResidualFun_le {x : E} (hx : x ≠ 0) :
    |catenoidResidualFun x| ≤ (1 / 2 : ℝ) / ‖x‖ ^ 2 := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hw : 0 < ‖x‖ ^ 2 := pow_pos hxpos 2
  have hrw : catenoidResidualFun x = (1 / 2 : ℝ) * Real.log ((1 + ‖x‖ ^ 2) / ‖x‖ ^ 2) := by
    unfold catenoidResidualFun
    rw [Real.log_div (by positivity) (ne_of_gt hw)]
    rw [show Real.log (‖x‖ ^ 2) = 2 * Real.log ‖x‖ from by rw [Real.log_pow]; push_cast; ring]
    ring
  rw [hrw]
  have hge1 : (1 : ℝ) ≤ (1 + ‖x‖ ^ 2) / ‖x‖ ^ 2 := by
    rw [le_div_iff₀ hw]; linarith
  have hlog_nonneg : 0 ≤ Real.log ((1 + ‖x‖ ^ 2) / ‖x‖ ^ 2) := Real.log_nonneg hge1
  have hlog_le : Real.log ((1 + ‖x‖ ^ 2) / ‖x‖ ^ 2) ≤ 1 / ‖x‖ ^ 2 := by
    have hpos : (0 : ℝ) < (1 + ‖x‖ ^ 2) / ‖x‖ ^ 2 := by positivity
    have hsub := Real.log_le_sub_one_of_pos hpos
    have heq : (1 + ‖x‖ ^ 2) / ‖x‖ ^ 2 - 1 = 1 / ‖x‖ ^ 2 := by field_simp; ring
    linarith [hsub, heq.ge, heq.le]
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hlog_nonneg)]
  calc (1 / 2 : ℝ) * Real.log ((1 + ‖x‖ ^ 2) / ‖x‖ ^ 2)
      ≤ (1 / 2 : ℝ) * (1 / ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hlog_le (by norm_num)
    _ = (1 / 2 : ℝ) / ‖x‖ ^ 2 := by ring

/-- **The exact bilinear Hessian of the catenoidal residual.**  Note the leading `‖x‖⁻²` terms of
the two logarithmic Hessians cancel, leaving an `O(‖x‖⁻⁴)` remainder. -/
theorem iteratedFDeriv_two_catenoidResidualFun_apply {x : E} (hx : x ≠ 0) (m : Fin 2 → E) :
    iteratedFDeriv ℝ 2 catenoidResidualFun x m =
      ⟪m 0, m 1⟫_ℝ / (1 + ‖x‖ ^ 2)
        - (2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / (1 + ‖x‖ ^ 2) ^ 2
        - ⟪m 0, m 1⟫_ℝ / ‖x‖ ^ 2
        + (2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4 := by
  have hg2 : ContDiffAt ℝ 2 (fun y : E ↦ Real.log (1 + ‖y‖ ^ 2)) x :=
    contDiff_logOnePlusNormSq.contDiffAt
  have hl2 : ContDiffAt ℝ 2 (fun y : E ↦ Real.log ‖y‖) x :=
    (contDiffAt_norm ℝ hx).log (norm_ne_zero_iff.mpr hx)
  have hφ : ContDiffAt ℝ 2 (fun y : E ↦ (1 / 2 : ℝ) * Real.log (1 + ‖y‖ ^ 2)) x :=
    contDiffAt_const.mul hg2
  have hsplit : (catenoidResidualFun : E → ℝ) =
      (fun y : E ↦ (1 / 2 : ℝ) * Real.log (1 + ‖y‖ ^ 2)) - (fun y : E ↦ Real.log ‖y‖) := by
    funext y; rfl
  rw [hsplit, iteratedFDeriv_sub_apply hφ hl2, ContinuousMultilinearMap.sub_apply]
  have hscale : (fun y : E ↦ (1 / 2 : ℝ) * Real.log (1 + ‖y‖ ^ 2)) =
      (1 / 2 : ℝ) • (fun y : E ↦ Real.log (1 + ‖y‖ ^ 2)) := by
    funext y; simp only [Pi.smul_apply, smul_eq_mul]
  rw [hscale, iteratedFDeriv_const_smul_apply hg2, ContinuousMultilinearMap.smul_apply,
    smul_eq_mul, iteratedFDeriv_two_logOnePlusNormSq_apply,
    iteratedFDeriv_two_log_norm_apply m hx]
  ring

/-- **The residual Hessian decays like `‖x‖⁻⁴` with the genuine constant `A2 = 5`.** -/
theorem abs_iteratedFDeriv_two_catenoidResidualFun_le {x : E} (hx : x ≠ 0) (m : Fin 2 → E) :
    |iteratedFDeriv ℝ 2 catenoidResidualFun x m| ≤ 5 * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 4 := by
  rw [iteratedFDeriv_two_catenoidResidualFun_apply hx m]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx4 : ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
  rw [hx4]
  set w := ‖x‖ ^ 2 with hwdef
  have hw : 0 < w := by rw [hwdef]; exact pow_pos hxpos 2
  have h1w : 0 < 1 + w := by linarith
  have hw2 : 0 < w ^ 2 := pow_pos hw 2
  have hww : 0 < w * (1 + w) := mul_pos hw h1w
  have hwne : w ≠ 0 := ne_of_gt hw
  have h1wne : (1 + w) ≠ 0 := ne_of_gt h1w
  -- bounds on inner products
  have hP : |⟪m 0, m 1⟫_ℝ| ≤ ‖m 0‖ * ‖m 1‖ := abs_real_inner_le_norm _ _
  have hQ : |⟪x, m 0⟫_ℝ| ≤ ‖x‖ * ‖m 0‖ := abs_real_inner_le_norm _ _
  have hS : |⟪x, m 1⟫_ℝ| ≤ ‖x‖ * ‖m 1‖ := abs_real_inner_le_norm _ _
  have hxx : ‖x‖ * ‖x‖ = w := by rw [hwdef]; ring
  have hQS : |⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ| ≤ w * (‖m 0‖ * ‖m 1‖) := by
    rw [abs_mul]
    calc |⟪x, m 0⟫_ℝ| * |⟪x, m 1⟫_ℝ|
        ≤ (‖x‖ * ‖m 0‖) * (‖x‖ * ‖m 1‖) :=
          mul_le_mul hQ hS (abs_nonneg _) (by positivity)
      _ = w * (‖m 0‖ * ‖m 1‖) := by rw [← hxx]; ring
  -- split the exact Hessian into two O(r^-4) pieces
  have hE : ⟪m 0, m 1⟫_ℝ / (1 + w) - (2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / (1 + w) ^ 2
        - ⟪m 0, m 1⟫_ℝ / w + (2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / w ^ 2 =
      ⟪m 0, m 1⟫_ℝ * (1 / (1 + w) - 1 / w) +
        2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ * (1 / w ^ 2 - 1 / (1 + w) ^ 2) := by
    ring
  rw [hE]
  refine (abs_add_le _ _).trans ?_
  -- first piece
  have hbound1 : |⟪m 0, m 1⟫_ℝ * (1 / (1 + w) - 1 / w)| ≤ (‖m 0‖ * ‖m 1‖) / w ^ 2 := by
    rw [abs_mul]
    have he : (1 : ℝ) / (1 + w) - 1 / w = -(1 / (w * (1 + w))) := by field_simp; ring
    rw [he, abs_neg, abs_of_nonneg (le_of_lt (div_pos one_pos hww))]
    have hle : 1 / (w * (1 + w)) ≤ 1 / w ^ 2 := by
      rw [div_le_div_iff₀ hww hw2]; nlinarith [hw]
    calc |⟪m 0, m 1⟫_ℝ| * (1 / (w * (1 + w)))
        ≤ (‖m 0‖ * ‖m 1‖) * (1 / (w * (1 + w))) :=
          mul_le_mul_of_nonneg_right hP (by positivity)
      _ ≤ (‖m 0‖ * ‖m 1‖) * (1 / w ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (‖m 0‖ * ‖m 1‖) / w ^ 2 := by ring
  -- second piece
  have hbound2 : |2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ * (1 / w ^ 2 - 1 / (1 + w) ^ 2)|
      ≤ 4 * (‖m 0‖ * ‖m 1‖) / w ^ 2 := by
    have hdnn : (0 : ℝ) ≤ 1 / w ^ 2 - 1 / (1 + w) ^ 2 := by
      have hde : 1 / w ^ 2 - 1 / (1 + w) ^ 2 = (1 + 2 * w) / (w ^ 2 * (1 + w) ^ 2) := by
        field_simp; ring
      rw [hde]
      apply div_nonneg (by linarith) (le_of_lt (by positivity))
    have hstep1 :
        |2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ * (1 / w ^ 2 - 1 / (1 + w) ^ 2)| =
          |⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ| * (2 * (1 / w ^ 2 - 1 / (1 + w) ^ 2)) := by
      rw [show 2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ * (1 / w ^ 2 - 1 / (1 + w) ^ 2) =
          (⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) * (2 * (1 / w ^ 2 - 1 / (1 + w) ^ 2)) from by ring,
        abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hdnn)]
    rw [hstep1]
    have hle2 : |⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ| * (2 * (1 / w ^ 2 - 1 / (1 + w) ^ 2)) ≤
        (w * (‖m 0‖ * ‖m 1‖)) * (2 * (1 / w ^ 2 - 1 / (1 + w) ^ 2)) :=
      mul_le_mul_of_nonneg_right hQS (mul_nonneg (by norm_num) hdnn)
    refine hle2.trans ?_
    have hkey : 4 * (‖m 0‖ * ‖m 1‖) / w ^ 2 -
        (w * (‖m 0‖ * ‖m 1‖)) * (2 * (1 / w ^ 2 - 1 / (1 + w) ^ 2)) =
          (‖m 0‖ * ‖m 1‖) * (4 + 6 * w) / (w ^ 2 * (1 + w) ^ 2) := by
      field_simp; ring
    have hnn : (0 : ℝ) ≤ (‖m 0‖ * ‖m 1‖) * (4 + 6 * w) / (w ^ 2 * (1 + w) ^ 2) := by
      apply div_nonneg (mul_nonneg (by positivity) (by linarith)) (le_of_lt (by positivity))
    linarith [hkey, hnn]
  calc |⟪m 0, m 1⟫_ℝ * (1 / (1 + w) - 1 / w)| +
        |2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ * (1 / w ^ 2 - 1 / (1 + w) ^ 2)|
      ≤ (‖m 0‖ * ‖m 1‖) / w ^ 2 + 4 * (‖m 0‖ * ‖m 1‖) / w ^ 2 := add_le_add hbound1 hbound2
    _ = 5 * ‖m 0‖ * ‖m 1‖ / w ^ 2 := by ring

end Residual

/-! ### The catenoidal height, its slope bound, and the residual identification -/

/-- The model catenoidal graph height over the exterior of a disc: a rotationally symmetric,
globally `C^∞`, logarithmically growing radial graph. -/
def catenoidHeight (y : GraphBase) : ℝ := (1 / 2 : ℝ) * Real.log (1 + ‖y‖ ^ 2)

/-- The catenoidal height is globally `C²`. -/
theorem contDiff_catenoidHeight : ContDiff ℝ 2 catenoidHeight :=
  contDiff_const.mul contDiff_logOnePlusNormSq

/-- The exact gradient of the catenoidal height. -/
theorem catenoidHeight_fderiv_apply (y w : GraphBase) :
    fderiv ℝ catenoidHeight y w = ⟪y, w⟫_ℝ / (1 + ‖y‖ ^ 2) := by
  have hg : DifferentiableAt ℝ (fun z : GraphBase ↦ Real.log (1 + ‖z‖ ^ 2)) y :=
    (contDiff_logOnePlusNormSq.differentiable (by norm_num)).differentiableAt
  show fderiv ℝ (fun z : GraphBase ↦ (1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2)) y w = _
  rw [fderiv_const_mul hg]
  rw [ContinuousLinearMap.smul_apply, fderiv_logOnePlusNormSq_apply, smul_eq_mul]
  field_simp

/-- **The slope is bounded by the genuine constant `Cslope = 1/2`, at every point.** -/
theorem catenoidHeight_fderiv_norm_le (y : GraphBase) :
    ‖fderiv ℝ catenoidHeight y‖ ≤ (1 / 2 : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  rw [catenoidHeight_fderiv_apply, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2)]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2)]
  calc |⟪y, w⟫_ℝ| ≤ ‖y‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ (1 / 2 : ℝ) * ‖w‖ * (1 + ‖y‖ ^ 2) := by
      nlinarith [mul_nonneg (norm_nonneg w) (sq_nonneg (‖y‖ - 1)), norm_nonneg y, norm_nonneg w]

/-- The literal Cartesian regular-end residual of the catenoidal height (with log-coefficient
`a = 1`, no constant, no dipole) is exactly the radial residual `catenoidResidualFun`. -/
theorem cartesianRegularResidual_catenoidHeight :
    cartesianRegularResidual catenoidHeight 1 0 (0, 0) = (catenoidResidualFun : GraphBase → ℝ) := by
  funext x
  simp only [cartesianRegularResidual, catenoidHeight, catenoidResidualFun]
  ring

/-! ### The catenoidal `C2RegularGraphEndDatum` and `LiteralRegularGraphEndDatum` -/

/-- **A concrete `C2RegularGraphEndDatum` with genuinely nonzero asymptotic constants** for the
model catenoidal height `f(x) = (1/2)·log(1+‖x‖²)`.  The residual constant `A0 = 1/2`, the
second-order constant `A2 = 5`, and the slope bound `Cslope = 1/2` are all genuine and nonzero, and
each is proved from the actual asymptotics — none is specialized to vanish. -/
def catenoidC2RegularGraphEndDatum {R : ℝ} (hR : 0 < R) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    C2RegularGraphEndDatum positiveExteriorGraphModel
      (exteriorGraphC2Immersion (R := R) (f := catenoidHeight) contDiff_catenoidHeight) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  exact
    { R := R
      hR := hR
      f := catenoidHeight
      hf := contDiff_catenoidHeight
      identification := exteriorGraphC2SmoothEnd hR contDiff_catenoidHeight
      a := 1
      b0 := 0
      C := (0, 0)
      A0 := 1 / 2
      A2 := 5
      Cslope := 1 / 2
      hA0 := by norm_num
      hA2 := by norm_num
      hCslope := by norm_num
      residual_value := fun x => by
        have hx : (x : GraphBase) ≠ 0 := by
          have hpos : 0 < ‖(x : GraphBase)‖ := lt_trans hR x.2
          exact norm_pos_iff.mp hpos
        rw [cartesianRegularResidual_catenoidHeight]
        exact abs_catenoidResidualFun_le hx
      residual_hessian := fun x m => by
        have hx : (x : GraphBase) ≠ 0 := by
          have hpos : 0 < ‖(x : GraphBase)‖ := lt_trans hR x.2
          exact norm_pos_iff.mp hpos
        rw [cartesianRegularResidual_catenoidHeight]
        exact abs_iteratedFDeriv_two_catenoidResidualFun_le hx m
      slope := fun p => catenoidHeight_fderiv_norm_le _ }

/-- **The concrete `LiteralRegularGraphEndDatum`** of the model catenoidal end, obtained from the
automatic assembly.  Its transport fields are the area-measure and Hessian-norm identities of the
genuine immersion; its analytic fields are the honest nonzero residual (`A0 = 1/2`), second-order
(`A2 = 5`), and slope (`Cslope = 1/2`) estimates proved above. -/
def catenoidLiteralRegularGraphEndDatum {R : ℝ} (hR : 0 < R) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    let F := exteriorGraphC2Immersion (R := R) (f := catenoidHeight) contDiff_catenoidHeight
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    LiteralRegularGraphEndDatum positiveExteriorGraphModel (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis (immersionPlanarRadius F)
      (inducedLeviConnection F) finrank_graphBase F := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  exact (catenoidC2RegularGraphEndDatum hR).toLiteralRegularGraphEndDatum
    positiveExteriorGraphModel finrank_graphBase

/-- **Non-vacuity.**  For every `R > 0` the concrete catenoidal `LiteralRegularGraphEndDatum` is
inhabited. -/
theorem nonempty_catenoidLiteralRegularGraphEndDatum {R : ℝ} (hR : 0 < R) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    let F := exteriorGraphC2Immersion (R := R) (f := catenoidHeight) contDiff_catenoidHeight
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Nonempty (LiteralRegularGraphEndDatum positiveExteriorGraphModel (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis (immersionPlanarRadius F)
      (inducedLeviConnection F) finrank_graphBase F) :=
  ⟨catenoidLiteralRegularGraphEndDatum hR⟩

end SteklovLean.CatenoidEndWitness

section AxiomCheck

/-- info: 'SteklovLean.CatenoidEndWitness.abs_catenoidResidualFun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWitness.abs_catenoidResidualFun_le

/-- info: 'SteklovLean.CatenoidEndWitness.iteratedFDeriv_two_catenoidResidualFun_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWitness.iteratedFDeriv_two_catenoidResidualFun_apply

/-- info: 'SteklovLean.CatenoidEndWitness.abs_iteratedFDeriv_two_catenoidResidualFun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWitness.abs_iteratedFDeriv_two_catenoidResidualFun_le

/-- info: 'SteklovLean.CatenoidEndWitness.catenoidHeight_fderiv_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWitness.catenoidHeight_fderiv_norm_le

/-- info: 'SteklovLean.CatenoidEndWitness.catenoidC2RegularGraphEndDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWitness.catenoidC2RegularGraphEndDatum

/-- info: 'SteklovLean.CatenoidEndWitness.catenoidLiteralRegularGraphEndDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWitness.catenoidLiteralRegularGraphEndDatum

/-- info: 'SteklovLean.CatenoidEndWitness.nonempty_catenoidLiteralRegularGraphEndDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWitness.nonempty_catenoidLiteralRegularGraphEndDatum

end AxiomCheck
