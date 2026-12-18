module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidLiteralWitness
public import SteklovLean.CatenoidEndWitness

@[expose] public section

/-!
# The literal minimal-catenoid `C²` regular graph-end datum

## Scope and limitations (read before the results)

The companion `CatenoidEndWitness` assembled a `C2RegularGraphEndDatum` for the **smooth model**
`(1/2)·log(1+‖x‖²)` (an easy globally-`C^∞` radial graph, but *not* a minimal graph), with the
honestly computed constants `A0 = 1/2`, `A2 = 5`, `Cslope = 1/2`.  The prior `CatenoidLiteralWitness`
built the **literal** minimal-catenoid immersion `x ↦ (x, arccosh‖x‖)` (via a `C²` neck cutoff) and
its honest `A0 = 1` residual bound, but left the *second-order* (Hessian) residual bound — the one
analytic obstruction — unproved.

This module closes that gap and assembles the literal datum:

* `iteratedFDeriv_two_comp_normSq` — a **general radial-Hessian formula**: for a scalar `ρ` that is
  `C²` near `‖x‖²`, the second Fréchet derivative of `y ↦ ρ(‖y‖²)` is the exact bilinear form
  `ρ''(‖x‖²)·4⟪x,m₀⟫⟪x,m₁⟫ + ρ'(‖x‖²)·2⟪m₀,m₁⟫`.  This isolates all vector calculus from the
  scalar `arccosh` calculus.
* `abs_iteratedFDeriv_two_arcoshResidualNormSq_le` — the **arccosh residual Hessian bound**
  `|D²R_f(x)[m]| ≤ A2·‖m₀‖‖m₁‖/‖x‖⁴` on the exterior `{R < ‖x‖}`, the honest catenoidal `O(r⁻⁴)`
  second-order estimate, with the genuinely nonzero constant `A2 = 5/w_R + 3/w_R³`,
  `w_R = √(1 - 1/R²) = √(R²−1)/R`, computed from the tight scalar bounds `|ρ'(s)| = O(s⁻²)`,
  `|ρ''(s)| = O(s⁻³)` proved here (`ρ(s) = log((1+√(1−1/s))/2)` is the residual as a function of
  `s = ‖x‖²`).
* `catenoidLiteralC2RegularGraphEndDatum` / `catenoidLiteralLiteralRegularGraphEndDatum` — the
  concrete literal minimal-catenoid `C2RegularGraphEndDatum` and its `LiteralRegularGraphEndDatum`,
  with the honest, nonzero constants `A0 = 1`, `A2 = 5/w_R + 3/w_R³`, `Cslope = 1/√(R²−1)`.

## The global-minimality wall (why this is not wired into fields 1/13)

This datum is **not** fed to `coordinateKernelPackageOfFiniteC2RegularGraphEnds`.  That assembler
requires **global** `IsMinimalImmersion F` (`RegularEndCoordinateAutomaticAssembly.lean:178`).  The
neck-cutoff catenoid is minimal *only* on the exterior `{1 < ‖x‖}`; on the cutoff/neck region the
ambient coordinates are genuinely non-harmonic (`lap(xco) ≠ 0`), so no honest fields-1/13 witness
exists on this surface.  This is a geometry-fidelity witness (catenoidal, `|II| = O(r⁻²) ≠ 0`) at
the **end** level only, closing the "only planar/flat witness" gap at that level; it is **not** a
ledger promotion.
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold RealInnerProductSpace InnerProductSpace

noncomputable section

namespace SteklovLean.CatenoidLiteralRegularEndDatum

open SteklovLean
open SteklovLean.CatenoidArccoshAsymptotics
open SteklovLean.CatenoidLiteralWitness
open SteklovLean.RegularEndGraph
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
open SteklovLean.HuberOssermanGraphCarrier

set_option linter.style.haveILetI false

/-! ## Section 1. The general radial-Hessian formula for `y ↦ ρ(‖y‖²)` -/

section GeneralRadial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first Fréchet derivative of `y ↦ ρ(‖y‖²)`, from a scalar derivative of `ρ` at `‖y‖²`. -/
theorem hasFDerivAt_comp_normSq {ρ : ℝ → ℝ} {ρ' : ℝ} {y : E}
    (h : HasDerivAt ρ ρ' (‖y‖ ^ 2)) :
    HasFDerivAt (fun z : E => ρ (‖z‖ ^ 2)) (ρ' • (2 • innerSL ℝ y)) y := by
  have hN : HasFDerivAt (fun z : E => ‖z‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  exact h.comp_hasFDerivAt y hN

/-- Value form of the first derivative. -/
theorem fderiv_comp_normSq_apply {ρ : ℝ → ℝ} {ρ' : ℝ} {y v : E}
    (h : HasDerivAt ρ ρ' (‖y‖ ^ 2)) :
    fderiv ℝ (fun z : E => ρ (‖z‖ ^ 2)) y v = ρ' * (2 * ⟪y, v⟫_ℝ) := by
  rw [(hasFDerivAt_comp_normSq h).fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]

/-- Generic flip: for a `C²` scalar field `G`, differentiating a fixed directional derivative
recovers the second derivative with slots reversed. -/
theorem fderiv_fderiv_flip {G : E → ℝ} {x v w : E} (hG : ContDiffAt ℝ 2 G x) :
    fderiv ℝ (fun y => fderiv ℝ G y v) x w = fderiv ℝ (fderiv ℝ G) x w v := by
  have hc : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu : DifferentiableAt ℝ (fun _ : E => v) x := differentiableAt_const _
  have happly := fderiv_clm_apply (c := fderiv ℝ G) (u := fun _ : E => v) hc hu
  have happly_w := congrArg (fun L => L w) happly
  calc
    fderiv ℝ (fun y => fderiv ℝ G y v) x w =
        (fderiv ℝ G x ∘SL fderiv ℝ (fun _ : E => v) x +
          (fderiv ℝ (fderiv ℝ G) x).flip v) w := happly_w
    _ = fderiv ℝ (fderiv ℝ G) x w v := by
      rw [ContinuousLinearMap.add_apply, fderiv_const_apply,
        ContinuousLinearMap.comp_zero, zero_apply, zero_add, ContinuousLinearMap.flip_apply]

/-- **The general radial-Hessian formula.**  If `ρ` is `C²` near `‖x‖²`, equals `D1` (its first
derivative) eventually, and `D1` has derivative `d2` at `‖x‖²`, then the second Fréchet derivative of
`y ↦ ρ(‖y‖²)` is the exact bilinear form
`d2·(4⟪x,m₀⟫⟪x,m₁⟫) + D1(‖x‖²)·(2⟪m₀,m₁⟫)`. -/
theorem iteratedFDeriv_two_comp_normSq {ρ D1 : ℝ → ℝ} {d2 : ℝ} {x : E}
    (hC2 : ContDiffAt ℝ 2 (fun z : E => ρ (‖z‖ ^ 2)) x)
    (hρ : ∀ᶠ y in nhds x, HasDerivAt ρ (D1 (‖y‖ ^ 2)) (‖y‖ ^ 2))
    (hD1 : HasDerivAt D1 d2 (‖x‖ ^ 2)) (m : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun z : E => ρ (‖z‖ ^ 2)) x m =
      d2 * (4 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) + D1 (‖x‖ ^ 2) * (2 * ⟪m 0, m 1⟫_ℝ) := by
  rw [iteratedFDeriv_two_apply, ← fderiv_fderiv_flip (v := m 1) (w := m 0) hC2]
  -- rewrite the inner directional-derivative function to its explicit form near `x`
  have hev : (fun y : E => fderiv ℝ (fun z : E => ρ (‖z‖ ^ 2)) y (m 1)) =ᶠ[nhds x]
      (fun y : E => D1 (‖y‖ ^ 2) * (2 * ⟪y, m 1⟫_ℝ)) := by
    filter_upwards [hρ] with y hy
    exact fderiv_comp_normSq_apply hy
  rw [hev.fderiv_eq]
  -- product rule for `y ↦ D1(‖y‖²) · (2⟪y, m1⟫)`
  have hg1 : HasFDerivAt (fun z : E => D1 (‖z‖ ^ 2)) (d2 • (2 • innerSL ℝ x)) x :=
    hasFDerivAt_comp_normSq hD1
  have hcoe : (⇑((2 : ℝ) • innerSLFlip ℝ (m 1)) : E → ℝ) = fun y => (2 : ℝ) * ⟪y, m 1⟫_ℝ := by
    funext y
    simp only [ContinuousLinearMap.smul_apply, innerSLFlip_apply_apply, smul_eq_mul]
  have hg2 : HasFDerivAt (fun y : E => (2 : ℝ) * ⟪y, m 1⟫_ℝ)
      ((2 : ℝ) • innerSLFlip ℝ (m 1)) x := by
    rw [← hcoe]; exact ContinuousLinearMap.hasFDerivAt _
  have hmul : HasFDerivAt (fun y : E => D1 (‖y‖ ^ 2) * ((2 : ℝ) * ⟪y, m 1⟫_ℝ))
      (D1 (‖x‖ ^ 2) • ((2 : ℝ) • innerSLFlip ℝ (m 1)) +
        ((2 : ℝ) * ⟪x, m 1⟫_ℝ) • (d2 • (2 • innerSL ℝ x))) x := hg1.mul hg2
  rw [hmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [innerSLFlip_apply_apply]
  ring

end GeneralRadial

/-! ## Section 2. The scalar `arccosh` residual as a function of `s = ‖x‖²`

The regular-end residual `arccosh r − log(2r)` equals `log((1+√(1−r⁻²))/2)` (see
`arcosh_residual_eq`).  With `s = r² = ‖x‖²` this is the scalar function
`resScalar s = log((1 + √(1 − 1/s))/2)`, defined for `s > 1`.  We compute its first derivative
`resScalarD1` and second derivative `resScalarD2` and bound both, exhibiting the essential
cancellation as clean `O(s⁻²)` / `O(s⁻³)` decay. -/

section Scalar

/-- `w s = √(1 − 1/s)`, the radial factor; on `s > 1` it lies in `(0, 1)`. -/
def wFun (s : ℝ) : ℝ := Real.sqrt (1 - s⁻¹)

theorem wFun_pos {s : ℝ} (hs : 1 < s) : 0 < wFun s := by
  have : (0 : ℝ) < 1 - s⁻¹ := by
    have hs0 : (0 : ℝ) < s := lt_trans one_pos hs
    have : s⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; exact hs
    linarith
  exact Real.sqrt_pos.mpr this

theorem wFun_sq {s : ℝ} (hs : 1 < s) : wFun s ^ 2 = 1 - s⁻¹ := by
  have hs0 : (0 : ℝ) < s := lt_trans one_pos hs
  have : (0 : ℝ) ≤ 1 - s⁻¹ := by
    have : s⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; exact hs
    linarith
  exact Real.sq_sqrt this

theorem wFun_lt_one {s : ℝ} (hs : 1 < s) : wFun s < 1 := by
  have hs0 : (0 : ℝ) < s := lt_trans one_pos hs
  have h1 : wFun s ^ 2 < 1 := by
    rw [wFun_sq hs]
    have : (0 : ℝ) < s⁻¹ := by positivity
    linarith
  nlinarith [wFun_pos hs, h1]

/-- The residual as a function of `s = ‖x‖²`: `log((1 + √(1 − 1/s))/2)`. -/
def resScalar (s : ℝ) : ℝ := Real.log ((1 + wFun s) / 2)

/-- The first derivative `resScalar'(s) = 1/(2 s² w (1+w))`, written in partial-fraction form. -/
def resScalarD1 (s : ℝ) : ℝ := (1 / (2 * s ^ 2)) * ((wFun s)⁻¹ - (1 + wFun s)⁻¹)

/-- The second derivative `resScalar''(s)`. -/
def resScalarD2 (s : ℝ) : ℝ :=
  (-1 / s ^ 3) * ((wFun s)⁻¹ - (1 + wFun s)⁻¹) +
    (1 / (4 * s ^ 4 * wFun s)) * ((1 + wFun s)⁻¹ ^ 2 - (wFun s)⁻¹ ^ 2)

/-- `w` has derivative `1/(2 s² w)` on `s > 1`. -/
theorem hasDerivAt_wFun {s : ℝ} (hs : 1 < s) :
    HasDerivAt wFun (1 / (2 * s ^ 2 * wFun s)) s := by
  have hs0 : (0 : ℝ) < s := lt_trans one_pos hs
  have hu_pos : (0 : ℝ) < 1 - s⁻¹ := by
    have : s⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; exact hs
    linarith
  have hu : HasDerivAt (fun s : ℝ => 1 - s⁻¹) (1 / s ^ 2) s := by
    have := (hasDerivAt_inv (ne_of_gt hs0)).const_sub 1
    simpa [one_div, sub_neg_eq_add, neg_neg] using this
  have hsqrt : HasDerivAt wFun
      (1 / (2 * Real.sqrt (1 - s⁻¹)) * (1 / s ^ 2)) s :=
    (Real.hasDerivAt_sqrt (ne_of_gt hu_pos)).comp s hu
  convert hsqrt using 1
  have hwne : Real.sqrt (1 - s⁻¹) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
  show 1 / (2 * s ^ 2 * wFun s) = 1 / (2 * Real.sqrt (1 - s⁻¹)) * (1 / s ^ 2)
  rw [show wFun s = Real.sqrt (1 - s⁻¹) from rfl]
  field_simp

/-- `resScalar` has derivative `resScalarD1 s` on `s > 1`. -/
theorem hasDerivAt_resScalar {s : ℝ} (hs : 1 < s) :
    HasDerivAt resScalar (resScalarD1 s) s := by
  have hs0 : (0 : ℝ) < s := lt_trans one_pos hs
  have hw := hasDerivAt_wFun hs
  have hwpos := wFun_pos hs
  have hwne : wFun s ≠ 0 := ne_of_gt hwpos
  have h1w : (0 : ℝ) < 1 + wFun s := by linarith
  have h1wne : (1 + wFun s) ≠ 0 := ne_of_gt h1w
  -- (1 + w)/2 has derivative w'/2
  have hk : HasDerivAt (fun s : ℝ => (1 + wFun s) / 2)
      ((1 / (2 * s ^ 2 * wFun s)) / 2) s :=
    (hw.const_add 1).div_const 2
  have hkpos : (0 : ℝ) < (1 + wFun s) / 2 := by positivity
  have hlog : HasDerivAt resScalar
      (((1 + wFun s) / 2)⁻¹ * ((1 / (2 * s ^ 2 * wFun s)) / 2)) s :=
    (Real.hasDerivAt_log (ne_of_gt hkpos)).comp s hk
  convert hlog using 1
  rw [resScalarD1]
  have hs2ne : (s ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- `resScalarD1` has derivative `resScalarD2 s` on `s > 1`. -/
theorem hasDerivAt_resScalarD1 {s : ℝ} (hs : 1 < s) :
    HasDerivAt resScalarD1 (resScalarD2 s) s := by
  have hs0 : (0 : ℝ) < s := lt_trans one_pos hs
  have hw := hasDerivAt_wFun hs
  have hwpos := wFun_pos hs
  have hwne : wFun s ≠ 0 := ne_of_gt hwpos
  have h1w : (0 : ℝ) < 1 + wFun s := by linarith
  have h1wne : (1 + wFun s) ≠ 0 := ne_of_gt h1w
  -- A(s) = 1/(2 s²)
  have hA : HasDerivAt (fun s : ℝ => 1 / (2 * s ^ 2)) (-1 / s ^ 3) s := by
    have hpow : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (2 * (2 * s)) s := by
      have := (hasDerivAt_pow 2 s).const_mul 2
      simpa using this
    have hinv := hpow.inv (show (2 * s ^ 2 : ℝ) ≠ 0 by positivity)
    have hfun : (fun s : ℝ => 1 / (2 * s ^ 2)) = (fun s : ℝ => 2 * s ^ 2)⁻¹ := by
      funext y; simp [Pi.inv_apply, one_div]
    have hval : -(2 * (2 * s)) / (2 * s ^ 2) ^ 2 = -1 / s ^ 3 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [hval] at hinv
    rw [hfun]
    exact hinv
  -- B(s) = w⁻¹ - (1+w)⁻¹
  have hwinv : HasDerivAt (fun s : ℝ => (wFun s)⁻¹)
      (-(1 / (2 * s ^ 2 * wFun s)) / wFun s ^ 2) s := hw.inv hwne
  have h1winv : HasDerivAt (fun s : ℝ => (1 + wFun s)⁻¹)
      (-(1 / (2 * s ^ 2 * wFun s)) / (1 + wFun s) ^ 2) s := (hw.const_add 1).inv h1wne
  have hB : HasDerivAt (fun s : ℝ => (wFun s)⁻¹ - (1 + wFun s)⁻¹)
      (-(1 / (2 * s ^ 2 * wFun s)) / wFun s ^ 2 -
        -(1 / (2 * s ^ 2 * wFun s)) / (1 + wFun s) ^ 2) s := hwinv.sub h1winv
  have hmul : HasDerivAt resScalarD1
      ((-1 / s ^ 3) * ((wFun s)⁻¹ - (1 + wFun s)⁻¹) +
        (1 / (2 * s ^ 2)) *
          (-(1 / (2 * s ^ 2 * wFun s)) / wFun s ^ 2 -
            -(1 / (2 * s ^ 2 * wFun s)) / (1 + wFun s) ^ 2)) s := hA.mul hB
  convert hmul using 1
  rw [resScalarD2]
  field_simp
  ring

/-- `resScalar` is `C²` on `s > 1`. -/
theorem contDiffAt_resScalar {s : ℝ} (hs : 1 < s) : ContDiffAt ℝ 2 resScalar s := by
  have hs0 : (0 : ℝ) < s := lt_trans one_pos hs
  have hu_pos : (0 : ℝ) < 1 - s⁻¹ := by
    have : s⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; exact hs
    linarith
  have h_inv : ContDiffAt ℝ 2 (fun s : ℝ => s⁻¹) s := contDiffAt_inv (𝕜 := ℝ) (ne_of_gt hs0)
  have h_u : ContDiffAt ℝ 2 (fun s : ℝ => 1 - s⁻¹) s := contDiffAt_const.sub h_inv
  have h_w : ContDiffAt ℝ 2 (fun s : ℝ => Real.sqrt (1 - s⁻¹)) s :=
    (Real.contDiffAt_sqrt (ne_of_gt hu_pos)).comp s h_u
  have h_k : ContDiffAt ℝ 2 (fun s : ℝ => (1 + Real.sqrt (1 - s⁻¹)) / 2) s :=
    (contDiffAt_const.add h_w).div_const 2
  have hkpos : (0 : ℝ) < (1 + Real.sqrt (1 - s⁻¹)) / 2 := by positivity
  have : ContDiffAt ℝ 2 resScalar s :=
    (Real.contDiffAt_log.2 (ne_of_gt hkpos)).comp s h_k
  exact this

/-! ### Lower bound on `w` and the tight `O(s⁻²)`/`O(s⁻³)` scalar bounds -/

/-- `wFun` increases with `s`, so on the exterior `R² ≤ s` it is bounded below by `wFun (R²)`. -/
theorem wFun_R2_le {R s : ℝ} (hR : 1 < R) (hs : R ^ 2 ≤ s) : wFun (R ^ 2) ≤ wFun s := by
  have hR2 : (1 : ℝ) < R ^ 2 := by nlinarith
  have hR2pos : (0 : ℝ) < R ^ 2 := lt_trans one_pos hR2
  apply Real.sqrt_le_sqrt
  have hinv : s⁻¹ ≤ (R ^ 2)⁻¹ := inv_anti₀ hR2pos hs
  linarith

/-- `|resScalar'(s)| ≤ 1/(2 w_R s²)`, `w_R = wFun R²`: the genuine `O(s⁻²)` first-order decay. -/
theorem abs_resScalarD1_le {R s : ℝ} (hR : 1 < R) (hs : R ^ 2 ≤ s) :
    |resScalarD1 s| ≤ 1 / (2 * wFun (R ^ 2) * s ^ 2) := by
  have hR2 : (1 : ℝ) < R ^ 2 := by nlinarith
  have hs1 : 1 < s := lt_of_lt_of_le hR2 hs
  have hs0 : (0 : ℝ) < s := lt_trans one_pos hs1
  have hwpos := wFun_pos hs1
  have hwne : wFun s ≠ 0 := ne_of_gt hwpos
  have h1w : (0 : ℝ) < 1 + wFun s := by linarith
  have hwL_pos : 0 < wFun (R ^ 2) := wFun_pos hR2
  have hwLw : wFun (R ^ 2) ≤ wFun s := wFun_R2_le hR hs
  have heq : resScalarD1 s = 1 / (2 * s ^ 2 * wFun s * (1 + wFun s)) := by
    rw [resScalarD1]; field_simp; ring
  have hnn : 0 ≤ resScalarD1 s := by rw [heq]; positivity
  rw [abs_of_nonneg hnn, heq]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_pos (mul_pos (by positivity : (0:ℝ) < 2) (pow_pos hs0 2)) hwpos,
    sq_nonneg (wFun s), mul_nonneg (le_of_lt (pow_pos hs0 2)) (sq_nonneg (wFun s)),
    mul_le_mul_of_nonneg_left hwLw (le_of_lt (mul_pos (by positivity : (0:ℝ) < 2) (pow_pos hs0 2)))]

/-- `|resScalar''(s)| ≤ (1/w_R + 3/(4 w_R³))/s³`: the genuine `O(s⁻³)` second-order decay, the
essential cancellation making the arccosh residual Hessian `O(r⁻⁴)`. -/
theorem abs_resScalarD2_le {R s : ℝ} (hR : 1 < R) (hs : R ^ 2 ≤ s) :
    |resScalarD2 s| ≤ (1 / wFun (R ^ 2) + 3 / (4 * wFun (R ^ 2) ^ 3)) / s ^ 3 := by
  have hR2 : (1 : ℝ) < R ^ 2 := by nlinarith
  have hs1 : 1 < s := lt_of_lt_of_le hR2 hs
  have hs0 : (0 : ℝ) < s := lt_trans one_pos hs1
  have hs1le : (1 : ℝ) ≤ s := le_of_lt hs1
  have hwpos := wFun_pos hs1
  have hwne : wFun s ≠ 0 := ne_of_gt hwpos
  have hwle1 : wFun s ≤ 1 := (wFun_lt_one hs1).le
  have h1w : (0 : ℝ) < 1 + wFun s := by linarith
  have hwL_pos : 0 < wFun (R ^ 2) := wFun_pos hR2
  have hwLw : wFun (R ^ 2) ≤ wFun s := wFun_R2_le hR hs
  set w := wFun s
  set wL := wFun (R ^ 2)
  set T1 : ℝ := (-1 / s ^ 3) * (w⁻¹ - (1 + w)⁻¹) with hT1def
  set T2 : ℝ := (1 / (4 * s ^ 4 * w)) * ((1 + w)⁻¹ ^ 2 - w⁻¹ ^ 2) with hT2def
  have hsum : resScalarD2 s = T1 + T2 := by rw [resScalarD2]
  -- partial fractions
  have hpf1 : w⁻¹ - (1 + w)⁻¹ = 1 / (w * (1 + w)) := by field_simp; ring
  have hpf2 : (1 + w)⁻¹ ^ 2 - w⁻¹ ^ 2 = -((2 * w + 1) / (w ^ 2 * (1 + w) ^ 2)) := by
    field_simp; ring
  have hwwL : wL ≤ w * (1 + w) := by nlinarith [sq_nonneg w, hwLw, hwpos]
  -- |T1| bound
  have hT1abs : |T1| = (1 / s ^ 3) * (1 / (w * (1 + w))) := by
    rw [hT1def, abs_mul, hpf1,
      show (-1 / s ^ 3 : ℝ) = -(1 / s ^ 3) from by ring, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / s ^ 3),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (w * (1 + w)))]
  have hT1 : |T1| ≤ 1 / (wL * s ^ 3) := by
    rw [hT1abs]
    have hle : 1 / (w * (1 + w)) ≤ 1 / wL := one_div_le_one_div_of_le hwL_pos hwwL
    calc (1 / s ^ 3) * (1 / (w * (1 + w)))
        ≤ (1 / s ^ 3) * (1 / wL) := by
          apply mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / (wL * s ^ 3) := by ring
  -- |T2| bound
  have hT2abs : |T2| = (2 * w + 1) / (4 * s ^ 4 * w ^ 3 * (1 + w) ^ 2) := by
    rw [hT2def, abs_mul, hpf2, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * s ^ 4 * w)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * w + 1) / (w ^ 2 * (1 + w) ^ 2))]
    field_simp
  have hwL3w3 : wL ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (le_of_lt hwL_pos) hwLw 3
  have hone_le : (1 : ℝ) ≤ (1 + w) ^ 2 := by nlinarith [hwpos]
  have hs34 : s ^ 3 ≤ s ^ 4 := by nlinarith [pow_pos hs0 3, hs1le]
  have hT2 : |T2| ≤ 3 / (4 * wL ^ 3 * s ^ 3) := by
    rw [hT2abs, div_le_div_iff₀ (by positivity) (by positivity)]
    -- goal: (2w+1)*(4 wL³ s³) ≤ 3*(4 s⁴ w³ (1+w)²)
    have key1 : (2 * w + 1) * wL ^ 3 ≤ 3 * w ^ 3 := by
      have h := mul_le_mul (show (2 * w + 1) ≤ 3 by linarith) hwL3w3
        (le_of_lt (pow_pos hwL_pos 3)) (by norm_num : (0 : ℝ) ≤ 3)
      linarith
    have key2 : (1 : ℝ) ≤ s * (1 + w) ^ 2 := by
      have h := mul_le_mul hs1le hone_le (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hs0)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left key1 (by positivity : (0 : ℝ) ≤ 4 * s ^ 3),
      mul_le_mul_of_nonneg_left key2 (by positivity : (0 : ℝ) ≤ 12 * w ^ 3 * s ^ 3)]
  calc |resScalarD2 s| = |T1 + T2| := by rw [hsum]
    _ ≤ |T1| + |T2| := abs_add_le _ _
    _ ≤ 1 / (wL * s ^ 3) + 3 / (4 * wL ^ 3 * s ^ 3) := by gcongr
    _ = (1 / wL + 3 / (4 * wL ^ 3)) / s ^ 3 := by
        have hwLne : wL ≠ 0 := ne_of_gt hwL_pos
        have hsne : s ≠ 0 := ne_of_gt hs0
        field_simp

end Scalar

/-! ## Section 3. The arccosh residual Hessian bound `O(‖x‖⁻⁴)` -/

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The genuinely nonzero second-order (Hessian) constant `A2 = 5/w_R + 3/w_R³`,
`w_R = wFun (R²) = √(1 − 1/R²) = √(R²−1)/R`. -/
def catA2 (R : ℝ) : ℝ := 5 / wFun (R ^ 2) + 3 / wFun (R ^ 2) ^ 3

theorem catA2_pos {R : ℝ} (hR : 1 < R) : 0 < catA2 R := by
  have hR2 : (1 : ℝ) < R ^ 2 := by nlinarith
  have hwL : 0 < wFun (R ^ 2) := wFun_pos hR2
  rw [catA2]; positivity

/-- **The arccosh residual Hessian bound.**  For the residual as a function of `s = ‖x‖²`,
`ψ(y) = resScalar (‖y‖²)`, on the exterior `{R < ‖x‖}` the second Fréchet derivative decays like
`‖x‖⁻⁴` with the genuine catenoidal constant `A2 = catA2 R ≠ 0`:
`|D²ψ(x)[m]| ≤ A2·‖m₀‖‖m₁‖/‖x‖⁴`. -/
theorem abs_iteratedFDeriv_two_resScalarNormSq_le {R : ℝ} (hR : 1 < R) {x : E} (hxR : R < ‖x‖)
    (m : Fin 2 → E) :
    |iteratedFDeriv ℝ 2 (fun z : E => resScalar (‖z‖ ^ 2)) x m| ≤
      catA2 R * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 4 := by
  have hR0 : (0 : ℝ) < R := lt_trans one_pos hR
  have hxpos : 0 < ‖x‖ := lt_trans hR0 hxR
  have hx1n : 1 < ‖x‖ := lt_trans hR hxR
  have hxne : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hxpos)
  set s := ‖x‖ ^ 2 with hsdef
  have hs1 : 1 < s := by rw [hsdef]; nlinarith [hx1n, hxpos]
  have hsR : R ^ 2 ≤ s := by rw [hsdef]; nlinarith [hxR, hxpos, hR0]
  have hR2 : (1 : ℝ) < R ^ 2 := by nlinarith
  set wL := wFun (R ^ 2) with hwLdef
  have hwLpos : 0 < wL := wFun_pos hR2
  -- general radial-Hessian formula
  have hNC2 : ContDiffAt ℝ 2 (fun z : E => ‖z‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hRC2 : ContDiffAt ℝ 2 resScalar (‖x‖ ^ 2) := contDiffAt_resScalar hs1
  have hC2 : ContDiffAt ℝ 2 (fun z : E => resScalar (‖z‖ ^ 2)) x := by
    have hcomp := hRC2.comp x hNC2
    exact hcomp
  have hρ : ∀ᶠ y in nhds x, HasDerivAt resScalar (resScalarD1 (‖y‖ ^ 2)) (‖y‖ ^ 2) := by
    have hset : {y : E | 1 < ‖y‖} ∈ nhds x :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hx1n
    filter_upwards [hset] with y hy
    have : 1 < ‖y‖ ^ 2 := by nlinarith [hy, norm_nonneg y]
    exact hasDerivAt_resScalar this
  have hD1 : HasDerivAt resScalarD1 (resScalarD2 (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    hasDerivAt_resScalarD1 hs1
  rw [iteratedFDeriv_two_comp_normSq hC2 hρ hD1 m]
  -- scalar decay bounds
  have hd2 : |resScalarD2 s| ≤ (1 / wL + 3 / (4 * wL ^ 3)) / s ^ 3 := abs_resScalarD2_le hR hsR
  have hd1 : |resScalarD1 s| ≤ 1 / (2 * wL * s ^ 2) := abs_resScalarD1_le hR hsR
  have hPnn : (0 : ℝ) ≤ ‖m 0‖ * ‖m 1‖ := by positivity
  -- bound the two bilinear pieces
  have hA : |resScalarD2 s * (4 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ)| ≤
      ((1 / wL + 3 / (4 * wL ^ 3)) / s ^ 3) * (4 * ‖x‖ ^ 2 * (‖m 0‖ * ‖m 1‖)) := by
    rw [abs_mul]
    have h1 : |4 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ| ≤ 4 * ‖x‖ ^ 2 * (‖m 0‖ * ‖m 1‖) := by
      rw [show 4 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ = 4 * (⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_mul]
      calc 4 * (|⟪x, m 0⟫_ℝ| * |⟪x, m 1⟫_ℝ|)
          ≤ 4 * ((‖x‖ * ‖m 0‖) * (‖x‖ * ‖m 1‖)) := by
            gcongr <;> [exact abs_real_inner_le_norm x (m 0); exact abs_real_inner_le_norm x (m 1)]
        _ = 4 * ‖x‖ ^ 2 * (‖m 0‖ * ‖m 1‖) := by ring
    exact mul_le_mul hd2 h1 (abs_nonneg _) (by positivity)
  have hB : |resScalarD1 s * (2 * ⟪m 0, m 1⟫_ℝ)| ≤
      (1 / (2 * wL * s ^ 2)) * (2 * (‖m 0‖ * ‖m 1‖)) := by
    rw [abs_mul]
    have h1 : |2 * ⟪m 0, m 1⟫_ℝ| ≤ 2 * (‖m 0‖ * ‖m 1‖) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      gcongr
      exact abs_real_inner_le_norm (m 0) (m 1)
    exact mul_le_mul hd1 h1 (abs_nonneg _) (by positivity)
  have hx4 : ‖x‖ ^ 4 = s ^ 2 := by rw [hsdef]; ring
  calc |resScalarD2 s * (4 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) + resScalarD1 s * (2 * ⟪m 0, m 1⟫_ℝ)|
      ≤ |resScalarD2 s * (4 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ)| +
          |resScalarD1 s * (2 * ⟪m 0, m 1⟫_ℝ)| := abs_add_le _ _
    _ ≤ ((1 / wL + 3 / (4 * wL ^ 3)) / s ^ 3) * (4 * ‖x‖ ^ 2 * (‖m 0‖ * ‖m 1‖)) +
          (1 / (2 * wL * s ^ 2)) * (2 * (‖m 0‖ * ‖m 1‖)) := add_le_add hA hB
    _ = catA2 R * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 4 := by
        rw [catA2, ← hwLdef, hx4, hsdef]
        have hsne : (‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
        have hwLne : wL ≠ 0 := ne_of_gt hwLpos
        field_simp
        ring

end Vector

/-! ## Section 4. The literal minimal-catenoid `C2RegularGraphEndDatum` -/

/-- On the exterior `{R < ‖z‖}` the neck-cutoff catenoid's Cartesian regular-end residual (against
`a = 1`, `b = log 2`, no dipole) equals the scalar residual `resScalar (‖z‖²)`. -/
theorem cartesianRegularResidual_catenoidLiteralHeight_eq {R : ℝ} (hR : 1 < R) {z : CatenoidLiteralWitness.Base}
    (hz : R < ‖z‖) :
    cartesianRegularResidual (catenoidLiteralHeight R) 1 (Real.log 2) (0, 0) z =
      resScalar (‖z‖ ^ 2) := by
  have hz1 : 1 < ‖z‖ := lt_trans hR hz
  have hzpos : 0 < ‖z‖ := lt_trans one_pos hz1
  have hheq : catenoidLiteralHeight R z = Real.arcosh ‖z‖ := catenoidLiteralHeight_eq_of_lt hR hz
  have hres : cartesianRegularResidual (catenoidLiteralHeight R) 1 (Real.log 2) (0, 0) z =
      Real.arcosh ‖z‖ - Real.log (2 * ‖z‖) := by
    unfold cartesianRegularResidual
    rw [hheq, Real.log_mul (by norm_num) (ne_of_gt hzpos)]
    simp only [one_mul, zero_mul, add_zero, zero_div]
    ring
  rw [hres, resScalar, wFun, show (‖z‖ ^ 2)⁻¹ = ‖z‖⁻¹ ^ 2 from (inv_pow ‖z‖ 2).symm]
  exact arcosh_residual_eq hz1

/-- **The literal minimal-catenoid residual Hessian bound.**  On the exterior base `{R < ‖x‖}` the
neck-cutoff catenoid's regular-end residual has the honest catenoidal `O(‖x‖⁻⁴)` second-derivative
bound with the genuinely nonzero constant `A2 = catA2 R`. -/
theorem abs_iteratedFDeriv_two_catenoidLiteralResidual_le {R : ℝ} (hR : 1 < R)
    (x : exteriorBase R) (m : Fin 2 → CatenoidLiteralWitness.Base) :
    |iteratedFDeriv ℝ 2 (cartesianRegularResidual (catenoidLiteralHeight R) 1 (Real.log 2) (0, 0))
        x.1 m| ≤ catA2 R * ‖m 0‖ * ‖m 1‖ / ‖(x : CatenoidLiteralWitness.Base)‖ ^ 4 := by
  have hxR : R < ‖(x : CatenoidLiteralWitness.Base)‖ := x.2
  have hEq : cartesianRegularResidual (catenoidLiteralHeight R) 1 (Real.log 2) (0, 0) =ᶠ[nhds x.1]
      (fun z : CatenoidLiteralWitness.Base => resScalar (‖z‖ ^ 2)) := by
    have hset : {z : CatenoidLiteralWitness.Base | R < ‖z‖} ∈ nhds x.1 :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hxR
    filter_upwards [hset] with z hz
    exact cartesianRegularResidual_catenoidLiteralHeight_eq hR hz
  have hIt := (Filter.EventuallyEq.iteratedFDeriv ℝ hEq 2).eq_of_nhds
  rw [hIt]
  exact abs_iteratedFDeriv_two_resScalarNormSq_le hR hxR m

/-- **The slope bound of the literal minimal-catenoid graph height.**  At every exterior point
`R < ‖y‖` the Cartesian height gradient has operator norm `≤ (√(R²−1))⁻¹`, the honest catenoidal
`Cslope` constant (from `arcosh_deriv_le`). -/
theorem norm_fderiv_catenoidLiteralHeight_le {R : ℝ} (hR : 1 < R) {y : CatenoidLiteralWitness.Base} (hy : R < ‖y‖) :
    ‖fderiv ℝ (catenoidLiteralHeight R) y‖ ≤ (Real.sqrt (R ^ 2 - 1))⁻¹ := by
  have hR0 : (0 : ℝ) < R := lt_trans one_pos hR
  have hy1 : 1 < ‖y‖ := lt_trans hR hy
  have hypos : 0 < ‖y‖ := lt_trans one_pos hy1
  have hs0pos : (0 : ℝ) < ‖y‖ ^ 2 := by positivity
  have hsqrtsq : Real.sqrt (‖y‖ ^ 2) = ‖y‖ := Real.sqrt_sq hypos.le
  -- fderiv of the cutoff height equals that of `arccosh‖·‖` near `y`
  have hfeq : fderiv ℝ (catenoidLiteralHeight R) y = fderiv ℝ (fun z : CatenoidLiteralWitness.Base => Real.arcosh ‖z‖) y := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact catenoidLiteralHeight_eq_of_lt hR hz
  -- exact fderiv of `arccosh‖·‖` via the `ρ = arccosh ∘ √` composite
  have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖y‖ ^ 2))) (‖y‖ ^ 2) :=
    Real.hasDerivAt_sqrt (ne_of_gt hs0pos)
  have hsq1 : (1 : ℝ) < Real.sqrt (‖y‖ ^ 2) := by rw [hsqrtsq]; exact hy1
  have h1 : HasDerivAt Real.arcosh ((Real.sqrt ((Real.sqrt (‖y‖ ^ 2)) ^ 2 - 1))⁻¹)
      (Real.sqrt (‖y‖ ^ 2)) := Real.hasDerivAt_arcosh (Set.mem_Ioi.mpr hsq1)
  have hcomp : HasDerivAt (fun s => Real.arcosh (Real.sqrt s))
      ((Real.sqrt (‖y‖ ^ 2 - 1))⁻¹ / (2 * ‖y‖)) (‖y‖ ^ 2) := by
    have hc := h1.comp (‖y‖ ^ 2) h2
    have hval : (Real.sqrt ((Real.sqrt (‖y‖ ^ 2)) ^ 2 - 1))⁻¹ * (1 / (2 * Real.sqrt (‖y‖ ^ 2)))
        = (Real.sqrt (‖y‖ ^ 2 - 1))⁻¹ / (2 * ‖y‖) := by
      rw [Real.sq_sqrt hs0pos.le, hsqrtsq]; ring
    rw [hval] at hc
    exact hc
  have hHF : HasFDerivAt (fun z : CatenoidLiteralWitness.Base => Real.arcosh ‖z‖)
      (((Real.sqrt (‖y‖ ^ 2 - 1))⁻¹ / (2 * ‖y‖)) • (2 • innerSL ℝ y)) y := by
    have hfun : (fun z : CatenoidLiteralWitness.Base => Real.arcosh (Real.sqrt (‖z‖ ^ 2))) =
        (fun z : CatenoidLiteralWitness.Base => Real.arcosh ‖z‖) := by
      funext z; rw [Real.sqrt_sq (norm_nonneg z)]
    rw [← hfun]
    exact hasFDerivAt_comp_normSq hcomp
  rw [hfeq, hHF.fderiv]
  -- bound the operator norm
  have hsqy : 0 < Real.sqrt (‖y‖ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith [hy1, hypos])
  have hderivle : (Real.sqrt (‖y‖ ^ 2 - 1))⁻¹ ≤ (Real.sqrt (R ^ 2 - 1))⁻¹ :=
    arcosh_deriv_le hR (le_of_lt hy)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have happ : (((Real.sqrt (‖y‖ ^ 2 - 1))⁻¹ / (2 * ‖y‖)) • (2 • innerSL ℝ y)) v =
      (Real.sqrt (‖y‖ ^ 2 - 1))⁻¹ * (⟪y, v⟫_ℝ / ‖y‖) := by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  rw [happ, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt (‖y‖ ^ 2 - 1))⁻¹)]
  have hyv : |⟪y, v⟫_ℝ / ‖y‖| ≤ ‖v‖ := by
    rw [abs_div, abs_of_nonneg hypos.le, div_le_iff₀ hypos]
    calc |⟪y, v⟫_ℝ| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm y v
      _ = ‖v‖ * ‖y‖ := by ring
  calc (Real.sqrt (‖y‖ ^ 2 - 1))⁻¹ * |⟪y, v⟫_ℝ / ‖y‖|
      ≤ (Real.sqrt (‖y‖ ^ 2 - 1))⁻¹ * ‖v‖ :=
        mul_le_mul_of_nonneg_left hyv (by positivity)
    _ ≤ (Real.sqrt (R ^ 2 - 1))⁻¹ * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right hderivle (norm_nonneg v)

/-- **The concrete literal minimal-catenoid `C2RegularGraphEndDatum`** with the honest, genuinely
nonzero catenoidal constants `A0 = 1`, `A2 = catA2 R = 5/w_R + 3/w_R³`, `Cslope = (√(R²−1))⁻¹`.
Unlike `CatenoidEndWitness.catenoidC2RegularGraphEndDatum` (the smooth model `(1/2)log(1+‖x‖²)`),
the immersion here is the **literal** minimal catenoid `x ↦ (x, arccosh‖x‖)`. -/
def catenoidLiteralC2RegularGraphEndDatum {R : ℝ} (hR : 1 < R) :
    letI : ChartedSpace CatenoidLiteralWitness.Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    C2RegularGraphEndDatum positiveExteriorGraphModel (catenoidLiteralImmersion hR) := by
  letI : ChartedSpace CatenoidLiteralWitness.Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  have hR0 : (0 : ℝ) < R := lt_trans one_pos hR
  exact
    { R := R
      hR := hR0
      f := catenoidLiteralHeight R
      hf := contDiff_catenoidLiteralHeight hR
      identification := exteriorGraphC2SmoothEnd hR0 (contDiff_catenoidLiteralHeight hR)
      a := 1
      b0 := Real.log 2
      C := (0, 0)
      A0 := 1
      A2 := catA2 R
      Cslope := (Real.sqrt (R ^ 2 - 1))⁻¹
      hA0 := by norm_num
      hA2 := (catA2_pos hR).le
      hCslope := by positivity
      residual_value := fun x => abs_cartesianRegularResidual_catenoidLiteralHeight_le hR x
      residual_hessian := fun x m => abs_iteratedFDeriv_two_catenoidLiteralResidual_le hR x m
      slope := fun p => by
        have hnorm : ‖(exteriorBaseCylinderMap hR0 p : CatenoidLiteralWitness.Base)‖ = Real.exp (p.1 : ℝ) :=
          norm_exteriorBaseCylinderMap hR0 p
        have hgt : R < Real.exp (p.1 : ℝ) := by
          calc R = Real.exp (Real.log R) := (Real.exp_log hR0).symm
            _ < Real.exp (p.1 : ℝ) := Real.exp_lt_exp.mpr p.1.2
        have hy : R < ‖(exteriorBaseCylinderMap hR0 p : CatenoidLiteralWitness.Base)‖ := by rw [hnorm]; exact hgt
        exact norm_fderiv_catenoidLiteralHeight_le hR hy }

/-- **The concrete literal minimal-catenoid `LiteralRegularGraphEndDatum`**, from the automatic
assembly.  Its transport (area-measure / Hessian-norm) fields are discharged by
`toLiteralRegularGraphEndDatum`; its analytic fields are the honest nonzero catenoidal estimates. -/
def catenoidLiteralLiteralRegularGraphEndDatum {R : ℝ} (hR : 1 < R) :
    letI : ChartedSpace CatenoidLiteralWitness.Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    let F := catenoidLiteralImmersion hR
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle CatenoidLiteralWitness.Base
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    LiteralRegularGraphEndDatum positiveExteriorGraphModel (volume : Measure CatenoidLiteralWitness.Base)
      polarCoordinateOrthonormalBasis.toBasis (immersionPlanarRadius F)
      (inducedLeviConnection F) finrank_graphBase F := by
  letI : ChartedSpace CatenoidLiteralWitness.Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  exact (catenoidLiteralC2RegularGraphEndDatum hR).toLiteralRegularGraphEndDatum
    positiveExteriorGraphModel finrank_graphBase

/-- **Non-vacuity.**  For every `R > 1` the concrete literal minimal-catenoid regular graph-end
datum is inhabited. -/
theorem nonempty_catenoidLiteralC2RegularGraphEndDatum {R : ℝ} (hR : 1 < R) :
    letI : ChartedSpace CatenoidLiteralWitness.Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    Nonempty (C2RegularGraphEndDatum positiveExteriorGraphModel (catenoidLiteralImmersion hR)) :=
  ⟨catenoidLiteralC2RegularGraphEndDatum hR⟩

end SteklovLean.CatenoidLiteralRegularEndDatum

section AxiomCheck

open SteklovLean.CatenoidLiteralRegularEndDatum

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.hasFDerivAt_comp_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.hasFDerivAt_comp_normSq

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.fderiv_comp_normSq_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.fderiv_comp_normSq_apply

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.fderiv_fderiv_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.fderiv_fderiv_flip

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.iteratedFDeriv_two_comp_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.iteratedFDeriv_two_comp_normSq

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.wFun_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.wFun_pos

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.wFun_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.wFun_sq

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.wFun_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.wFun_lt_one

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.hasDerivAt_wFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.hasDerivAt_wFun

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.hasDerivAt_resScalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.hasDerivAt_resScalar

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.hasDerivAt_resScalarD1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.hasDerivAt_resScalarD1

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.contDiffAt_resScalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.contDiffAt_resScalar

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.wFun_R2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.wFun_R2_le

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.abs_resScalarD1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.abs_resScalarD1_le

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.abs_resScalarD2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.abs_resScalarD2_le

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.catA2_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.catA2_pos

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.abs_iteratedFDeriv_two_resScalarNormSq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.abs_iteratedFDeriv_two_resScalarNormSq_le

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.cartesianRegularResidual_catenoidLiteralHeight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.cartesianRegularResidual_catenoidLiteralHeight_eq

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.abs_iteratedFDeriv_two_catenoidLiteralResidual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.abs_iteratedFDeriv_two_catenoidLiteralResidual_le

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.norm_fderiv_catenoidLiteralHeight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.norm_fderiv_catenoidLiteralHeight_le

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.catenoidLiteralC2RegularGraphEndDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.catenoidLiteralC2RegularGraphEndDatum

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.catenoidLiteralLiteralRegularGraphEndDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.catenoidLiteralLiteralRegularGraphEndDatum

/-- info: 'SteklovLean.CatenoidLiteralRegularEndDatum.nonempty_catenoidLiteralC2RegularGraphEndDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidLiteralRegularEndDatum.nonempty_catenoidLiteralC2RegularGraphEndDatum

end AxiomCheck
