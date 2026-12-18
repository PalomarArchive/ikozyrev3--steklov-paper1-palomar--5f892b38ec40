module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.IntrinsicBoundaryGagliardoSeminorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

/-!
# One-mode Gagliardo kernel: reduction to a 1-D interval integral, finiteness, and domination

`IntrinsicBoundaryGagliardoSeminorm` built the genuine double-integral Gagliardo/Aronszajn `H^s`
seminorm `gagliardoSq` on the round boundary circle `AddCircle (2π)` and its one-mode kernel
`gagliardoKernel s n = ∫_{S¹} ‖e^{inz} − 1‖² / ‖z‖^{1+2s} dz`, but left the analytic control of the
kernel open.  This module discharges the analytic bridge from the abstract circle integral to honest
1-D real analysis.

## What this establishes

* `gagliardoKernel_eq_intervalIntegral` — **the reduction to a 1-D interval integral.**  The kernel
  equals `(2π)⁻¹ · ∫_{-π}^{π} kernelIntegrand s n a`, where `kernelIntegrand s n a =
  ‖e^{ina} − 1‖² / |a|^{1+2s}` uses the intrinsic arc distance realized as the honest absolute value
  `|a|` on the fundamental domain `(-π, π]`.  Unconditional: pure change of variables (translation of
  Haar to `(-π, π]` via `AddCircle.integral_haarAddCircle`/`intervalIntegral_preimage`, plus
  `AddCircle.norm_coe_eq_abs_iff`).  No integrability hypothesis.

* `norm_exp_I_sub_one_le` — the sharp near-diagonal Lipschitz bound `‖e^{iθ} − 1‖ ≤ |θ|`
  (`= 2|sin(θ/2)| ≤ |θ|`), and `kernelIntegrand_le` — the resulting pointwise domination
  `kernelIntegrand s n a ≤ n²·|a|^{1−2s}` of the 1-D integrand.

* `kernelIntegrand_intervalIntegrable` — **finiteness `K_n < ∞` for `0 < s < 1`.**  The 1-D integrand
  is interval integrable on `(-π, π)`, dominated near the diagonal by the integrable `n²·|a|^{1−2s}`
  (integrable exactly because `1 − 2s > −1`, i.e. `s < 1`).  Together with the reduction this
  exhibits `K_n` as the genuine value of a convergent integral.

* `gagliardoKernel_nonneg`, `gagliardoKernel_le_dominating` — the kernel is nonnegative and bounded by
  `(2π)⁻¹·n²·∫_{-π}^{π}|a|^{1−2s}`, a finite controlled quantity.

## What this does NOT yet establish (the residual for rows 24/25)

* **(b, sharp)** the *two-sided* estimate `c_s·|n|^{2s} ≤ K_n ≤ C_s·|n|^{2s}`.  The finiteness and the
  `n²`-controlled bound above are proved; the sharp `|n|^{2s}` scaling additionally needs the
  fractional-integral computation splitting `∫_0^π` at `a₀ = 2/|n|` (numerator `≤ (na)²` on
  `[0, a₀]`, `≤ 4` on `[a₀, π]`), evaluating the two `rpow` pieces via `integral_rpow`, and the
  `rpow` arithmetic assembling `|n|^{2s}`; the lower bound needs `sin(na/2) ≥ √2/2` on
  `[π/(2|n|), 3π/(2|n|)]`.  Not done here.

* **(a)** the general-field Parseval sum-over-modes reduction
  `[g]²_{H^s} = ∑' n, gagliardoKernel s n · ‖c_n‖²`: after the translation step
  `[g]²_{H^s} = ∫_z (∫_x ‖g x − g(x+z)‖² dx) / ‖z‖^{1+2s}` the inner `L²`-difference energy is
  `∑' n, ‖c_n‖²·‖e^{inz} − 1‖²` by `{e^{inx}}` orthonormality, and the `∑'`/`∫` swap is
  `lintegral_tsum` on the nonneg integrand.  This needs the Fourier expansion of a general `L²`
  field and the tsum/integral swap; not done here.

Because (a) and the sharp half of (b) are open, rows 24/25 stay `reduction`; this module supplies the
1-D bridge, finiteness, and the domination they reduce to.
-/

open MeasureTheory Complex intervalIntegral
open scoped ComplexConjugate ENNReal Real

noncomputable section

namespace SteklovLean.BoundaryCircle.Gagliardo

/-- The 1-D real integrand that the one-mode Gagliardo kernel reduces to on the interval
`(-π, π]`, where the intrinsic circle distance `‖z‖` is the honest absolute value `|a|` and the
Fourier character is `e^{i n a}`. -/
def kernelIntegrand (s : ℝ) (n : ℤ) (a : ℝ) : ℝ :=
  ‖Complex.exp (Complex.I * (((n : ℝ) * a : ℝ) : ℂ)) - 1‖ ^ 2 / |a| ^ (1 + 2 * s)

/-- The Fourier character on the round circle, evaluated at a real representative `a`, is the
honest exponential `e^{i n a}`. -/
theorem fourier_coe_boundaryPeriod (n : ℤ) (a : ℝ) :
    (fourier n (a : AddCircle boundaryPeriod) : ℂ)
      = Complex.exp (Complex.I * (((n : ℝ) * a : ℝ) : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  simp only [boundaryPeriod]
  push_cast
  field_simp

/-- The intrinsic circle distance of a real representative in `(-π, π]` is the absolute value. -/
theorem norm_coe_boundaryPeriod {a : ℝ} (ha : |a| ≤ Real.pi) :
    ‖(a : AddCircle boundaryPeriod)‖ = |a| := by
  have hp : boundaryPeriod ≠ 0 := (by positivity : (0:ℝ) < boundaryPeriod).ne'
  have hhalf : |boundaryPeriod| / 2 = Real.pi := by
    simp only [boundaryPeriod, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]; ring
  rw [AddCircle.norm_coe_eq_abs_iff boundaryPeriod hp, hhalf]
  exact ha

/-- **Reduction of the one-mode Gagliardo kernel to a 1-D interval integral.**  The kernel
`K_n = ∫_{S¹} ‖e^{inz} − 1‖² / ‖z‖^{1+2s}` over the round circle with normalized Haar measure equals
`(2π)⁻¹` times the honest real interval integral over `(-π, π]` of `kernelIntegrand`, with the
genuine circle distance realized as `|a|`.  This is an unconditional change of variables (no
integrability hypothesis): translation of Haar to the fundamental interval and the arc-distance
identification on `(-π, π]`. -/
theorem gagliardoKernel_eq_intervalIntegral (s : ℝ) (n : ℤ) :
    gagliardoKernel s n
      = (2 * Real.pi)⁻¹ * ∫ a in (-Real.pi)..Real.pi, kernelIntegrand s n a := by
  have hpre : (∫ z : AddCircle boundaryPeriod,
        ‖(fourier n z : ℂ) - 1‖ ^ 2 / ‖z‖ ^ (1 + 2 * s))
      = ∫ a in (-Real.pi)..Real.pi, kernelIntegrand s n a := by
    have hb : -Real.pi + boundaryPeriod = Real.pi := by
      simp only [boundaryPeriod]; ring
    rw [← AddCircle.intervalIntegral_preimage boundaryPeriod (-Real.pi)
        (fun z => ‖(fourier n z : ℂ) - 1‖ ^ 2 / ‖z‖ ^ (1 + 2 * s)), hb]
    refine intervalIntegral.integral_congr (fun a ha => ?_)
    have hle : |a| ≤ Real.pi := by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ha
      rw [abs_le]; exact ⟨ha.1, ha.2⟩
    simp only [kernelIntegrand]
    rw [fourier_coe_boundaryPeriod, norm_coe_boundaryPeriod hle]
  rw [gagliardoKernel, AddCircle.integral_haarAddCircle, smul_eq_mul, hpre]

/-! ## Pointwise structure and bounds of the real integrand -/

/-- The genuine one-Lipschitz bound on the unit character: `‖e^{iθ} − 1‖ ≤ |θ|`, from
`‖e^{iθ} − 1‖ = 2|sin(θ/2)|` and `|sin| ≤ |·|`. -/
theorem norm_exp_I_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  calc 2 * |Real.sin (x / 2)| ≤ 2 * |x / 2| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := x / 2)) (by norm_num)
    _ = |x| := by rw [abs_div, abs_two]; ring

/-- The 1-D integrand is nonnegative. -/
theorem kernelIntegrand_nonneg (s : ℝ) (n : ℤ) (a : ℝ) : 0 ≤ kernelIntegrand s n a := by
  unfold kernelIntegrand; positivity

/-- **Pointwise domination of the 1-D integrand.**  `kernelIntegrand s n a ≤ n²·|a|^{1−2s}`, the
near-diagonal estimate `‖e^{ina} − 1‖ ≤ |n|·|a|` divided by `|a|^{1+2s}`. -/
theorem kernelIntegrand_le (n : ℤ) (a : ℝ) :
    kernelIntegrand s n a ≤ (n : ℝ) ^ 2 * |a| ^ (1 - 2 * s) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : kernelIntegrand s n 0 = 0 := by simp [kernelIntegrand]
    rw [h0]; positivity
  · have habs : (0 : ℝ) < |a| := abs_pos.mpr ha
    have hnum : ‖Complex.exp (Complex.I * (((n : ℝ) * a : ℝ) : ℂ)) - 1‖ ^ 2
        ≤ ((n : ℝ) * a) ^ 2 := by
      calc ‖Complex.exp (Complex.I * (((n : ℝ) * a : ℝ) : ℂ)) - 1‖ ^ 2
          ≤ |(n : ℝ) * a| ^ 2 := by
            apply pow_le_pow_left₀ (norm_nonneg _)
            exact norm_exp_I_sub_one_le ((n : ℝ) * a)
        _ = ((n : ℝ) * a) ^ 2 := sq_abs _
    rw [kernelIntegrand, div_le_iff₀ (by positivity : (0 : ℝ) < |a| ^ (1 + 2 * s))]
    calc ‖Complex.exp (Complex.I * (((n : ℝ) * a : ℝ) : ℂ)) - 1‖ ^ 2
        ≤ ((n : ℝ) * a) ^ 2 := hnum
      _ = (n : ℝ) ^ 2 * |a| ^ (1 - 2 * s) * |a| ^ (1 + 2 * s) := by
          rw [mul_assoc, ← Real.rpow_add habs]
          rw [show (1 - 2 * s) + (1 + 2 * s) = 2 by ring]
          rw [show ((n : ℝ) * a) ^ 2 = (n : ℝ) ^ 2 * a ^ 2 by ring, ← sq_abs a,
            show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-! ## Finiteness of the kernel: interval integrability of the 1-D integrand -/

theorem kernelIntegrand_measurable (s : ℝ) (n : ℤ) : Measurable (kernelIntegrand s n) := by
  unfold kernelIntegrand
  fun_prop

/-- The near-diagonal dominating function `n²·|a|^{1−2s}` is interval integrable on `(-π, π)` for
`s < 1` (i.e. `1 − 2s > −1`). -/
theorem dom_intervalIntegrable {s : ℝ} (hs1 : s < 1) (n : ℤ) :
    IntervalIntegrable (fun a => (n : ℝ) ^ 2 * |a| ^ (1 - 2 * s)) volume (-Real.pi) Real.pi := by
  have hr : (-1 : ℝ) < 1 - 2 * s := by linarith
  have hbase : IntervalIntegrable (fun a => |a| ^ (1 - 2 * s)) volume (-Real.pi) Real.pi := by
    refine intervalIntegrable_of_even (fun x => by rw [abs_neg]) (fun x hx => ?_)
    refine (intervalIntegrable_rpow' hr).congr ?_
    rw [Set.uIoc_of_le hx.le]
    intro a ha
    dsimp only
    rw [abs_of_pos ha.1]
  exact hbase.const_mul _

/-- **Finiteness of the one-mode Gagliardo kernel `K_n < ∞` for `0 < s < 1`.**  The 1-D integrand
that `K_n` reduces to (`gagliardoKernel_eq_intervalIntegral`) is interval integrable on `(-π, π)`,
dominated near the diagonal by the integrable `n²·|a|^{1−2s}`.  So the kernel is the genuine value of
a convergent integral, not a junk value of a divergent one. -/
theorem kernelIntegrand_intervalIntegrable {s : ℝ} (hs1 : s < 1) (n : ℤ) :
    IntervalIntegrable (kernelIntegrand s n) volume (-Real.pi) Real.pi := by
  refine (dom_intervalIntegrable hs1 n).mono_fun'
    (kernelIntegrand_measurable s n).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun a => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (kernelIntegrand_nonneg s n a)]
  exact kernelIntegrand_le n a

/-! ## Kernel nonnegativity and a controlled upper bound -/

/-- The one-mode Gagliardo kernel is nonnegative. -/
theorem gagliardoKernel_nonneg (s : ℝ) (n : ℤ) : 0 ≤ gagliardoKernel s n := by
  rw [gagliardoKernel]
  exact integral_nonneg (fun z => by positivity)

/-- **A controlled (finite) upper bound on the one-mode kernel** for `0 < s < 1`: `K_n` is bounded
by `(2π)⁻¹·n²` times the convergent integral `∫_{-π}^{π} |a|^{1−2s}`.  This exhibits `K_n` as
genuinely finite and controlled by the field data.  (The *sharp* two-sided estimate
`c_s·|n|^{2s} ≤ K_n ≤ C_s·|n|^{2s}` needs the split-at-`2/|n|` fractional-integral computation and is
not proved here — see the module's closing note.) -/
theorem gagliardoKernel_le_dominating {s : ℝ} (hs1 : s < 1) (n : ℤ) :
    gagliardoKernel s n
      ≤ (2 * Real.pi)⁻¹ * ∫ a in (-Real.pi)..Real.pi, (n : ℝ) ^ 2 * |a| ^ (1 - 2 * s) := by
  rw [gagliardoKernel_eq_intervalIntegral]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (kernelIntegrand_intervalIntegrable hs1 n) (dom_intervalIntegrable hs1 n)
    (fun x _ => kernelIntegrand_le n x)

end SteklovLean.BoundaryCircle.Gagliardo

section AxiomCheck

open SteklovLean.BoundaryCircle.Gagliardo

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.fourier_coe_boundaryPeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourier_coe_boundaryPeriod

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.norm_coe_boundaryPeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_coe_boundaryPeriod

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoKernel_eq_intervalIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardoKernel_eq_intervalIntegral

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.norm_exp_I_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_exp_I_sub_one_le

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.kernelIntegrand_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelIntegrand_nonneg

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.kernelIntegrand_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelIntegrand_le

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.kernelIntegrand_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelIntegrand_measurable

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.dom_intervalIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dom_intervalIntegrable

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.kernelIntegrand_intervalIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelIntegrand_intervalIntegrable

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoKernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardoKernel_nonneg

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoKernel_le_dominating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardoKernel_le_dominating

end AxiomCheck
