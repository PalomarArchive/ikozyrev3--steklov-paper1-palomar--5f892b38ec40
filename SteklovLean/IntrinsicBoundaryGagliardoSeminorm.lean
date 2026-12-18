module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CircleFourierL2
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-!
# The intrinsic Gagliardo/Aronszajn fractional seminorm on the boundary circle

`IntrinsicBoundarySobolevHsFractional` identifies the fractional carrier norm with the **spectral**
`⟨n⟩^{2s}`-weighted Fourier energy of the actual real boundary field, but stops one step short of the
**intrinsic Gagliardo/Aronszajn double-integral `H^s` seminorm**, which prior reports flagged as
absent from Mathlib (`AddCircle` carries no `H^s` seminorm).  This module *builds that object* as a
genuine `MeasureTheory` double integral over the actual round boundary circle
`AddCircle (2π)` with its intrinsic geodesic metric (`AddCircle.NormedAddCommGroup`, so
`‖x - y‖ ≤ π` is the arc distance), and proves the **one-mode computation** that is the heart of the
spectral↔Gagliardo bridge.

## What this establishes

* `gagliardoSq s g` — the honest Gagliardo seminorm-square
  `∫∫_{S¹×S¹} ‖g x − g y‖² / ‖x − y‖^{1+2s} dx dy` of a function on the round circle, using the
  genuine arc distance and the normalized Haar (probability) measure.  This is the object Mathlib
  lacks; no Fourier model is assumed in its definition.

* `gagliardoKernel s n` — the one-mode integral
  `K_n := ∫_{S¹} ‖e^{inx} − 1‖² / ‖x‖^{1+2s} dx`, the value the `n`-th Fourier mode contributes.

* `gagliardoSq_fourier` — **the exact one-mode identity on the actual circle**:
  `[e^{inx}]²_{H^s} = K_n`.  Combined with `gagliardoSq_const_smul` this gives
  `gagliardoSq s (c·e^{inx}) = ‖c‖²·K_n` (`gagliardoSq_fourier_const_smul`): the Gagliardo energy of
  a single mode of amplitude `c` is exactly `‖c‖²` times the one-mode kernel.  This is the change of
  variables the paper's crux `∫ ‖e^{inx}−1‖²/‖x‖^{1+2s} = C_s·|n|^{2s}` rests on, realised on the
  compact circle with **no Fubini and no integrability hypothesis** — the translation invariance of
  Haar measure collapses the inner integral pointwise.

* `gagliardoKernel_zero`, `gagliardoKernel_neg`, `gagliardoSq_nonneg` — the seminorm is
  non-negative, the constant mode contributes nothing (`K_0 = 0`), and the kernel is even
  (`K_{−n} = K_n`), so it depends only on `|n|`.

## What this does NOT yet establish (the remaining residual for rows 24/25)

The full spectral↔Gagliardo identity for a *general* boundary field
`[g]²_{H^s} = ∑' n, K_n · ‖c_n‖²` still needs (a) the Parseval sum-over-modes reduction — swapping
`∑' n` with the outer `∫`, valid by `lintegral_tsum` on the nonneg integrand after the same
translation step, plus orthonormality of `{e^{inx}}`; and (b) the **two-sided kernel bound**
`c_s·|n|^{2s} ≤ K_n ≤ C_s·|n|^{2s}` (the genuine fractional-integral estimate, including finiteness
`K_n < ∞`, which for `0 < s < 1` follows from `‖e^{inx}−1‖ ≤ |n|·‖x‖` near `0` and boundedness away
from `0`).  For `s ≥ 1` (row 24, `s = 3/2`) the naive double integral **diverges** on non-constant
fields, and the correct `H^{3/2}` Gagliardo seminorm is the `H^{1/2}` seminorm of the intrinsic
angular derivative `csDeriv` — already isolated in `IntrinsicBoundarySobolevHsFractional`
(`carrier_norm_sq_eq_deriv`).  Because (a) and (b) are not discharged here, rows 24/25 remain
`reduction`; this module supplies the missing definition and the exact one-mode identity they
reduce to.
-/

open MeasureTheory Complex
open scoped ComplexConjugate ENNReal Real

noncomputable section

namespace SteklovLean.BoundaryCircle.Gagliardo

/-- The intrinsic round-circle period `2π` of the geometric boundary component. -/
abbrev boundaryPeriod : ℝ := 2 * Real.pi

/-- The **Gagliardo/Aronszajn `H^s` seminorm-square** of a function on the round boundary circle:
`∫∫_{S¹×S¹} ‖g x − g y‖² / ‖x − y‖^{1+2s} dx dy`, using the intrinsic geodesic distance
`‖x − y‖` of `AddCircle (2π)` and the normalized Haar (probability) measure.  This is the genuine
double-integral fractional seminorm that Mathlib does not provide on `AddCircle`. -/
def gagliardoSq (s : ℝ) (g : AddCircle boundaryPeriod → ℂ) : ℝ :=
  ∫ x, ∫ y, ‖g x - g y‖ ^ 2 / ‖x - y‖ ^ (1 + 2 * s) ∂AddCircle.haarAddCircle
    ∂AddCircle.haarAddCircle

/-- The **one-mode Gagliardo kernel** `K_n := ∫_{S¹} ‖e^{inx} − 1‖² / ‖x‖^{1+2s} dx`, the energy
the `n`-th Fourier mode contributes to the Gagliardo seminorm. -/
def gagliardoKernel (s : ℝ) (n : ℤ) : ℝ :=
  ∫ z : AddCircle boundaryPeriod, ‖(fourier n z : ℂ) - 1‖ ^ 2 / ‖z‖ ^ (1 + 2 * s)
    ∂AddCircle.haarAddCircle

/-- The Gagliardo seminorm-square is non-negative. -/
theorem gagliardoSq_nonneg (s : ℝ) (g : AddCircle boundaryPeriod → ℂ) :
    0 ≤ gagliardoSq s g := by
  refine integral_nonneg (fun x => ?_)
  exact integral_nonneg (fun y => by positivity)

/-- Argument additivity of the Fourier character: `e^{in(x+z)} = e^{inx}·e^{inz}`. -/
theorem fourier_add_arg (n : ℤ) (x z : AddCircle boundaryPeriod) :
    (fourier n (x + z) : ℂ) = fourier n x * fourier n z := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- The genuine per-point unit modulus of the Fourier character. -/
theorem norm_fourier_apply (n : ℤ) (x : AddCircle boundaryPeriod) :
    ‖(fourier n x : ℂ)‖ = 1 := Circle.norm_coe _

/-- **The exact one-mode identity on the actual circle:** the Gagliardo seminorm of a single Fourier
mode `e^{inx}` equals the one-mode kernel `K_n`.  Proved by translation invariance of Haar measure
(`integral_add_left_eq_self`), which collapses the inner integral to `K_n` for *every* fixed `x`;
integrating the constant over the probability space returns `K_n`.  No Fubini, no integrability. -/
theorem gagliardoSq_fourier (s : ℝ) (n : ℤ) :
    gagliardoSq s (fun x => (fourier n x : ℂ)) = gagliardoKernel s n := by
  have key : ∀ x : AddCircle boundaryPeriod,
      (∫ y, ‖(fourier n x : ℂ) - fourier n y‖ ^ 2 / ‖x - y‖ ^ (1 + 2 * s)
          ∂AddCircle.haarAddCircle) = gagliardoKernel s n := by
    intro x
    rw [(integral_add_left_eq_self
        (fun y => ‖(fourier n x : ℂ) - fourier n y‖ ^ 2 / ‖x - y‖ ^ (1 + 2 * s)) x).symm]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    dsimp only
    have hnum : ‖(fourier n x : ℂ) - fourier n (x + z)‖ = ‖(fourier n z : ℂ) - 1‖ := by
      rw [fourier_add_arg,
        show (fourier n x : ℂ) - fourier n x * fourier n z
            = fourier n x * (1 - fourier n z) by ring,
        norm_mul, norm_fourier_apply, one_mul, norm_sub_rev]
    have hden : ‖x - (x + z)‖ = ‖z‖ := by
      rw [show x - (x + z) = -z by abel, norm_neg]
    rw [hnum, hden]
  simp only [gagliardoSq]
  rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_const]
  simp

/-- Pulling a scalar amplitude out of the Gagliardo seminorm:
`[c·g]²_{H^s} = ‖c‖²·[g]²_{H^s}`. -/
theorem gagliardoSq_const_smul (s : ℝ) (c : ℂ) (g : AddCircle boundaryPeriod → ℂ) :
    gagliardoSq s (fun x => c * g x) = ‖c‖ ^ 2 * gagliardoSq s g := by
  have hpt : ∀ x y : AddCircle boundaryPeriod,
      ‖c * g x - c * g y‖ ^ 2 / ‖x - y‖ ^ (1 + 2 * s)
        = ‖c‖ ^ 2 * (‖g x - g y‖ ^ 2 / ‖x - y‖ ^ (1 + 2 * s)) := by
    intro x y
    rw [show c * g x - c * g y = c * (g x - g y) by ring, norm_mul, mul_pow]; ring
  simp only [gagliardoSq]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun y => hpt x y))

/-- **The one-mode Gagliardo energy of amplitude `c`:** `[c·e^{inx}]²_{H^s} = ‖c‖²·K_n`.  This is the
paper's one-mode change-of-variables crux realised on the actual round circle. -/
theorem gagliardoSq_fourier_const_smul (s : ℝ) (c : ℂ) (n : ℤ) :
    gagliardoSq s (fun x => c * fourier n x) = ‖c‖ ^ 2 * gagliardoKernel s n := by
  rw [gagliardoSq_const_smul, gagliardoSq_fourier]

/-- The constant mode contributes no Gagliardo energy: `K_0 = 0`. -/
theorem gagliardoKernel_zero (s : ℝ) : gagliardoKernel s 0 = 0 := by
  simp [gagliardoKernel]

/-- The one-mode kernel is even: `K_{−n} = K_n`, so it depends only on `|n|`.  Uses
`e^{-inx} = conj e^{inx}` and `‖conj w − 1‖ = ‖w − 1‖`. -/
theorem gagliardoKernel_neg (s : ℝ) (n : ℤ) :
    gagliardoKernel s (-n) = gagliardoKernel s n := by
  refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
  dsimp only
  have hn : ‖(fourier (-n) z : ℂ) - 1‖ = ‖(fourier n z : ℂ) - 1‖ := by
    rw [fourier_neg,
      show (conj (fourier n z : ℂ)) - 1 = conj ((fourier n z : ℂ) - 1) by
        rw [map_sub, map_one],
      norm_conj]
  rw [hn]

end SteklovLean.BoundaryCircle.Gagliardo

section AxiomCheck

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoSq_fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.Gagliardo.gagliardoSq_fourier

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoSq_fourier_const_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.Gagliardo.gagliardoSq_fourier_const_smul

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoSq_const_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.Gagliardo.gagliardoSq_const_smul

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.Gagliardo.gagliardoSq_nonneg

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoKernel_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.Gagliardo.gagliardoKernel_zero

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoKernel_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.Gagliardo.gagliardoKernel_neg

end AxiomCheck
