module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.IntrinsicBoundaryGagliardoSpectral
public import SteklovLean.CircleFourierL2

@[expose] public section

/-!
# The general-field Parseval sum-over-modes reduction of the intrinsic Gagliardo seminorm

`IntrinsicBoundaryGagliardoSeminorm` built the genuine double-integral Gagliardo/Aronszajn `H^s`
seminorm `gagliardoSq` on the round boundary circle and its one-mode kernel `gagliardoKernel`, and
proved the exact one-mode identity `gagliardoSq s (c·eⁿ) = ‖c‖²·K_n`.
`IntrinsicBoundaryGagliardoSpectral` supplied the 1-D reduction, finiteness `K_n < ∞`, and the
domination of the kernel.  This module discharges the remaining **general-field** step: the Parseval
`∑'`/`∫` swap turning the intrinsic seminorm into the sum over Fourier modes.

## What this establishes (namespace `SteklovLean.BoundaryCircle.Gagliardo`)

The two analytic interchanges, each carrying its side conditions explicitly and proving (not
assuming) the nonnegativity/measurability facts, following the collar Tonelli pattern
(`ProductCollarFullH2Parseval.integral_tsum_modeDensity`):

* `l2diff_parseval` — the **orthonormality heart**: for an actual `L²` boundary field `g`, the
  translated `L²`-difference energy is the weighted Fourier sum
  `∫_x ‖g x − g(x+z)‖² = ∑' n, ‖eⁿ(z) − 1‖²·‖c_n‖²`.  Proved by Parseval
  (`tsum_sq_circle_fourierCoeff`) applied to the honest `Lp` translate difference `g − τ_z g`
  (`Lp.compMeasurePreserving` by the measure-preserving rotation `x ↦ x + z`), whose `n`-th Fourier
  coefficient is `c_n·(1 − eⁿ(z))` via the translation formula `fourierCoeff (g(·+z)) = eⁿ(z)·c_n`.

* `integral_tsum_circleKernel` — the **`∑'`/`∫` swap** for the nonnegative mode densities
  `D_n(z) = ‖c_n‖²·‖eⁿ(z) − 1‖²/‖z‖^{1+2s}`: `∫_z ∑' n, D_n = ∑' n, ‖c_n‖²·K_n`.  The two carried
  hypotheses are exactly the finiteness facts an unsummable `∑'` would silently drop: square
  summability of the coefficients (so the pointwise mode sum converges) and summability of
  `n ↦ ‖c_n‖²·K_n` (so the outer `∑'` is honest, not a collapsed `0`).

* `gagliardoSq_eq_tsum_fourier` — the **general-field Parseval reduction**:
  `gagliardoSq s g = ∑' n, K_n·‖c_n‖²`.  Assembled from the two interchanges above plus the 2-D
  Fubini reduction `gagliardoSq s g = ∫_z (∫_x ‖g x − g(x+z)‖²)/‖z‖^{1+2s}` (a Tonelli swap on
  `haar × haar`).  Two hypotheses are carried explicitly and are genuinely satisfiable (e.g. for any
  single Fourier mode): integrability of the singular 2-D Gagliardo integrand (finiteness of the
  total seminorm, licensing the Tonelli swap) and summability of `n ↦ ‖c_n‖²·K_n` (so the outer
  `∑'` is honest).  Requires `s < 1` for the one-mode kernel finiteness.

## What this does NOT establish

The comparison to `|n|^{2s}` (the *two-sided* estimate `c_s·|n|^{2s} ≤ K_n ≤ C_s·|n|^{2s}`) is a
separate fractional-integral computation carried in `IntrinsicBoundaryGagliardoSpectral` (finiteness
and the `n²`-controlled bound are proved there; the sharp scaling is not).  Combining
`gagliardoSq_eq_tsum_fourier` with that sharp scaling would give the two-sided Gagliardo↔weighted
Fourier energy comparison.
-/

open MeasureTheory Complex
open scoped ComplexConjugate ENNReal Real

noncomputable section

namespace SteklovLean.BoundaryCircle.Gagliardo

open SteklovLean.CircleFourierL2

/-- The period-`2π` boundary circle `L²` space, matching the measure of `gagliardoSq`. -/
abbrev BoundaryLp := Lp ℂ 2 (@AddCircle.haarAddCircle boundaryPeriod circleFact)

/-- The measure-preserving rotation `x ↦ x + z` of the boundary circle. -/
theorem measurePreserving_add_boundary (z : AddCircle boundaryPeriod) :
    MeasurePreserving (fun x : AddCircle boundaryPeriod => x + z)
      (@AddCircle.haarAddCircle boundaryPeriod circleFact)
      (@AddCircle.haarAddCircle boundaryPeriod circleFact) :=
  measurePreserving_add_right _ z

/-- The `Lp` translate of a boundary field by a rotation `z`: an honest `L²` element whose values
are `g(·+z)` almost everywhere. -/
def lpTranslate (z : AddCircle boundaryPeriod) (g : BoundaryLp) : BoundaryLp :=
  Lp.compMeasurePreserving (fun x => x + z) (measurePreserving_add_boundary z) g

theorem coeFn_lpTranslate (z : AddCircle boundaryPeriod) (g : BoundaryLp) :
    lpTranslate z g =ᵐ[@AddCircle.haarAddCircle boundaryPeriod circleFact]
      fun x => (g : AddCircle boundaryPeriod → ℂ) (x + z) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_add_boundary z)

/-! ## The Fourier translation formula and the `L²`-difference Parseval identity -/

/-- The character product `eⁿ(z)·e^{−n}(z) = 1`: a Fourier character has unit modulus. -/
theorem fourier_mul_fourier_neg (n : ℤ) (z : AddCircle boundaryPeriod) :
    (fourier n z : ℂ) * (fourier (-n) z : ℂ) = 1 := by
  rw [fourier_neg, Complex.mul_conj]
  norm_cast
  rw [Complex.normSq_eq_norm_sq, norm_fourier_apply]
  norm_num

/-- **The Fourier translation formula.**  The `n`-th Fourier coefficient of the rotated field
`x ↦ g(x + z)` is `eⁿ(z)` times the `n`-th coefficient of `g`.  Pure change of variables
(translation invariance of Haar); no integrability hypothesis. -/
theorem fourierCoeff_comp_add_right (g : AddCircle boundaryPeriod → ℂ)
    (z : AddCircle boundaryPeriod) (n : ℤ) :
    fourierCoeff (fun x => g (x + z)) n = (fourier n z : ℂ) * fourierCoeff g n := by
  calc fourierCoeff (fun x => g (x + z)) n
      = ∫ t, (fourier (-n) t : ℂ) • g (t + z) ∂AddCircle.haarAddCircle := rfl
    _ = ∫ t, (fun u => (fourier n z : ℂ) * ((fourier (-n) u : ℂ) * g u)) (t + z)
          ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
        dsimp only
        rw [smul_eq_mul, fourier_add_arg (-n) t z]
        rw [show (fourier n z : ℂ) * (((fourier (-n) t : ℂ) * (fourier (-n) z : ℂ)) * g (t + z))
              = ((fourier n z : ℂ) * (fourier (-n) z : ℂ))
                  * ((fourier (-n) t : ℂ) * g (t + z)) by ring,
          fourier_mul_fourier_neg, one_mul]
    _ = ∫ u, (fourier n z : ℂ) * ((fourier (-n) u : ℂ) * g u) ∂AddCircle.haarAddCircle :=
        integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
          (fun u => (fourier n z : ℂ) * ((fourier (-n) u : ℂ) * g u)) z
    _ = (fourier n z : ℂ) * ∫ u, (fourier (-n) u : ℂ) * g u ∂AddCircle.haarAddCircle :=
        integral_const_mul _ _
    _ = (fourier n z : ℂ) * fourierCoeff g n := by
        congr 1

/-- Additivity of `fourierCoeff` on a difference of integrable circle fields. -/
theorem fourierCoeff_sub {f h : AddCircle boundaryPeriod → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) (hh : Integrable h AddCircle.haarAddCircle) (n : ℤ) :
    fourierCoeff (fun x => f x - h x) n = fourierCoeff f n - fourierCoeff h n := by
  simp only [fourierCoeff]
  rw [← integral_sub (hf.fourier_smul (-n)) (hh.fourier_smul (-n))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  simp only [smul_sub]

/-- The `n`-th Fourier coefficient of the translated difference `g − g(·+z)` is
`(1 − eⁿ(z))·c_n`. -/
theorem fourierCoeff_lpTranslate_diff (z : AddCircle boundaryPeriod) (g : BoundaryLp) (n : ℤ) :
    fourierCoeff (fun x => (g : AddCircle boundaryPeriod → ℂ) x - g (x + z)) n
      = (1 - (fourier n z : ℂ)) * fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n := by
  have hg : Integrable (g : AddCircle boundaryPeriod → ℂ) AddCircle.haarAddCircle :=
    (Lp.memLp g).integrable (by norm_num)
  have hgz : Integrable (fun x => (g : AddCircle boundaryPeriod → ℂ) (x + z))
      AddCircle.haarAddCircle :=
    ((Lp.memLp (lpTranslate z g)).integrable (by norm_num)).congr (coeFn_lpTranslate z g)
  rw [fourierCoeff_sub hg hgz, fourierCoeff_comp_add_right]
  ring

/-- **The `L²`-difference Parseval identity (the orthonormality heart).**  For an actual `L²`
boundary field `g`, the translated squared-difference energy is the weighted Fourier mode sum
`∫_x ‖g x − g(x+z)‖² = ∑' n, ‖eⁿ(z) − 1‖²·‖c_n‖²`.  Proved by Parseval
(`tsum_sq_circle_fourierCoeff`) on the honest `Lp` difference `g − τ_z g`, whose `n`-th coefficient
is `(1 − eⁿ(z))·c_n` (`fourierCoeff_lpTranslate_diff`). -/
theorem l2diff_parseval (z : AddCircle boundaryPeriod) (g : BoundaryLp) :
    (∫ x, ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2 ∂AddCircle.haarAddCircle)
      = ∑' n : ℤ, ‖(fourier n z : ℂ) - 1‖ ^ 2
          * ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 := by
  have hcoe : ((g - lpTranslate z g : BoundaryLp) : AddCircle boundaryPeriod → ℂ)
      =ᵐ[AddCircle.haarAddCircle] fun x => (g : AddCircle boundaryPeriod → ℂ) x - g (x + z) := by
    filter_upwards [Lp.coeFn_sub g (lpTranslate z g), coeFn_lpTranslate z g] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  -- coefficient formula for the difference `d = g - τ_z g`
  have hcoeff : ∀ n, ‖fourierCoeff ((g - lpTranslate z g : BoundaryLp)
        : AddCircle boundaryPeriod → ℂ) n‖ ^ 2
      = ‖(fourier n z : ℂ) - 1‖ ^ 2
          * ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 := by
    intro n
    rw [fourierCoeff_congr_ae hcoe, fourierCoeff_lpTranslate_diff]
    rw [norm_mul, mul_pow, norm_sub_rev]
  calc (∫ x, ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2 ∂AddCircle.haarAddCircle)
      = ∫ x, ‖((g - lpTranslate z g : BoundaryLp) : AddCircle boundaryPeriod → ℂ) x‖ ^ 2
          ∂AddCircle.haarAddCircle :=
        integral_congr_ae (by filter_upwards [hcoe] with x hx; rw [hx])
    _ = ∑' n : ℤ, ‖fourierCoeff ((g - lpTranslate z g : BoundaryLp)
          : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 :=
        (tsum_sq_circle_fourierCoeff (g - lpTranslate z g)).symm
    _ = ∑' n : ℤ, ‖(fourier n z : ℂ) - 1‖ ^ 2
          * ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 := tsum_congr hcoeff

/-! ## Circle integrability of the one-mode kernel integrand

The `∑'`/`∫` swap needs the per-mode circle integrand to be genuinely integrable (an unsummable or
divergent integral would collapse to junk).  This is the circle-side incarnation of the finiteness
`K_n < ∞` already proved on the interval (`kernelIntegrand_intervalIntegrable`); here it is
transported to the round-circle Haar measure. -/

/-- The circle integrand whose Haar integral is the one-mode kernel:
`z ↦ ‖eⁿ(z) − 1‖² / ‖z‖^{1+2s}`.  By definition `gagliardoKernel s n = ∫_z circleKernelIntegrand`. -/
def circleKernelIntegrand (s : ℝ) (n : ℤ) (z : AddCircle boundaryPeriod) : ℝ :=
  ‖(fourier n z : ℂ) - 1‖ ^ 2 / ‖z‖ ^ (1 + 2 * s)

theorem gagliardoKernel_eq_integral_circleKernelIntegrand (s : ℝ) (n : ℤ) :
    gagliardoKernel s n = ∫ z, circleKernelIntegrand s n z ∂AddCircle.haarAddCircle := rfl

theorem circleKernelIntegrand_nonneg (s : ℝ) (n : ℤ) (z : AddCircle boundaryPeriod) :
    0 ≤ circleKernelIntegrand s n z := by
  unfold circleKernelIntegrand; positivity

theorem circleKernelIntegrand_measurable (s : ℝ) (n : ℤ) :
    Measurable (circleKernelIntegrand s n) := by
  unfold circleKernelIntegrand
  fun_prop

/-- On the fundamental interval `(-π, π]` the circle integrand agrees with the honest 1-D integrand
`kernelIntegrand` (arc distance realized as `|a|`). -/
theorem circleKernelIntegrand_coe {s : ℝ} {n : ℤ} {a : ℝ} (ha : |a| ≤ Real.pi) :
    circleKernelIntegrand s n (a : AddCircle boundaryPeriod) = kernelIntegrand s n a := by
  simp only [circleKernelIntegrand, kernelIntegrand]
  rw [fourier_coe_boundaryPeriod, norm_coe_boundaryPeriod ha]

/-- **Circle integrability of the one-mode kernel integrand for `0 < s < 1`.**  Transported from the
interval integrability `kernelIntegrand_intervalIntegrable` through the Haar↔volume↔`(-π,π]`
change of variables.  This is the finiteness `K_n < ∞` in the form the swap needs. -/
theorem circleKernelIntegrand_integrable {s : ℝ} (hs1 : s < 1) (n : ℤ) :
    Integrable (circleKernelIntegrand s n) AddCircle.haarAddCircle := by
  refine ⟨(circleKernelIntegrand_measurable s n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  -- Reduce the Haar lintegral to a volume lintegral, then to the fundamental interval.
  have hpos : (0 : ℝ) < boundaryPeriod := by positivity
  have hscale : (volume : Measure (AddCircle boundaryPeriod))
      = ENNReal.ofReal boundaryPeriod • AddCircle.haarAddCircle :=
    AddCircle.volume_eq_smul_haarAddCircle
  have hvol : (∫⁻ z, ‖circleKernelIntegrand s n z‖ₑ ∂AddCircle.haarAddCircle)
      = (ENNReal.ofReal boundaryPeriod)⁻¹
          * ∫⁻ z, ‖circleKernelIntegrand s n z‖ₑ ∂(volume : Measure (AddCircle boundaryPeriod)) := by
    rw [hscale, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [hvol]
  -- The volume lintegral is the interval lintegral of the 1-D integrand, which is finite.
  have hb : -Real.pi + boundaryPeriod = Real.pi := by simp only [boundaryPeriod]; ring
  have hpre := AddCircle.lintegral_preimage (T := boundaryPeriod) (-Real.pi)
    (fun z => ‖circleKernelIntegrand s n z‖ₑ)
  rw [hb] at hpre
  rw [← hpre]
  -- On `Ioc (-π) π` the integrand equals `‖kernelIntegrand s n a‖ₑ`.
  have hIoc : (∫⁻ a in Set.Ioc (-Real.pi) Real.pi,
        ‖circleKernelIntegrand s n (a : AddCircle boundaryPeriod)‖ₑ)
      = ∫⁻ a in Set.Ioc (-Real.pi) Real.pi, ‖kernelIntegrand s n a‖ₑ := by
    refine lintegral_congr_ae ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall (fun a ha => ?_))
    have hle : |a| ≤ Real.pi := by
      rw [abs_le]; exact ⟨ha.1.le, ha.2⟩
    simp only [circleKernelIntegrand_coe hle]
  rw [hIoc]
  -- Finiteness from interval integrability of the 1-D integrand.
  have hint : IntegrableOn (kernelIntegrand s n) (Set.Ioc (-Real.pi) Real.pi) volume :=
    (kernelIntegrand_intervalIntegrable hs1 n).1
  refine ENNReal.mul_lt_top ?_ (hasFiniteIntegral_iff_enorm.mp hint.2)
  exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hpos)

/-! ## The Parseval `∑'`/`∫` swap for the mode densities -/

/-- **The `∑'`/`∫` swap for the Gagliardo mode densities.**  For nonnegative amplitudes `w n`
(intended: `w n = ‖c_n‖²`) with `n ↦ w n · K_n` summable, the Haar integral of the pointwise mode
sum equals the mode sum of the one-mode kernels:
`∫_z ∑' n, w n·‖eⁿ(z) − 1‖²/‖z‖^{1+2s} = ∑' n, w n·K_n`.

The summability hypothesis `hK_sum` is carried explicitly: an unsummable `∑'` collapses to `0`, so
without it the statement would be *false* rather than merely unproved.  Nonnegativity is proved (not
assumed) from `circleKernelIntegrand_nonneg`, per-mode integrability from
`circleKernelIntegrand_integrable`, and the swap is the honest Bochner interchange `integral_tsum`
whose finiteness side condition is discharged from `hK_sum`. -/
theorem integral_tsum_circleKernel {s : ℝ} (hs1 : s < 1) (w : ℤ → ℝ)
    (hw_nonneg : ∀ n, 0 ≤ w n)
    (hK_sum : Summable fun n => w n * gagliardoKernel s n) :
    (∫ z, ∑' n : ℤ, w n * circleKernelIntegrand s n z ∂AddCircle.haarAddCircle)
      = ∑' n : ℤ, w n * gagliardoKernel s n := by
  have hWK_nonneg : ∀ n, 0 ≤ w n * gagliardoKernel s n :=
    fun n => mul_nonneg (hw_nonneg n) (gagliardoKernel_nonneg s n)
  have hDint : ∀ n, Integrable (fun z => w n * circleKernelIntegrand s n z)
      AddCircle.haarAddCircle :=
    fun n => (circleKernelIntegrand_integrable hs1 n).const_mul (w n)
  have hDeq : ∀ n, (∫ z, w n * circleKernelIntegrand s n z ∂AddCircle.haarAddCircle)
      = w n * gagliardoKernel s n := by
    intro n
    rw [integral_const_mul, ← gagliardoKernel_eq_integral_circleKernelIntegrand]
  -- each mode's lower integral of the enorm is `ofReal (w n · K_n)`
  have hlin : ∀ n, (∫⁻ z, ‖w n * circleKernelIntegrand s n z‖ₑ ∂AddCircle.haarAddCircle)
      = ENNReal.ofReal (w n * gagliardoKernel s n) := by
    intro n
    have hnn : 0 ≤ᵐ[AddCircle.haarAddCircle] fun z => w n * circleKernelIntegrand s n z :=
      Filter.Eventually.of_forall
        (fun z => mul_nonneg (hw_nonneg n) (circleKernelIntegrand_nonneg s n z))
    rw [← hDeq n, ofReal_integral_eq_lintegral_ofReal (hDint n) hnn]
    refine lintegral_congr (fun z => ?_)
    rw [Real.enorm_eq_ofReal (mul_nonneg (hw_nonneg n) (circleKernelIntegrand_nonneg s n z))]
  -- the finiteness side condition of `integral_tsum`
  have hf' : (∑' n : ℤ, ∫⁻ z, ‖w n * circleKernelIntegrand s n z‖ₑ ∂AddCircle.haarAddCircle) ≠ ∞ := by
    rw [tsum_congr hlin, ← ENNReal.ofReal_tsum_of_nonneg hWK_nonneg hK_sum]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum (fun n => (hDint n).1) hf']
  exact tsum_congr hDeq

/-! ## The general-field Parseval reduction of the intrinsic Gagliardo seminorm -/

/-- **The general-field Parseval sum-over-modes reduction of the intrinsic Gagliardo seminorm.**
For an actual `L²` boundary field `g` with Fourier coefficients `c_n = fourierCoeff g n`,
`gagliardoSq s g = ∑' n, K_n · ‖c_n‖²`, the sum over Fourier modes of the one-mode kernels weighted
by the boundary Fourier energy.

The two carried hypotheses are exactly the finiteness facts an unsummable/divergent `∑'`/`∫` would
silently drop:
* `hEnergy` — integrability of the singular 2-D Gagliardo integrand on `haar × haar` (finiteness of
  the total seminorm), which licenses the Tonelli swap `integral_integral_swap`; and
* `hK_sum` — summability of the weighted mode energies `n ↦ ‖c_n‖²·K_n`, so the outer `∑'` is honest.

The chain is: translation of the inner integral (`integral_add_left_eq_self`, pointwise, no
integrability) → Tonelli swap of the `x,z` order → `l2diff_parseval` on the inner `x`-integral
(orthonormality) → `integral_tsum_circleKernel` (the `∑'`/`∫` swap).  Requires `s < 1` for the
kernel finiteness. -/
theorem gagliardoSq_eq_tsum_fourier {s : ℝ} (hs1 : s < 1) (g : BoundaryLp)
    (hEnergy : Integrable
        (Function.uncurry fun x z => ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2
          / ‖z‖ ^ (1 + 2 * s))
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
    (hK_sum : Summable fun n =>
        ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 * gagliardoKernel s n) :
    gagliardoSq s (g : AddCircle boundaryPeriod → ℂ)
      = ∑' n : ℤ, gagliardoKernel s n
          * ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 := by
  -- Step R1: translate the inner integral `y ↦ x + z` (pointwise, no integrability).
  have hR1 : gagliardoSq s (g : AddCircle boundaryPeriod → ℂ)
      = ∫ x, ∫ z, ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2 / ‖z‖ ^ (1 + 2 * s)
          ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle := by
    simp only [gagliardoSq]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    rw [← integral_add_left_eq_self
      (fun y => ‖(g : AddCircle boundaryPeriod → ℂ) x - g y‖ ^ 2 / ‖x - y‖ ^ (1 + 2 * s)) x]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    dsimp only
    rw [show x - (x + z) = -z by abel, norm_neg]
  -- Step R2: Tonelli swap of the `x, z` integration order.
  rw [hR1, integral_integral_swap hEnergy]
  -- Step P + division: the inner `x`-integral is the weighted mode density sum.
  have hInner : ∀ z, (∫ x, ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2
        / ‖z‖ ^ (1 + 2 * s) ∂AddCircle.haarAddCircle)
      = ∑' n : ℤ, ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2
          * circleKernelIntegrand s n z := by
    intro z
    rw [integral_div, l2diff_parseval z g, ← tsum_div_const]
    refine tsum_congr (fun n => ?_)
    rw [circleKernelIntegrand]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hInner)]
  -- Step S: the `∑'`/`∫` swap.
  rw [integral_tsum_circleKernel hs1
    (fun n => ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2)
    (fun n => sq_nonneg _) hK_sum]
  exact tsum_congr (fun n => mul_comm _ _)

end SteklovLean.BoundaryCircle.Gagliardo

section AxiomCheck

open SteklovLean.BoundaryCircle.Gagliardo

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.measurePreserving_add_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measurePreserving_add_boundary

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.coeFn_lpTranslate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coeFn_lpTranslate

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.fourier_mul_fourier_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourier_mul_fourier_neg

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.fourierCoeff_comp_add_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourierCoeff_comp_add_right

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.fourierCoeff_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourierCoeff_sub

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.fourierCoeff_lpTranslate_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourierCoeff_lpTranslate_diff

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.l2diff_parseval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l2diff_parseval

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoKernel_eq_integral_circleKernelIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardoKernel_eq_integral_circleKernelIntegrand

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.circleKernelIntegrand_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleKernelIntegrand_nonneg

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.circleKernelIntegrand_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleKernelIntegrand_measurable

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.circleKernelIntegrand_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleKernelIntegrand_coe

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.circleKernelIntegrand_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleKernelIntegrand_integrable

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.integral_tsum_circleKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_tsum_circleKernel

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoSq_eq_tsum_fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardoSq_eq_tsum_fourier

end AxiomCheck
