module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.IntrinsicBoundaryGagliardoParseval

@[expose] public section

/-!
# Finiteness of the singular 2-D Gagliardo integrand (discharging `hEnergy`)

`IntrinsicBoundaryGagliardoParseval.gagliardoSq_eq_tsum_fourier` reduced the intrinsic Gagliardo
seminorm to the Fourier mode sum, but carried an explicit `hEnergy` hypothesis: the 2-D Bochner
integrability of the singular integrand `(x,z) ↦ ‖g x − g(x+z)‖² / ‖z‖^{1+2s}` on `haar × haar`,
needed to license the Tonelli swap.  This module **discharges that hypothesis** from the *summability*
side condition `hK_sum` alone (the summability of the weighted mode energies), so the keystone can be
applied to any actual `L²` boundary field for which the weighted Fourier energy is finite — no bounded
or Lipschitz dominating function is used, so the discharge is genuinely valid for infinite-mode
fields.

## What this establishes (namespace `SteklovLean.BoundaryCircle.Gagliardo`)

* `gagliardo_integrand_aestronglyMeasurable` — joint (product) `AEStronglyMeasurable`ity of the
  integrand, via the measure-preserving shear `(x,z) ↦ (x, x+z)` and the projection
  measure-preserving maps `fst`/`snd` (`haar` is a probability measure, so these preserve the
  product measure).

* `lintegral_gagliardo_integrand_eq` — the **nonnegative ENNReal/Tonelli finiteness identity**:
  `∫⁻_{(x,z)} ‖g x − g(x+z)‖²/‖z‖^{1+2s} = ENNReal.ofReal (∑' n, ‖c_n‖²·K_n)`.  Proved by the
  nonnegative Tonelli swap `lintegral_prod_symm`, the inner `x`-Parseval (`l2diff_parseval` lifted to
  `∫⁻` through `ofReal_integral_eq_lintegral_ofReal`), and the `∑'`/`∫⁻` swap `lintegral_tsum` —
  exactly the ENNReal analogue of `integral_tsum_circleKernel`.

* `gagliardo_integrand_integrable` — the discharged **`hEnergy`**: from `hK_sum` (finiteness of the
  weighted mode energy) the integrand is 2-D Bochner integrable.  The summability hypothesis is
  genuinely necessary (an unsummable `∑'` collapses to `0`, making the ENNReal identity false).

* `gagliardoSq_eq_tsum_fourier_of_summable` — the keystone with `hEnergy` removed: for `s < 1` (and
  `0 < s`, for the kernel integrability used to feed the finiteness) and any `L²` field `g` with
  `hK_sum`, `gagliardoSq s g = ∑' n, K_n·‖c_n‖²`.

## What this does NOT establish

This does not build the `H^{1/2}`/`H^{3/2}` continuous-linear boundary embeddings
(`Paper1AnalyticInput.i12`/`i32`); those require the norm-equivalence CLM infrastructure that is not
built here.  Rows 24/25 therefore remain `reduction`.
-/

open MeasureTheory Complex
open scoped ComplexConjugate ENNReal Real

noncomputable section

namespace SteklovLean.BoundaryCircle.Gagliardo

open SteklovLean.CircleFourierL2

/-- Joint `AEStronglyMeasurable`ity of the translated field `(x,z) ↦ g(x+z)` on the product Haar
measure.  The map `(x,z) ↦ (x, x+z)` is the measure-preserving shear (`measurePreserving_prod_add`,
`haar` left-invariant), and `g ∘ snd` is `AEStronglyMeasurable` because `snd` preserves the product
measure (`haar` a probability measure). -/
theorem aestronglyMeasurable_comp_add (g : BoundaryLp) :
    AEStronglyMeasurable
      (fun p : AddCircle boundaryPeriod × AddCircle boundaryPeriod =>
        (g : AddCircle boundaryPeriod → ℂ) (p.1 + p.2))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  have hg : AEStronglyMeasurable (g : AddCircle boundaryPeriod → ℂ) AddCircle.haarAddCircle :=
    Lp.aestronglyMeasurable g
  have hsnd : AEStronglyMeasurable
      (fun p : AddCircle boundaryPeriod × AddCircle boundaryPeriod =>
        (g : AddCircle boundaryPeriod → ℂ) p.2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    hg.comp_measurePreserving (measurePreserving_snd)
  have hshear : MeasurePreserving
      (fun z : AddCircle boundaryPeriod × AddCircle boundaryPeriod => (z.1, z.1 + z.2))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    measurePreserving_prod_add _ _
  have h := hsnd.comp_measurePreserving hshear
  simpa only [Function.comp_def] using h

/-- Joint `AEStronglyMeasurable`ity of `(x,z) ↦ g x` on the product Haar measure (via `fst`). -/
theorem aestronglyMeasurable_comp_fst (g : BoundaryLp) :
    AEStronglyMeasurable
      (fun p : AddCircle boundaryPeriod × AddCircle boundaryPeriod =>
        (g : AddCircle boundaryPeriod → ℂ) p.1)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  have hg : AEStronglyMeasurable (g : AddCircle boundaryPeriod → ℂ) AddCircle.haarAddCircle :=
    Lp.aestronglyMeasurable g
  exact hg.comp_measurePreserving (measurePreserving_fst)

/-- Joint `AEStronglyMeasurable`ity of the full singular Gagliardo integrand. -/
theorem gagliardo_integrand_aestronglyMeasurable {s : ℝ} (g : BoundaryLp) :
    AEStronglyMeasurable
      (Function.uncurry fun x z => ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2
        / ‖z‖ ^ (1 + 2 * s))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  have hnum : AEStronglyMeasurable
      (fun p : AddCircle boundaryPeriod × AddCircle boundaryPeriod =>
        ‖(g : AddCircle boundaryPeriod → ℂ) p.1 - g (p.1 + p.2)‖ ^ 2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    (((aestronglyMeasurable_comp_fst g).sub (aestronglyMeasurable_comp_add g)).norm).pow 2
  have hden : AEStronglyMeasurable
      (fun p : AddCircle boundaryPeriod × AddCircle boundaryPeriod => (‖p.2‖ ^ (1 + 2 * s))⁻¹)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  simp only [Function.uncurry_def, div_eq_mul_inv]
  exact hnum.mul hden

/-- Circle-side integrability of the squared translated difference `x ↦ ‖g x − g(x+z)‖²` for fixed
`z`: it is the square of the `L²` norm of the honest `Lp` difference `g − τ_z g`. -/
theorem integrable_normSq_diff (z : AddCircle boundaryPeriod) (g : BoundaryLp) :
    Integrable (fun x => ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2)
      AddCircle.haarAddCircle := by
  have hcoe : ((g - lpTranslate z g : BoundaryLp) : AddCircle boundaryPeriod → ℂ)
      =ᵐ[AddCircle.haarAddCircle] fun x => (g : AddCircle boundaryPeriod → ℂ) x - g (x + z) := by
    filter_upwards [Lp.coeFn_sub g (lpTranslate z g), coeFn_lpTranslate z g] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  have hbase : Integrable
      (fun x => ‖((g - lpTranslate z g : BoundaryLp) : AddCircle boundaryPeriod → ℂ) x‖ ^ 2)
      AddCircle.haarAddCircle :=
    ((Lp.memLp (g - lpTranslate z g)).norm).integrable_sq
  refine hbase.congr ?_
  filter_upwards [hcoe] with x hx
  rw [hx]

/-- The inner `x`-integral of the singular integrand, as a nonnegative ENNReal, equals the weighted
mode-density sum.  Combines the constant `z`-factor, `l2diff_parseval` (lifted to `∫⁻` via
`ofReal_integral_eq_lintegral_ofReal`), and `ofReal`-additivity of the (summable) mode sum. -/
theorem lintegral_inner_eq {s : ℝ} (g : BoundaryLp) (z : AddCircle boundaryPeriod) :
    (∫⁻ x, ENNReal.ofReal (‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2
        / ‖z‖ ^ (1 + 2 * s)) ∂AddCircle.haarAddCircle)
      = ∑' n : ℤ, ENNReal.ofReal
          (‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 * circleKernelIntegrand s n z) := by
  set c : ℝ := (‖z‖ ^ (1 + 2 * s))⁻¹ with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  -- rewrite the integrand as `ofReal c * ofReal (‖g x − g(x+z)‖²)`
  have hstep1 : (∫⁻ x, ENNReal.ofReal (‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2
        / ‖z‖ ^ (1 + 2 * s)) ∂AddCircle.haarAddCircle)
      = ∫⁻ x, ENNReal.ofReal c
          * ENNReal.ofReal (‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2)
          ∂AddCircle.haarAddCircle := by
    refine lintegral_congr (fun x => ?_)
    rw [div_eq_inv_mul, ← hc, ENNReal.ofReal_mul hc0]
  rw [hstep1]
  -- pull the `z`-constant out of the `x`-integral
  have hmeas : AEMeasurable
      (fun x => ENNReal.ofReal (‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2))
      AddCircle.haarAddCircle :=
    (integrable_normSq_diff z g).aemeasurable.ennreal_ofReal
  rw [lintegral_const_mul'' _ hmeas]
  -- the inner `x`-integral is `ofReal (∫ ...)` = `ofReal (∑' n, ...)`
  have hxParseval : (∫⁻ x, ENNReal.ofReal (‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2)
        ∂AddCircle.haarAddCircle)
      = ENNReal.ofReal (∑' n : ℤ, ‖(fourier n z : ℂ) - 1‖ ^ 2
          * ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_normSq_diff z g)
      (Filter.Eventually.of_forall (fun x => by positivity)), l2diff_parseval z g]
  rw [hxParseval]
  -- distribute `ofReal` over the (summable) mode sum and fold in the constant `c`
  have hsummable : Summable fun n : ℤ => ‖(fourier n z : ℂ) - 1‖ ^ 2
      * ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_sq_circle_fourierCoeff g).mul_left 4)
    have hb : ‖(fourier n z : ℂ) - 1‖ ^ 2 ≤ 4 := by
      have h2 : ‖(fourier n z : ℂ) - 1‖ ≤ 2 := by
        calc ‖(fourier n z : ℂ) - 1‖ ≤ ‖(fourier n z : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_fourier_apply]; norm_num
      nlinarith [norm_nonneg ((fourier n z : ℂ) - 1)]
    have hcoeff : (0 : ℝ) ≤ ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right hb hcoeff
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsummable, ← ENNReal.tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rw [← ENNReal.ofReal_mul hc0]
  congr 1
  rw [circleKernelIntegrand, hc]
  ring

/-- The nonnegative Tonelli identity includes infinite energy and requires no
spectral summability. The integral of the actual singular difference kernel is
`∑' n, ENNReal.ofReal (‖c_n‖² * K_n)`. Tonelli and Parseval establish this identity
before finiteness is known; finiteness can subsequently be read in either direction. -/
theorem lintegral_gagliardo_integrand_eq_tsum {s : ℝ} (hs1 : s < 1) (g : BoundaryLp) :
    (∫⁻ p, ENNReal.ofReal
        (‖(g : AddCircle boundaryPeriod → ℂ) p.1 - g (p.1 + p.2)‖ ^ 2 / ‖p.2‖ ^ (1 + 2 * s))
        ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
      = ∑' n : ℤ, ENNReal.ofReal
          (‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 * gagliardoKernel s n) := by
  -- nonnegative Tonelli swap: integrate `x` first
  have hAEM : AEMeasurable
      (fun p : AddCircle boundaryPeriod × AddCircle boundaryPeriod => ENNReal.ofReal
        (‖(g : AddCircle boundaryPeriod → ℂ) p.1 - g (p.1 + p.2)‖ ^ 2 / ‖p.2‖ ^ (1 + 2 * s)))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    have := (gagliardo_integrand_aestronglyMeasurable (s := s) g).aemeasurable.ennreal_ofReal
    simpa only [Function.uncurry] using this
  rw [lintegral_prod_symm _ hAEM]
  -- inner `x`-integral via the Parseval density identity
  have hinner : (∫⁻ z, ∫⁻ x, ENNReal.ofReal
        (‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2 / ‖z‖ ^ (1 + 2 * s))
        ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle)
      = ∫⁻ z, ∑' n : ℤ, ENNReal.ofReal
          (‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 * circleKernelIntegrand s n z)
          ∂AddCircle.haarAddCircle := by
    refine lintegral_congr (fun z => ?_)
    exact lintegral_inner_eq g z
  rw [hinner]
  -- `∑'`/`∫⁻` swap
  have hmeasn : ∀ n : ℤ, AEMeasurable
      (fun z => ENNReal.ofReal
        (‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 * circleKernelIntegrand s n z))
      AddCircle.haarAddCircle := by
    intro n
    exact ((circleKernelIntegrand_measurable s n).const_mul _).ennreal_ofReal.aemeasurable
  rw [lintegral_tsum hmeasn]
  -- each mode's `∫⁻` is `ofReal (‖c_n‖²·K_n)`
  have hterm : ∀ n : ℤ, (∫⁻ z, ENNReal.ofReal
        (‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 * circleKernelIntegrand s n z)
        ∂AddCircle.haarAddCircle)
      = ENNReal.ofReal (‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2
          * gagliardoKernel s n) := by
    intro n
    have hint : Integrable
        (fun z => ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2
          * circleKernelIntegrand s n z) AddCircle.haarAddCircle :=
      (circleKernelIntegrand_integrable hs1 n).const_mul _
    have hnn : 0 ≤ᵐ[AddCircle.haarAddCircle]
        fun z => ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2
          * circleKernelIntegrand s n z :=
      Filter.Eventually.of_forall (fun z => by
        exact mul_nonneg (by positivity) (circleKernelIntegrand_nonneg s n z))
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
      ← gagliardoKernel_eq_integral_circleKernelIntegrand]
  exact tsum_congr hterm

/-- For summable spectral energy, the extended identity has its finite real form. -/
theorem lintegral_gagliardo_integrand_eq {s : ℝ} (hs1 : s < 1) (g : BoundaryLp)
    (hK_sum : Summable fun n =>
        ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 * gagliardoKernel s n) :
    (∫⁻ p, ENNReal.ofReal
        (‖(g : AddCircle boundaryPeriod → ℂ) p.1 - g (p.1 + p.2)‖ ^ 2 / ‖p.2‖ ^ (1 + 2 * s))
        ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
      = ENNReal.ofReal (∑' n : ℤ,
          ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 * gagliardoKernel s n) := by
  rw [lintegral_gagliardo_integrand_eq_tsum hs1 g,
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (by positivity) (gagliardoKernel_nonneg s n)) hK_sum]

/-- **The discharged `hEnergy`.**  For `s < 1` and any `L²` boundary field `g` whose weighted mode
energy `n ↦ ‖c_n‖²·K_n` is summable, the singular 2-D Gagliardo integrand is Bochner integrable on
`haar × haar`.  This removes the integrability side condition of `gagliardoSq_eq_tsum_fourier` for
every field with finite weighted Fourier energy — no bounded/Lipschitz dominating function is used, so
it is valid for genuine infinite-mode fields.  The summability hypothesis is necessary: an unsummable
weighted energy means the seminorm is genuinely infinite, so the integrand is genuinely not
integrable. -/
theorem gagliardo_integrand_integrable {s : ℝ} (hs1 : s < 1) (g : BoundaryLp)
    (hK_sum : Summable fun n =>
        ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 * gagliardoKernel s n) :
    Integrable
      (Function.uncurry fun x z => ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2
        / ‖z‖ ^ (1 + 2 * s))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  refine ⟨gagliardo_integrand_aestronglyMeasurable g, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hconv : (∫⁻ p, ‖Function.uncurry
        (fun x z => ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2 / ‖z‖ ^ (1 + 2 * s)) p‖ₑ
        ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
      = ∫⁻ p, ENNReal.ofReal
          (‖(g : AddCircle boundaryPeriod → ℂ) p.1 - g (p.1 + p.2)‖ ^ 2 / ‖p.2‖ ^ (1 + 2 * s))
          ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    refine lintegral_congr (fun p => ?_)
    rw [show (Function.uncurry
          (fun x z => ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2
            / ‖z‖ ^ (1 + 2 * s))) p
        = ‖(g : AddCircle boundaryPeriod → ℂ) p.1 - g (p.1 + p.2)‖ ^ 2 / ‖p.2‖ ^ (1 + 2 * s)
        from rfl,
      Real.enorm_eq_ofReal (by positivity)]
  rw [hconv, lintegral_gagliardo_integrand_eq hs1 g hK_sum]
  exact ENNReal.ofReal_lt_top

/-- **The general-field Parseval reduction with `hEnergy` discharged.**  For `s < 1` and any `L²`
boundary field `g` whose weighted mode energy is summable, `gagliardoSq s g = ∑' n, K_n · ‖c_n‖²`.
The only remaining hypothesis is `hK_sum` (genuinely necessary: an unsummable `∑'` collapses to `0`). -/
theorem gagliardoSq_eq_tsum_fourier_of_summable {s : ℝ} (hs1 : s < 1) (g : BoundaryLp)
    (hK_sum : Summable fun n =>
        ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 * gagliardoKernel s n) :
    gagliardoSq s (g : AddCircle boundaryPeriod → ℂ)
      = ∑' n : ℤ, gagliardoKernel s n
          * ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 :=
  gagliardoSq_eq_tsum_fourier hs1 g (gagliardo_integrand_integrable hs1 g hK_sum) hK_sum

end SteklovLean.BoundaryCircle.Gagliardo

section AxiomCheck

open SteklovLean.BoundaryCircle.Gagliardo

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.aestronglyMeasurable_comp_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aestronglyMeasurable_comp_add

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.aestronglyMeasurable_comp_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aestronglyMeasurable_comp_fst

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardo_integrand_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardo_integrand_aestronglyMeasurable

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.integrable_normSq_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrable_normSq_diff

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.lintegral_inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_inner_eq

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.lintegral_gagliardo_integrand_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_gagliardo_integrand_eq

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardo_integrand_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardo_integrand_integrable

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoSq_eq_tsum_fourier_of_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardoSq_eq_tsum_fourier_of_summable

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.lintegral_gagliardo_integrand_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.Gagliardo.lintegral_gagliardo_integrand_eq_tsum

end AxiomCheck
