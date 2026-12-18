module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Harmonic.Analytic

@[expose] public section

/-! # Toward an interior gradient estimate for harmonic functions, from real-variable calculus

## Scope, stated before the results

The eventual target (see `docs/agent-reports/correction-hasexpansion-tau-composition.md`, Part 3,
and `HANDOVER_2026-09-16.md`) is a generic interior gradient estimate `‖∇h(a)‖ ≤ C·M/R` for `h`
harmonic on `ball a R` with `|h| ≤ M` there, proved **without** importing any of
`Mathlib.Analysis.Complex.{Schwarz, AbsMax, Liouville, BorelCaratheodory, Poisson}` or
`Mathlib.Analysis.Complex.Harmonic.MeanValue` — all confirmed **unbuilt** in this shared Mathlib
snapshot (no `.olean` under `.lake/packages/mathlib/.lake/build`), so importing any of them would
force a from-source rebuild of the shared package store, which is forbidden here.

**This file does NOT reach that estimate.** What it proves instead, entirely from
`Mathlib.Analysis.Complex.CauchyIntegral` (Cauchy's integral formula for a disk, **built**) and
`Mathlib.Analysis.Complex.Harmonic.{Basic, Analytic}` (**built**), is the precise real-analytic
input the estimate needs and does not yet have: **the circle mean-value property, not just for a
harmonic function `h : ℂ → ℝ` itself, but for each of its two real partial derivatives
`z ↦ fderiv ℝ h z 1` and `z ↦ fderiv ℝ h z I`.** This is "Step 1" and the circle half of "Step 2" of
the four-step plan in the report cited above (harmonicity/mean-value survives differentiation);
the remaining, NOT built here, half of "Step 2" (solid mean value from the circle version) and all
of "Step 3"/"Step 4" (the divergence-theorem-shaped flux identity `∫∫_{B(a,r)} ∂ᵢh = ∫_{∂B(a,r)} h·νᵢ`
that actually produces the `1/R` gain from a bound on `h` alone) are genuinely new work, not a
trivial corollary of what is proved here, and are NOT attempted in this file. See the final
docstring section and `docs/agent-reports/harmonic-interior-gradient-bound.md` for exactly what is
missing and why it was not attempted this wave.

## What is proved

* `circleIntegral_eq_two_pi_mul_center` — the Cauchy **mean-value formula** for a `ℂ`-valued
  function that is complex-differentiable on an open disc and continuous on its closure: the
  average of `f` over any interior circle equals `f` at the center. Derived directly from
  `DiffContOnCl.circleIntegral_sub_inv_smul` (Cauchy's integral formula, built) by unfolding
  `circleIntegral` and cancelling the `circleMap`/`(z - c)⁻¹` factor — no Poisson kernel, no
  Borel–Carathéodory, no `AbsMax`/`Schwarz`/`Liouville`.
* `harmonic_circleAverage` — the circle mean-value property for a **harmonic** `h : ℂ → ℝ`,
  obtained by applying the above to the local holomorphic completion `F` with `Re F = h`
  furnished by `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq` (built), then
  taking real parts.
* `harmonic_deriv_one_circleAverage` / `harmonic_deriv_I_circleAverage` — the circle mean-value
  property for the two real partial derivatives of a harmonic `h`, obtained by applying the same
  Cauchy mean-value formula to the auxiliary complex-differentiable function
  `g z = fderiv ℝ h z 1 - I * fderiv ℝ h z I` already built and used by
  `HarmonicAt.differentiableAt_complex_partial` (built, in `Harmonic/Analytic.lean`), then taking
  real/imaginary parts. This is the genuinely new content: it shows the two partial derivatives of
  a harmonic function separately satisfy the same circle mean-value characterization that `h`
  itself does, with **no** appeal to the Laplacian commuting with `fderiv` and no appeal to
  `AnalyticAt`/`ContDiff` bootstrapping beyond what `differentiableAt_complex_partial` already
  supplies.

None of these needs `h` bounded; the amplitude hypothesis `|h| ≤ M` of the eventual gradient
estimate is not used anywhere in this file, because the mean-value identities proved here are
exact equalities, not estimates. No `sorry`, no new `axiom`, no vacuous witness: every hypothesis
(`0 < R`, `HarmonicOnNhd h (ball a R)`, `0 < r`, `r < R`) is satisfiable and is actually used.
-/

noncomputable section

open Complex InnerProductSpace Metric MeasureTheory
open scoped Real

namespace SteklovLean.HarmonicInteriorGradientBound

/-! ## The Cauchy mean-value formula on a disc -/

/-- **Cauchy's mean-value formula.** If `f : ℂ → ℂ` is complex-differentiable on the open disc
`ball c R` and continuous on its closure, then the average of `f` over the boundary circle equals
the value of `f` at the center: `∫ θ in 0..2π, f (circleMap c R θ) = 2π * f c`.

Proved directly from the built Cauchy integral formula
`DiffContOnCl.circleIntegral_sub_inv_smul : ∮ z in C(c,R), (z - w)⁻¹ • f z = 2πI • f w` (specialised
to `w = c`) by unfolding the definition of `circleIntegral` and cancelling the resulting factor
`circleMap 0 R θ * I * (circleMap 0 R θ)⁻¹ = I` (valid since `R ≠ 0` keeps `circleMap 0 R θ`
nonzero), then cancelling the common factor `I` on both sides. No Poisson kernel is used. -/
theorem circleIntegral_eq_two_pi_mul_center {R : ℝ} {c : ℂ} {f : ℂ → ℂ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball c R)) :
    ∫ θ in (0 : ℝ)..2 * π, f (circleMap c R θ) = (2 * π : ℂ) * f c := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have hcauchy := hf.circleIntegral_sub_inv_smul hc
  rw [circleIntegral] at hcauchy
  have hne : ∀ θ : ℝ, circleMap 0 R θ ≠ 0 := fun _ => circleMap_ne_center hR.ne'
  have hcollapse : ∀ θ : ℝ,
      deriv (circleMap c R) θ • (circleMap c R θ - c)⁻¹ • f (circleMap c R θ)
        = I * f (circleMap c R θ) := by
    intro θ
    rw [deriv_circleMap, circleMap_sub_center, smul_eq_mul, smul_eq_mul]
    field_simp [hne θ]
  simp_rw [hcollapse] at hcauchy
  rw [intervalIntegral.integral_const_mul] at hcauchy
  have hcauchy' : I * (∫ θ in (0 : ℝ)..2 * π, f (circleMap c R θ)) = I * ((2 * π : ℂ) * f c) := by
    rw [hcauchy]; ring
  exact mul_left_cancel₀ Complex.I_ne_zero hcauchy'

/-- The circle of radius `r` around `a` lies in the open ball of radius `R` whenever `0 < r < R`. -/
theorem circleMap_mem_ball_of_lt {a : ℂ} {r R : ℝ} (hr0 : 0 < r) (hrR : r < R) (θ : ℝ) :
    circleMap a r θ ∈ ball a R := by
  rw [mem_ball, Complex.dist_eq, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr0]
  exact hrR

/-! ## Circle mean value for harmonic functions and their partial derivatives -/

/-- **Circle mean-value property for a harmonic function.** If `h : ℂ → ℝ` is harmonic on
`ball a R`, then for every interior radius `0 < r < R` the average of `h` over the circle of
radius `r` centered at `a` equals `h a`.

Proved by lifting `h` to its local holomorphic completion `F` (`Re F = h` on `ball a R`, from
`InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`, built), applying
`circleIntegral_eq_two_pi_mul_center` to `F` on the smaller disc `ball a r`, and taking real
parts. -/
theorem harmonic_circleAverage {h : ℂ → ℝ} {a : ℂ} {R : ℝ}
    (hharm : HarmonicOnNhd h (ball a R)) {r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    ∫ θ in (0 : ℝ)..2 * π, h (circleMap a r θ) = 2 * π * h a := by
  obtain ⟨F, hFanalytic, hFeq⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  have hFdiff : DifferentiableOn ℂ F (ball a R) := hFanalytic.differentiableOn
  have hFdcc : DiffContOnCl ℂ F (ball a r) := hFdiff.diffContOnCl_ball (closedBall_subset_ball hrR)
  have hcauchy := circleIntegral_eq_two_pi_mul_center hr0 hFdcc
  have hre : ∀ θ : ℝ, (F (circleMap a r θ)).re = h (circleMap a r θ) :=
    fun θ => hFeq (circleMap_mem_ball_of_lt hr0 hrR θ)
  have hha : (F a).re = h a := hFeq (mem_ball_self (hr0.trans hrR))
  have hcont : Continuous (fun θ : ℝ => F (circleMap a r θ)) :=
    hFdcc.continuousOn_ball.comp_continuous (by fun_prop)
      (fun θ => circleMap_mem_closedBall a hr0.le θ)
  have hL := Complex.reCLM.intervalIntegral_comp_comm
    (a := (0 : ℝ)) (b := 2 * π) (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π))
  simp only [Complex.reCLM_apply] at hL
  rw [show (∫ θ in (0:ℝ)..2*π, (F (circleMap a r θ)).re)
      = ∫ θ in (0:ℝ)..2*π, h (circleMap a r θ) from
      intervalIntegral.integral_congr (fun θ _ => hre θ)] at hL
  rw [hL, hcauchy]
  simp [Complex.mul_re, hha]

/-- **Circle mean-value property for `∂ₓh`, the `1`-directional real partial derivative.** If
`h : ℂ → ℝ` is harmonic on `ball a R`, then `z ↦ fderiv ℝ h z 1` satisfies the same circle
mean-value identity as `h` itself.

Proved by applying `circleIntegral_eq_two_pi_mul_center` to the auxiliary complex-differentiable
function `g z = fderiv ℝ h z 1 - I * fderiv ℝ h z I` (complex-differentiability of `g` on
`ball a R` is exactly `HarmonicAt.differentiableAt_complex_partial`, built in
`Harmonic/Analytic.lean`), then taking real parts, using `(g z).re = fderiv ℝ h z 1`. -/
theorem harmonic_deriv_one_circleAverage {h : ℂ → ℝ} {a : ℂ} {R : ℝ}
    (hharm : HarmonicOnNhd h (ball a R)) {r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ h (circleMap a r θ) 1
      = 2 * π * fderiv ℝ h a 1 := by
  set g : ℂ → ℂ := fun z => (fderiv ℝ h z 1 : ℂ) - I * (fderiv ℝ h z I : ℂ) with hg_def
  have hgdiff : DifferentiableOn ℂ g (ball a R) :=
    fun z hz => (HarmonicAt.differentiableAt_complex_partial (hharm z hz)).differentiableWithinAt
  have hgdcc : DiffContOnCl ℂ g (ball a r) := hgdiff.diffContOnCl_ball (closedBall_subset_ball hrR)
  have hcauchy := circleIntegral_eq_two_pi_mul_center hr0 hgdcc
  have hre : ∀ z : ℂ, (g z).re = fderiv ℝ h z 1 := by
    intro z; simp [hg_def]
  have hcont : Continuous (fun θ : ℝ => g (circleMap a r θ)) :=
    hgdcc.continuousOn_ball.comp_continuous (by fun_prop)
      (fun θ => circleMap_mem_closedBall a hr0.le θ)
  have hL := Complex.reCLM.intervalIntegral_comp_comm
    (a := (0 : ℝ)) (b := 2 * π) (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π))
  simp only [Complex.reCLM_apply] at hL
  rw [show (∫ θ in (0:ℝ)..2*π, (g (circleMap a r θ)).re)
      = ∫ θ in (0:ℝ)..2*π, fderiv ℝ h (circleMap a r θ) 1 from
      intervalIntegral.integral_congr (fun θ _ => hre _)] at hL
  rw [hL, hcauchy]
  simp [Complex.mul_re, hre]

/-- **Circle mean-value property for `∂_yh`, the `I`-directional real partial derivative.** If
`h : ℂ → ℝ` is harmonic on `ball a R`, then `z ↦ fderiv ℝ h z I` satisfies the same circle
mean-value identity as `h` itself.

Same construction as `harmonic_deriv_one_circleAverage`, taking imaginary parts of the Cauchy
mean-value formula applied to `g` instead of real parts, using `(g z).im = -fderiv ℝ h z I`. -/
theorem harmonic_deriv_I_circleAverage {h : ℂ → ℝ} {a : ℂ} {R : ℝ}
    (hharm : HarmonicOnNhd h (ball a R)) {r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ h (circleMap a r θ) I
      = 2 * π * fderiv ℝ h a I := by
  set g : ℂ → ℂ := fun z => (fderiv ℝ h z 1 : ℂ) - I * (fderiv ℝ h z I : ℂ) with hg_def
  have hgdiff : DifferentiableOn ℂ g (ball a R) :=
    fun z hz => (HarmonicAt.differentiableAt_complex_partial (hharm z hz)).differentiableWithinAt
  have hgdcc : DiffContOnCl ℂ g (ball a r) := hgdiff.diffContOnCl_ball (closedBall_subset_ball hrR)
  have hcauchy := circleIntegral_eq_two_pi_mul_center hr0 hgdcc
  have him : ∀ z : ℂ, (g z).im = -fderiv ℝ h z I := by
    intro z; simp [hg_def]
  have hcont : Continuous (fun θ : ℝ => g (circleMap a r θ)) :=
    hgdcc.continuousOn_ball.comp_continuous (by fun_prop)
      (fun θ => circleMap_mem_closedBall a hr0.le θ)
  have hL := Complex.imCLM.intervalIntegral_comp_comm
    (a := (0 : ℝ)) (b := 2 * π) (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π))
  simp only [Complex.imCLM_apply] at hL
  rw [show (∫ θ in (0:ℝ)..2*π, (g (circleMap a r θ)).im)
      = ∫ θ in (0:ℝ)..2*π, -fderiv ℝ h (circleMap a r θ) I from
      intervalIntegral.integral_congr (fun θ _ => him _)] at hL
  rw [intervalIntegral.integral_neg] at hL
  rw [neg_eq_iff_eq_neg.mp hL, hcauchy]
  simp [Complex.mul_im, him]

/-!
## What remains before the actual `interior_gradient_bound` theorem

The three theorems above give exact circle mean-value identities for `h`, `∂ₓh`, `∂_yh`
individually. They do **not** yet give the interior gradient estimate `‖∇h(a)‖ ≤ C·M/R`, because
none of them relates the value `fderiv ℝ h a 1` (resp. `fderiv ℝ h a I`) at the **center** to
values of `h` itself — only to values of `fderiv ℝ h` on the circle, which carries no bound from
`|h| ≤ M` without further work. Two more genuinely new steps are needed, neither attempted here:

1. **Solid (area) mean value from the circle version.** Integrating
   `harmonic_deriv_one_circleAverage`'s identity in `r` against the polar measure `r dr` (via
   `Complex.integral_comp_polarCoord_symm`, built, restricted to the disc) gives
   `∫∫_{ball a r} fderiv ℝ h z 1 dz = π r² · fderiv ℝ h a 1`. This is routine given the circle
   identity but was not formalised this wave.
2. **The flux identity converting that area integral into a boundary integral of `h` itself** —
   the genuine divergence-theorem content, `∫∫_{ball a r} ∂ₓh = ∫_{∂ ball a r} h · ν₁`. This is
   what actually produces the `1/r` gain from `sup |h| ≤ M` (an amplitude bound on `h`, not on its
   derivative). A derivation sketch via two integrations by parts in polar coordinates (radial and
   angular, using periodicity to kill the angular boundary term, in the same style as
   `SteklovLean.FlatCylinderGreenIdentity`) is recorded in
   `docs/agent-reports/harmonic-interior-gradient-bound.md`; it needs differentiating a circle
   integral under the integral sign twice and the polar chain-rule identity for `∂ₓh` in terms of
   `∂ᵣh`/`∂_θh`, none of which is built here.

Both steps are real-variable, need no complex-analytic machinery beyond what already appears
above, and are the natural continuation for the next wave.
-/

/-! ## Guarded axiom checks -/

/-- info: 'SteklovLean.HarmonicInteriorGradientBound.circleIntegral_eq_two_pi_mul_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleIntegral_eq_two_pi_mul_center

/-- info: 'SteklovLean.HarmonicInteriorGradientBound.harmonic_circleAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_circleAverage

/-- info: 'SteklovLean.HarmonicInteriorGradientBound.harmonic_deriv_one_circleAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_deriv_one_circleAverage

/-- info: 'SteklovLean.HarmonicInteriorGradientBound.harmonic_deriv_I_circleAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_deriv_I_circleAverage

end SteklovLean.HarmonicInteriorGradientBound
