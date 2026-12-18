module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Elliptic
public import SteklovLean.ModelLocalizationLeibniz
public import SteklovLean.CatenoidEndLocalizedWeakHarmonic
public import SteklovLean.CatenoidEndInteriorEllipticRegularity

@[expose] public section

/-!
# The Sobolev multiplier bound (order-2 core) and the harmonic order-gain climb

`SteklovLean.CatenoidEndInteriorEllipticRegularity`'s LIMITATION header names, as the sole surviving
analytic atom (1)/(A) of the interior-elliptic-regularity chain, the **Sobolev multiplier bound**
`MemSobolev s 2 f ⇒ MemSobolev s 2 (χ·f)` for a bounded smooth compactly-supported cutoff `χ`
(`smulLeftCLM`), *whose order-2 core is the sub-lemma* "multiplication of an `L²`-representable
tempered distribution by a bounded smooth compactly-supported `χ` is `L²`-representable, with product
the pointwise product".  This module lands that sub-lemma and the order-2 multiplier it powers, and
assembles the harmonic order-gain climb from `harmonic_localized_laplacian` and
`Elliptic.memSobolev_of_laplacian`.

* `smulLeftCLM_memSobolev_zero` — **the order-0 (`L²`) multiplier core** (the named sub-lemma):
  multiplication of an `L²`-representable distribution `f` (`MemSobolev 0 2 f`, i.e. `f = (w:𝓢')`,
  `w ∈ L²`) by a compactly-supported smooth `χ` is again `L²`-representable, and — as the tempered
  distribution — is the pointwise `Lp` product `(χ·w : 𝓢')`.  Proof: `χ ∈ L^∞` (bounded, compact
  support), so `Lp.toTemperedDistribution_smul_eq` (Hölder triple `∞,2,2`) identifies
  `smulLeftCLM χ (w:𝓢')` with `((χ.toLp) • w : L²)`.
* `smulLeftCLM_memSobolev_two` — **the Sobolev multiplier bound at order 2** (atom (A)'s order-2
  core, for *every* `f`): `MemSobolev 2 2 f ⇒ MemSobolev 2 2 (χ·f)`.  Proof: `χ·f ∈ H^0` and
  `Δ(χ·f) ∈ H^0` (each Leibniz term `(∂²_{bᵢ}χ)·f`, `(∂_{bᵢ}χ)·(∂_{bᵢ}f)`, `χ·(∂_{bᵢ}∂_{bᵢ}f)` is a
  cutoff product of an `H^0` field by the order-0 core, since `f, ∂f, ∂∂f ∈ H^0` for `f ∈ H^2`), so
  `Elliptic.memSobolev_of_laplacian` gains the two derivatives back: `χ·f ∈ H^{0+2} = H^2`.
* `harmonic_memSobolev_climb` — **the harmonic order-gain climb** `H^s → H^{s+2}` for the cut-off of
  a weakly harmonic field: for `Δ f = 0`, if `χ·f` and the strictly-lower-order harmonic-drop
  combination `(Σᵢ ∂²_{bᵢ}χ)·f + 2 Σᵢ (∂_{bᵢ}χ)·(∂_{bᵢ}f)` both lie in `H^s`, then `χ·f ∈ H^{s+2}`.
  Proof: `harmonic_localized_laplacian` rewrites `Δ(χ·f)` as exactly that combination (the `χ·Δf`
  term drops under `Δf=0`), which is the `H^s`-Laplacian hypothesis of `memSobolev_of_laplacian`.

**LIMITATION (stated before the results).**  These close the *named* atom (A) — the multiplier bound
at its order-2 core — and the mechanism (B) of the climb, but they do **NOT** promote rows 5/6, and
they do **NOT** discharge the `s > 5/2` hypothesis of
`interior_elliptic_regularity_cutoff_jet_and_pointwise_ODE` for a nonzero end field.  The reason is a
*genuine wall*, not a missing lemma:

1. For a **general** `f ∈ H^2`, the multiplier climbs only to `H^2`, not past `5/2`: the Leibniz
   term `χ·Δf` is only in `H^0` (as `Δf ∈ H^0`), so `Δ(χ·f) ∉ H^1` in general — one cannot gain
   regularity the field does not have.  Passing `Δf` to higher order requires the field's own weak
   ODE `∂∂f = a₂∂f + a₁f` to bootstrap `f`.
2. But a **whole-line tempered** distribution satisfying a *global* constant-coefficient weak ODE and
   lying in any `L²`-Sobolev space is `0` (its characteristic exponentials are never `L²` on the
   line; the affine solutions of `∂∂f=0` are not `L²` either).  So the joint hypotheses "`f ∈ H^2`
   *and* global weak ODE" are met only by `f = 0` — the `s > 5/2` discharge for a nonzero mode is
   **structurally impossible on the whole-line interface**, exactly as
   `CatenoidEndInteriorEllipticRegularity` and the rows-5/6 reports record: the genuine growing mode
   `e^{nσ}` must be routed through the cutoff (its cut-off product is Schwartz), not through a
   whole-line `𝓢'` witness.

So the non-vacuous carriers of `interior_elliptic_regularity_cutoff_jet_and_pointwise_ODE` remain the
**affine heads** (`constDist`, and — "not just `constDist`" — the linear head `linDist` below), whose
cut-off products are Schwartz functions and hence in every `H^s` directly.  The multiplier bound is
non-vacuous in its own right (witnessed by every Schwartz `f`, and every nonzero `f ∈ H^2`) and is
the tool a *weighted / end-localized* argument (off the whole-line interface) will consume.  Every
statement here is a genuine implication over all `f`; no `.toReal`, no `∑'`-without-summability, no
degenerate/endpoint premise.  Rows 5/6 stay `reduction`.
-/

open MeasureTheory TemperedDistribution FourierTransform Function
open Laplacian LineDeriv
open scoped Real SchwartzMap ContDiff ENNReal BoundedContinuousFunction

noncomputable section

namespace SteklovLean.CatenoidSobolevMultiplierOrderGain

open SteklovLean.Elliptic SteklovLean.ModelLocalizationLeibniz
open SteklovLean.CatenoidEndLocalizedWeakHarmonic

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### A finite-sum closure for the Sobolev class -/

/-- Finite sums of `H^s` distributions are `H^s`. -/
theorem memSobolev_finset_sum {ι : Type*} {s : ℝ} (S : Finset ι) {g : ι → 𝓢'(E, F)}
    (h : ∀ i ∈ S, MemSobolev s 2 (g i)) : MemSobolev s 2 (∑ i ∈ S, g i) :=
  Finset.sum_induction g (MemSobolev s 2) (fun _ _ => MemSobolev.add)
    (memSobolev_fun_zero E F s 2) h

/-! ### The order-0 (`L²`) multiplier core -/

/-- **The order-0 (`L²`) multiplier core** — the sub-lemma `CatenoidEndInteriorEllipticRegularity`
names as the order-2 core of the Sobolev multiplier bound.  Multiplication of an `L²`-representable
tempered distribution `f` (`MemSobolev 0 2 f`) by a compactly-supported smooth cutoff `χ` is again
`L²`-representable: `MemSobolev 0 2 (χ·f)`.  As tempered distributions the product is the pointwise
`Lp` product — `smulLeftCLM χ (w:𝓢') = ((χ.toLp) • w : L²)` — because `χ` is bounded (continuous with
compact support), hence in `L^∞`, and `Lp.toTemperedDistribution_smul_eq` provides the Hölder-triple
`(∞,2,2)` identification.  Non-vacuous: every Schwartz function is `MemSobolev 0 2`. -/
theorem smulLeftCLM_memSobolev_zero {χ : E → ℂ} (hχc : HasCompactSupport χ) (hχs : ContDiff ℝ ∞ χ)
    {f : 𝓢'(E, F)} (hf : MemSobolev 0 2 f) : MemSobolev 0 2 (smulLeftCLM F χ f) := by
  obtain ⟨w, rfl⟩ := memSobolev_zero_iff.mp hf
  have hχt : χ.HasTemperateGrowth := hχc.hasTemperateGrowth hχs
  have hχmem : MemLp χ ∞ (volume : Measure E) := by
    obtain ⟨C, hC⟩ := hχs.continuous.bounded_above_of_compact_support hχc
    exact hχc.memLp_of_bound hχs.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  rw [memSobolev_zero_iff]
  exact ⟨(hχmem.toLp χ) • w, (Lp.toTemperedDistribution_smul_eq hχt hχmem w).symm⟩

/-! ### The Sobolev multiplier bound at order 2 -/

/-- **The Sobolev multiplier bound at order 2** (atom (A), order-2 core).  For a compactly-supported
smooth cutoff `χ` and *every* tempered distribution `f`, `MemSobolev 2 2 f ⇒ MemSobolev 2 2 (χ·f)`.

Proof.  Apply `Elliptic.memSobolev_of_laplacian` at base order `0` to `χ·f`: it needs `χ·f ∈ H^0`
and `Δ(χ·f) ∈ H^0`, and returns `χ·f ∈ H^{0+2} = H^2`.  Both `H^0` facts come from the order-0
multiplier core: `χ·f ∈ H^0` since `f ∈ H^2 ⊂ H^0`; and expanding `Δ(χ·f) = Σᵢ ∂_{bᵢ}∂_{bᵢ}(χ·f)`
over the standard basis, each single-direction Leibniz group
`(∂²_{bᵢ}χ)·f + 2·(∂_{bᵢ}χ)·(∂_{bᵢ}f) + χ·(∂_{bᵢ}∂_{bᵢ}f)` is a sum of cutoff products of the `H^0`
fields `f`, `∂_{bᵢ}f`, `∂_{bᵢ}∂_{bᵢ}f` (all in `H^0` because `f ∈ H^2`) by compactly-supported smooth
coefficients.  Non-vacuous: every Schwartz `f` (nonzero included) is `MemSobolev 2 2`. -/
theorem smulLeftCLM_memSobolev_two {χ : E → ℂ} (hχc : HasCompactSupport χ) (hχs : ContDiff ℝ ∞ χ)
    {f : 𝓢'(E, F)} (hf : MemSobolev 2 2 f) : MemSobolev 2 2 (smulLeftCLM F χ f) := by
  classical
  set b := stdOrthonormalBasis ℝ E with hb
  have hf0 : MemSobolev 0 2 f := hf.mono (by norm_num)
  have h0 : MemSobolev 0 2 (smulLeftCLM F χ f) := smulLeftCLM_memSobolev_zero hχc hχs hf0
  have hΔ : MemSobolev 0 2 (Δ (smulLeftCLM F χ f)) := by
    rw [laplacian_eq_sum b]
    refine memSobolev_finset_sum _ (fun i _ => ?_)
    rw [lineDerivOp_lineDerivOp_smulLeftCLM (b i) hχc hχs f]
    have hd1c : HasCompactSupport (fun x => fderiv ℝ χ x (b i)) :=
      hasCompactSupport_fderiv_dir hχc (b i)
    have hd1s : ContDiff ℝ ∞ (fun x => fderiv ℝ χ x (b i)) := contDiff_fderiv_dir hχs (b i)
    have hd2c : HasCompactSupport (fun x => fderiv ℝ (fun y => fderiv ℝ χ y (b i)) x (b i)) :=
      hasCompactSupport_fderiv_dir hd1c (b i)
    have hd2s : ContDiff ℝ ∞ (fun x => fderiv ℝ (fun y => fderiv ℝ χ y (b i)) x (b i)) :=
      contDiff_fderiv_dir hd1s (b i)
    have hf1 : MemSobolev 0 2 (∂_{b i} f) := (hf.lineDerivOp (m := b i)).mono (by norm_num)
    have hf2 : MemSobolev 0 2 (∂_{b i} (∂_{b i} f)) :=
      ((hf.lineDerivOp (m := b i)).lineDerivOp (m := b i)).mono (by norm_num)
    exact ((smulLeftCLM_memSobolev_zero hd2c hd2s hf0).add
      (MemSobolev.smul (2 : ℂ) (smulLeftCLM_memSobolev_zero hd1c hd1s hf1))).add
      (smulLeftCLM_memSobolev_zero hχc hχs hf2)
  have hmain := memSobolev_of_laplacian h0 hΔ
  rwa [add_zero] at hmain

/-! ### The harmonic order-gain climb -/

/-- **The harmonic order-gain climb** `H^s → H^{s+2}` for the cut-off of a weakly harmonic field.
For a compactly-supported smooth cutoff `χ` and a *weakly harmonic* `f` (`Δ f = 0`), if the cut-off
product `χ·f` and the strictly-lower-order harmonic-drop combination

  `(Σᵢ ∂²_{bᵢ}χ)·f + 2·Σᵢ (∂_{bᵢ}χ)·(∂_{bᵢ}f)`

both lie in `H^s`, then `χ·f ∈ H^{s+2}`.  This is `Elliptic.memSobolev_of_laplacian` fed by
`CatenoidEndLocalizedWeakHarmonic.harmonic_localized_laplacian`, which rewrites `Δ(χ·f)` as exactly
the drop combination (the `χ·Δf` term is annihilated by `Δf = 0`).  So the harmonic field's cut-off
gains its two Sobolev derivatives back from strictly lower-order data alone — the localization
mechanism, now delivered as an honest `H^s → H^{s+2}` Sobolev gain (not merely a bounded-continuous
representative).  Non-vacuous: `constDist` (`Δ = 0`, `χ·constDist` Schwartz) satisfies both premises.

LIMITATION: this is the whole-line model gain.  It does not by itself reach `s > 5/2` for a nonzero
end field: a nonzero `f` with `Δf = 0` (or any global weak ODE) is never in `L²` on the line, so the
premise `χ·f ∈ H^s` is met by `constDist` only through `χ·constDist` being Schwartz, not through a
multiplier applied to an `H^s` field (see the module header). -/
theorem harmonic_memSobolev_climb {s : ℝ} {χ : E → ℂ} (hχc : HasCompactSupport χ)
    (hχs : ContDiff ℝ ∞ χ) {f : 𝓢'(E, F)} (hf : Δ f = 0)
    (hmem : MemSobolev s 2 (smulLeftCLM F χ f))
    (hlow : MemSobolev s 2
      (smulLeftCLM F
          (fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ χ y (stdOrthonormalBasis ℝ E i)) x
            (stdOrthonormalBasis ℝ E i)) f
        + (2 : ℂ) • ∑ i, smulLeftCLM F (fun x => fderiv ℝ χ x (stdOrthonormalBasis ℝ E i))
            (∂_{stdOrthonormalBasis ℝ E i} f))) :
    MemSobolev (2 + s) 2 (smulLeftCLM F χ f) := by
  refine memSobolev_of_laplacian hmem ?_
  rw [harmonic_localized_laplacian hχc hχs hf]
  exact hlow

/-! ### The linear affine head `linDist`: a genuine harmonic mode, *not* `constDist` -/

/-- **The linear field `σ ↦ σ` as a tempered distribution** — the paper's affine head `u σ θ = σ`
(the `b₁` linear head), acting as `φ ↦ ∫ φ(x)·x`.  A genuine nonzero harmonic tempered distribution
*distinct from* `constDist`, and — like it — not in any `L²`-Sobolev space (polynomial growth).  Its
cut-off product `χ·linDist` is the Schwartz function `χ·x`, hence in every `H^s`: this is the
"not just `constDist`" non-`L²` carrier that discharges
`interior_elliptic_regularity_cutoff_jet_and_pointwise_ODE` at `a₁ = a₂ = 0`. -/
def linDist : 𝓢'(ℝ, ℂ) :=
  HasTemperateGrowth.toTemperedDistribution volume Complex.ofRealCLM.hasTemperateGrowth

/-- The coordinate function `x ↦ (x : ℂ)` has temperate growth (it is `Complex.ofRealCLM`). -/
theorem hasTemperateGrowth_ofReal : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by
  have : (fun x : ℝ => (x : ℂ)) = ⇑Complex.ofRealCLM := by funext x; rw [Complex.ofRealCLM_apply]
  rw [this]; exact Complex.ofRealCLM.hasTemperateGrowth

@[simp]
theorem linDist_apply (φ : 𝓢(ℝ, ℂ)) : linDist φ = ∫ x : ℝ, (φ : ℝ → ℂ) x • (x : ℂ) := by
  simp only [linDist, HasTemperateGrowth.toTemperedDistribution_apply, Complex.ofRealCLM_apply]

/-- **The whole-line integration-by-parts identity for the coordinate weight.**  For a Schwartz
function `u`, `∫ x·u'(x) = -∫ u`: the derivative of the Schwartz function `x·u(x)` is `u + x·u'`, whose
integral vanishes (`integral_schwartz_deriv_eq_zero`).  This is the interior mechanism behind the
harmonicity of the linear head `linDist`. -/
theorem integral_coord_smul_deriv (u : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, (x : ℂ) • deriv (u : ℝ → ℂ) x = - ∫ x : ℝ, (u : ℝ → ℂ) x := by
  have hgt : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := hasTemperateGrowth_ofReal
  set xu : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) u with hxu
  have happ : ∀ x : ℝ, (xu : ℝ → ℂ) x = (x : ℂ) • (u : ℝ → ℂ) x := fun x => by
    rw [hxu, SchwartzMap.smulLeftCLM_apply_apply hgt]
  have hderiv : ∀ x : ℝ, HasDerivAt (xu : ℝ → ℂ)
      ((u : ℝ → ℂ) x + (x : ℂ) • deriv (u : ℝ → ℂ) x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have hm := h1.mul (u.hasDerivAt x)
    have hfe : (xu : ℝ → ℂ) =ᶠ[nhds x] (fun y : ℝ => (y : ℂ) * (u : ℝ → ℂ) y) :=
      Filter.Eventually.of_forall fun y => by rw [happ y, smul_eq_mul]
    have hd := hm.congr_of_eventuallyEq hfe
    have hval : (u : ℝ → ℂ) x + (x : ℂ) • deriv (u : ℝ → ℂ) x
        = 1 * (u : ℝ → ℂ) x + (x : ℂ) * deriv (u : ℝ → ℂ) x := by
      rw [one_mul, smul_eq_mul]
    rw [hval]; exact hd
  have hint : Integrable (fun x : ℝ => (x : ℂ) • deriv (u : ℝ → ℂ) x) := by
    have hEq : (fun x : ℝ => (x : ℂ) • deriv (u : ℝ → ℂ) x)
        = (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) (SchwartzMap.derivCLM ℝ ℂ u) :
            ℝ → ℂ) := by
      funext x; rw [SchwartzMap.smulLeftCLM_apply_apply hgt, SchwartzMap.derivCLM_apply]
    rw [hEq]
    exact (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) (SchwartzMap.derivCLM ℝ ℂ u)).integrable
  have hz : ∫ x : ℝ, ((u : ℝ → ℂ) x + (x : ℂ) • deriv (u : ℝ → ℂ) x) = 0 := by
    have h0 := integral_schwartz_deriv_eq_zero xu
    rw [← h0]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hderiv x).deriv.symm)
  rw [integral_add u.integrable hint] at hz
  exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hz)

/-- **The first distributional derivative of the linear head is the constant head.**  `∂₁ linDist =
constDist`: the transpose action integrates `x·(-u') = ∫ u` by the coordinate integration-by-parts
identity `integral_coord_smul_deriv`.  (So `linDist` is the `σ`-primitive of the constant `1`.) -/
theorem lineDerivOp_linDist_eq_constDist : ∂_{(1 : ℝ)} linDist = constDist := by
  ext u
  rw [lineDerivOp_apply_apply, linDist_apply, constDist_apply]
  have key : ∀ x : ℝ, ((- ∂_{(1 : ℝ)} u : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x = - deriv (u : ℝ → ℂ) x :=
    fun x => by
      rw [neg_apply, SchwartzMap.lineDerivOp_apply,
        ((u.hasDerivAt x).hasFDerivAt.hasLineDerivAt (1 : ℝ)).lineDeriv,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  calc ∫ x : ℝ, ((- ∂_{(1 : ℝ)} u : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x • (x : ℂ)
      = ∫ x : ℝ, - ((x : ℂ) • deriv (u : ℝ → ℂ) x) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [key x]; simp only [smul_eq_mul]; ring
    _ = - ∫ x : ℝ, (x : ℂ) • deriv (u : ℝ → ℂ) x := integral_neg _
    _ = - (- ∫ x : ℝ, (u : ℝ → ℂ) x) := by rw [integral_coord_smul_deriv]
    _ = ∫ x : ℝ, (u : ℝ → ℂ) x := neg_neg _

/-- **The linear head is (weakly) harmonic**, in the constant-coefficient weak-ODE form the interior
elliptic-regularity theorem consumes: `∂₁(∂₁ linDist) = 0·∂₁ linDist + 0·linDist`.  Immediate from
`lineDerivOp_linDist_eq_constDist` and `lineDerivOp_constDist_eq_zero`. -/
theorem lineDerivOp_lineDerivOp_linDist_eq_zero :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} linDist) = (0 : ℂ) • (∂_{(1 : ℝ)} linDist) + (0 : ℂ) • linDist := by
  rw [lineDerivOp_linDist_eq_constDist, lineDerivOp_constDist_eq_zero]
  module

/-- **The cut-off of the linear head is a Schwartz distribution.**  For a compactly-supported smooth
cutoff `χ`, `χ·linDist` is the tempered distribution of the Schwartz function `x ↦ χ(x)·x` (compact
support kills the polynomial growth).  Hence `χ·linDist ∈ H^s` for every `s`. -/
theorem smulLeftCLM_linDist {χ : ℝ → ℂ} (hχc : HasCompactSupport χ) (hχs : ContDiff ℝ ∞ χ)
    (hψc : HasCompactSupport (fun x : ℝ => χ x * (x : ℂ)))
    (hψs : ContDiff ℝ ∞ (fun x : ℝ => χ x * (x : ℂ))) :
    smulLeftCLM ℂ χ linDist = ((hψc.toSchwartzMap hψs : 𝓢(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) := by
  ext φ
  rw [smulLeftCLM_apply_apply, linDist_apply, SchwartzMap.coe_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (hχc.hasTemperateGrowth hχs)]
  show (χ x • φ x) • (x : ℂ) = φ x • (χ x * (x : ℂ))
  simp only [smul_eq_mul]; ring

/-- **"Not just `constDist`": the linear affine head discharges the interior elliptic-regularity
theorem.**  The nonzero non-`L²` harmonic distribution `linDist` (the paper's `σ`-head, distinct from
`constDist`) with a genuine `ContDiffBump` cutoff meets *every* hypothesis of
`CatenoidEndInteriorEllipticRegularity.interior_elliptic_regularity_cutoff_jet_and_pointwise_ODE` at
`s = 4`, `a₁ = a₂ = 0`: global weak harmonicity `∂₁∂₁ linDist = 0`, and `χ·linDist = χ·x` Schwartz,
hence `MemSobolev 4 2`.  The assembly fires, producing a nonempty interior `U`, a classical `C²` jet
`HasDerivAt g (g₁ x) x`, `HasDerivAt g₁ (g₂ x) x`, and the pointwise flat Laplace equation `g₂ x = 0`
on `U`.  So the interior statement is non-vacuous on a *second* genuine affine-head carrier. -/
theorem interior_elliptic_regularity_cutoff_witness_linearHead :
    ∃ (χ : ℝ → ℂ) (U : Set ℝ) (g g₁ g₂ : ℝ →ᵇ ℂ),
      U.Nonempty ∧ IsOpen U ∧ Set.EqOn χ 1 U ∧
      (∀ x, HasDerivAt (g : ℝ → ℂ) (g₁ x) x) ∧
      (∀ x, HasDerivAt (g₁ : ℝ → ℂ) (g₂ x) x) ∧
      (∀ x ∈ U, (g₂ : ℝ → ℂ) x = 0) := by
  let bump : ContDiffBump (0 : ℝ) := default
  set χ : ℝ → ℂ := fun x => ((bump x : ℝ) : ℂ) with hχ
  have hχc : HasCompactSupport χ :=
    bump.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have hχs : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp bump.contDiff
  set U : Set ℝ := Metric.ball (0 : ℝ) bump.rIn with hUdef
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hUne : U.Nonempty := ⟨0, Metric.mem_ball_self bump.rIn_pos⟩
  have hone : Set.EqOn χ 1 U := by
    intro x hx
    have : bump x = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp [hχ, this]
  have hψc : HasCompactSupport (fun x : ℝ => χ x * (x : ℂ)) := hχc.mul_right
  have hψs : ContDiff ℝ ∞ (fun x : ℝ => χ x * (x : ℂ)) :=
    hχs.mul Complex.ofRealCLM.contDiff
  have hmem : MemSobolev 4 2 (smulLeftCLM ℂ χ linDist) := by
    rw [smulLeftCLM_linDist hχc hχs hψc hψs]; exact SchwartzMap.memSobolev _
  obtain ⟨g, g₁, g₂, _hg, _hg₁, _hg₂, hd1, hd2, hpt⟩ :=
    SteklovLean.CatenoidEndInteriorEllipticRegularity.interior_elliptic_regularity_cutoff_jet_and_pointwise_ODE
      (s := 4) (by norm_num) (by norm_num) hχc hχs hUopen hone
      lineDerivOp_lineDerivOp_linDist_eq_zero hmem
  refine ⟨χ, U, g, g₁, g₂, hUne, hUopen, hone, hd1, hd2, ?_⟩
  intro x hx
  have := hpt x hx
  simpa using this

/-! ### Non-vacuity of the multiplier bound -/

/-- **The order-2 multiplier bound is non-vacuous.**  For every Schwartz function `u` (in particular
every *nonzero* one) and every compactly-supported smooth cutoff `χ`, the base hypothesis
`MemSobolev 2 2 (u:𝓢')` holds, so `smulLeftCLM_memSobolev_two` fires: `MemSobolev 2 2 (χ·u)`.  So the
multiplier bound has a non-degenerate carrier class — the (nonzero) Schwartz distributions in `H^2` —
not an endpoint or the zero field. -/
theorem smulLeftCLM_memSobolev_two_witness {χ : E → ℂ} (hχc : HasCompactSupport χ)
    (hχs : ContDiff ℝ ∞ χ) (u : 𝓢(E, F)) :
    MemSobolev 2 2 (smulLeftCLM F χ (u : 𝓢'(E, F))) :=
  smulLeftCLM_memSobolev_two hχc hχs u.memSobolev

end SteklovLean.CatenoidSobolevMultiplierOrderGain

end

section AxiomCheck
open SteklovLean.CatenoidSobolevMultiplierOrderGain

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.memSobolev_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.memSobolev_finset_sum

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.smulLeftCLM_memSobolev_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.smulLeftCLM_memSobolev_zero

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.smulLeftCLM_memSobolev_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.smulLeftCLM_memSobolev_two

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.harmonic_memSobolev_climb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.harmonic_memSobolev_climb

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.smulLeftCLM_memSobolev_two_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.smulLeftCLM_memSobolev_two_witness

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.hasTemperateGrowth_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.hasTemperateGrowth_ofReal

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.linDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.linDist

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.linDist_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.linDist_apply

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.integral_coord_smul_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.integral_coord_smul_deriv

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.lineDerivOp_linDist_eq_constDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.lineDerivOp_linDist_eq_constDist

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.lineDerivOp_lineDerivOp_linDist_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.lineDerivOp_lineDerivOp_linDist_eq_zero

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.smulLeftCLM_linDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.smulLeftCLM_linDist

/-- info: 'SteklovLean.CatenoidSobolevMultiplierOrderGain.interior_elliptic_regularity_cutoff_witness_linearHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidSobolevMultiplierOrderGain.interior_elliptic_regularity_cutoff_witness_linearHead

end AxiomCheck
