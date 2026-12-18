module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Elliptic
public import SteklovLean.ModelSobolevEmbedding
public import SteklovLean.ModelLocalizationLeibniz

@[expose] public section

/-!
# The localized weak-⇒-`C²` bootstrap, for the constant-coefficient model

Three prior waves landed the three primitives an interior/localized elliptic-regularity argument on a
cylinder end needs, each in isolation:

* `SteklovLean.Elliptic.memSobolev_of_laplacian` — the **regularity gain**
  `u, Δu ∈ H^s ⇒ u ∈ H^{s+2}` (solving `Δu = g` recovers the two derivatives the Laplacian costs);
* `SteklovLean.ModelSobolevEmbedding.memSobolev_hasBoundedContinuousRepresentative` — the **Sobolev
  embedding** `H^s ↪ C⁰_b` for `s > d/2` (a Sobolev distribution has a bounded continuous
  representative);
* `SteklovLean.ModelLocalizationLeibniz.laplacian_smulLeftCLM` — the **distributional Leibniz rule**
  `Δ(χ·f) = (Δχ)·f + 2 ∇χ·∇f + χ·Δf` for a compactly-supported smooth cutoff `χ`.

This file performs the **assembly** — piece (1) of the residual named in
`docs/agent-reports/catenoid-end-localized-elliptic-regularity.md`: it chains the three primitives
into an honest localized bootstrap on the *model* (unweighted, whole-space) cylinder end.  Concretely,
if the cut-off product `χ·f` and its (Leibniz-expanded) Laplacian both lie in `H^s`, then `χ·f`
gains two Sobolev derivatives and embeds into a bounded continuous representative; and along a single
direction its first and second distributional derivatives likewise have bounded continuous
representatives once `s > d/2`, which is the `C²`-regularity content of the bootstrap.

* `memSobolev_laplacian_hasBoundedContinuousRepresentative` — the **core assembly**:
  `f, Δf ∈ H^s`, `d/2 < s+2` ⇒ `f` has a bounded continuous representative (regularity gain then
  embed).
* `laplacianSmulLeftCLM_hasBoundedContinuousRepresentative` — the **localized** form: with
  `Δ(χ·f)` written through the Leibniz rule as `(Δχ)·f + 2 ∇χ·∇f + χ·Δf`, if that Leibniz
  combination is in `H^s` then `χ·f` has a bounded continuous representative.  (For a harmonic `f`,
  `χ·Δf = 0`, so the Laplacian of the cutoff product is governed entirely by the strictly
  lower-order data `f, ∇f` against the compactly-supported `∇χ, Δχ` — this is the localization
  mechanism.)
* `smulLeftCLM_secondOrder_hasBoundedContinuousRepresentative` — the **`C²` bootstrap**: for
  `d/2 < s`, the cut-off product together with its first and second distributional derivatives
  `∂_{m}(χ·f)`, `∂_{m}∂_{m}(χ·f)` in a fixed direction `m` all have bounded continuous
  representatives.
* `memSobolev_and_laplacian_of_schwartz`, `smulLeftCLM_toTemperedDistribution` — **non-vacuity**:
  the hypotheses are satisfied by every Schwartz function, and the cut-off product of a Schwartz
  function is again a (Schwartz) distribution in every `H^s`.

**LIMITATION (stated before the results).**  This is the *whole-space, constant-coefficient* model,
exactly as `SteklovLean.Elliptic` / `SteklovLean.ModelSobolevEmbedding`: the Sobolev scale is the
global `L²`-based `H^s(E)`.  It is NOT weighted (the catenoid end uses `e^{(2δ+2)σ}`, `δ ∈ (−3,−2)`)
and NOT transported across the conformal cylinder chart onto `ℝ × S¹`.  It also delivers *continuous
representatives of the distributional derivatives* (the `C²`-regularity content), not the classical
joint continuity `HasDerivAt`-family that
`SteklovLean.CatenoidWeakHarmonicModeCompleteness.isSeparatedHarmonic_toAngularField` consumes:
bridging a continuous representative of a distributional derivative to a classical derivative, the
weighted scale, and the chart transport are the surviving residual for rows 5/6.  Every statement is
a genuine implication or identity over all `f` (no unsatisfiable premise, no degenerate carrier, no
`.toReal`); non-vacuity is witnessed by the Schwartz lemmas below and by the nonzero cutoff bump
`SteklovLean.ModelLocalizationLeibniz.exists_cutoff_witness`.
-/

open TemperedDistribution FourierTransform MeasureTheory
open Laplacian LineDeriv
open scoped Real SchwartzMap ContDiff BoundedContinuousFunction

noncomputable section

namespace SteklovLean.ModelLocalizedBootstrap

open SteklovLean.Elliptic SteklovLean.ModelSobolevEmbedding SteklovLean.ModelLocalizationLeibniz

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### The core assembly: regularity gain, then Sobolev embedding -/

/-- **The core weak-⇒-`C⁰` bootstrap (model).**  If a tempered distribution `f` and its Laplacian
`Δf` both lie in the Sobolev space of order `s`, and `d/2 < s + 2`, then `f` has a bounded
continuous representative: there is `g : E →ᵇ F` with `f φ = ∫ φ·g` for every Schwartz test `φ`.

This is the composition of the elliptic regularity gain
`SteklovLean.Elliptic.memSobolev_of_laplacian` (`f, Δf ∈ H^s ⇒ f ∈ H^{s+2}`) with the Sobolev
embedding `SteklovLean.ModelSobolevEmbedding.memSobolev_hasBoundedContinuousRepresentative`
(`H^{s+2} ↪ C⁰_b` once `d < 2(s+2)`) — the "weak solution with `H^s` Laplacian is continuous" leg.

LIMITATION: whole-space constant-coefficient model (see the module header). -/
theorem memSobolev_laplacian_hasBoundedContinuousRepresentative
    {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * (2 + s))
    {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) (hΔ : MemSobolev s 2 (Δ f)) :
    ∃ g : E →ᵇ F, ∀ φ : 𝓢(E, ℂ), f φ = ∫ x, (φ : E → ℂ) x • g x :=
  memSobolev_hasBoundedContinuousRepresentative hs (memSobolev_of_laplacian hf hΔ)

/-! ### The localized form: `Δ(χ·f)` expanded through the Leibniz rule -/

/-- **The localized weak-⇒-`C⁰` bootstrap (model).**  Let `χ` be a compactly-supported smooth
cutoff.  If the cut-off product `χ·f` lies in `H^s`, and its Laplacian — written through the
distributional Leibniz rule as the combination

  `(Σᵢ ∂²_{bᵢ}χ)·f + 2·Σᵢ (∂_{bᵢ}χ)·(∂_{bᵢ}f) + χ·Δf`

over the standard orthonormal basis `b` — also lies in `H^s`, then `χ·f` has a bounded continuous
representative (`d/2 < s + 2`).  This is `memSobolev_laplacian_hasBoundedContinuousRepresentative`
applied to the distribution `χ·f`, with `Δ(χ·f)` rewritten by
`SteklovLean.ModelLocalizationLeibniz.laplacian_smulLeftCLM`.

For a harmonic `f` (`Δf = 0`) the term `χ·Δf` vanishes, so the localized Laplacian is governed
entirely by the strictly lower-order data `f, ∇f` against the *compactly-supported* derivatives of
`χ`: this is exactly the localization step that makes the whole-space model non-vacuous on the
cylinder end.

LIMITATION: whole-space constant-coefficient model (see the module header). -/
theorem laplacianSmulLeftCLM_hasBoundedContinuousRepresentative
    {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * (2 + s))
    {χ : E → ℂ} (hχc : HasCompactSupport χ) (hχs : ContDiff ℝ ∞ χ)
    {f : 𝓢'(E, F)}
    (hf : MemSobolev s 2 (smulLeftCLM F χ f))
    (hΔ : MemSobolev s 2
      (smulLeftCLM F
          (fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ χ y (stdOrthonormalBasis ℝ E i)) x
            (stdOrthonormalBasis ℝ E i)) f
        + (2 : ℂ) • ∑ i, smulLeftCLM F (fun x => fderiv ℝ χ x (stdOrthonormalBasis ℝ E i))
            (∂_{stdOrthonormalBasis ℝ E i} f)
        + smulLeftCLM F χ (Δ f))) :
    ∃ g : E →ᵇ F, ∀ φ : 𝓢(E, ℂ),
      (smulLeftCLM F χ f) φ = ∫ x, (φ : E → ℂ) x • g x :=
  memSobolev_laplacian_hasBoundedContinuousRepresentative hs hf
    (by rw [laplacian_smulLeftCLM hχc hχs]; exact hΔ)

/-! ### The `C²` bootstrap: continuous representatives up to second order -/

/-- **The localized `C²` bootstrap (model).**  Let `χ` be a compactly-supported smooth cutoff, `m` a
direction, and suppose the cut-off product `χ·f` and its Laplacian `Δ(χ·f)` both lie in `H^s` with
`d/2 < s`.  Then the elliptic regularity gain puts `χ·f` in `H^{s+2}`, and the Sobolev embedding
gives bounded continuous representatives of

* `χ·f`             (order `s+2`, so `d/2 < s+2`);
* `∂_{m}(χ·f)`       (order `s+1`, so `d/2 < s+1`);
* `∂_{m}∂_{m}(χ·f)`  (order `s`,   so `d/2 < s`, the sharp threshold assumed).

So the cut-off weak solution has continuous representatives through its second distributional
derivative in the direction `m` — the `C²`-regularity content of the bootstrap.  Ranging `m` over the
orthonormal basis gives the full second-order jet.

LIMITATION: this yields continuous representatives of the *distributional* derivatives, not the
classical `HasDerivAt` joint continuity that the forward projection
`SteklovLean.CatenoidWeakHarmonicModeCompleteness.isSeparatedHarmonic_toAngularField` consumes; the
classical-derivative bridge, the weighted `W²·²_δ` scale, and the conformal-chart transport remain
the residual (see the module header). -/
theorem smulLeftCLM_secondOrder_hasBoundedContinuousRepresentative
    {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    {χ : E → ℂ} (_hχc : HasCompactSupport χ) (_hχs : ContDiff ℝ ∞ χ)
    {f : 𝓢'(E, F)}
    (hf : MemSobolev s 2 (smulLeftCLM F χ f))
    (hΔ : MemSobolev s 2 (Δ (smulLeftCLM F χ f))) (m : E) :
    (∃ g : E →ᵇ F, ∀ φ : 𝓢(E, ℂ),
        (smulLeftCLM F χ f) φ = ∫ x, (φ : E → ℂ) x • g x) ∧
      (∃ g : E →ᵇ F, ∀ φ : 𝓢(E, ℂ),
        (∂_{m} (smulLeftCLM F χ f)) φ = ∫ x, (φ : E → ℂ) x • g x) ∧
      (∃ g : E →ᵇ F, ∀ φ : 𝓢(E, ℂ),
        (∂_{m} (∂_{m} (smulLeftCLM F χ f))) φ = ∫ x, (φ : E → ℂ) x • g x) := by
  have hreg : MemSobolev (2 + s) 2 (smulLeftCLM F χ f) := memSobolev_of_laplacian hf hΔ
  refine ⟨?_, ?_, ?_⟩
  · exact memSobolev_hasBoundedContinuousRepresentative (by linarith) hreg
  · exact memSobolev_hasBoundedContinuousRepresentative (by linarith) (hreg.lineDerivOp (m := m))
  · exact memSobolev_hasBoundedContinuousRepresentative (by linarith)
      ((hreg.lineDerivOp (m := m)).lineDerivOp (m := m))

/-! ### Non-vacuity: the hypotheses are satisfied by every Schwartz function -/

/-- **Non-vacuity of the Sobolev hypotheses.**  Every Schwartz function `u`, viewed as a tempered
distribution, satisfies both hypotheses of the core bootstrap at *every* order `s`: `u ∈ H^s` and
`Δu ∈ H^s`.  So the premise class of `memSobolev_laplacian_hasBoundedContinuousRepresentative` is the
(non-degenerate, infinite-dimensional) class of Schwartz distributions, not an endpoint. -/
theorem memSobolev_and_laplacian_of_schwartz (u : 𝓢(E, F)) (s : ℝ) :
    MemSobolev s 2 (u : 𝓢'(E, F)) ∧ MemSobolev s 2 (Δ (u : 𝓢'(E, F))) := by
  refine ⟨u.memSobolev, ?_⟩
  have h := (u.memSobolev (s := s + 2)).laplacian
  rwa [show s + 2 - 2 = s from by ring] at h

omit [CompleteSpace F] in
/-- **The cut-off product of a Schwartz function is a Schwartz distribution.**  For a temperate-growth
multiplier `χ` and a Schwartz function `u`, the distributional product `χ·(u : 𝓢')` is the
distribution of the Schwartz function `χ·u`.  Hence, with a compactly-supported smooth cutoff `χ`,
the hypotheses of the localized bootstraps are met by `f := (u : 𝓢')` (the cut-off product is a
Schwartz distribution, so it and its Laplacian lie in every `H^s`) — the localized statements are
non-vacuous. -/
theorem smulLeftCLM_toTemperedDistribution {χ : E → ℂ} (hχ : χ.HasTemperateGrowth) (u : 𝓢(E, F)) :
    smulLeftCLM F χ (u : 𝓢'(E, F)) = ((SchwartzMap.smulLeftCLM F χ u : 𝓢(E, F)) : 𝓢'(E, F)) := by
  ext φ
  rw [smulLeftCLM_apply_apply, SchwartzMap.coe_apply, SchwartzMap.coe_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp only [SchwartzMap.smulLeftCLM_apply_apply hχ]
  rw [smul_assoc]
  exact smul_comm (χ x) (φ x) (u x)

end SteklovLean.ModelLocalizedBootstrap

section AxiomCheck
open SteklovLean.ModelLocalizedBootstrap

/-- info: 'SteklovLean.ModelLocalizedBootstrap.memSobolev_laplacian_hasBoundedContinuousRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizedBootstrap.memSobolev_laplacian_hasBoundedContinuousRepresentative

/-- info: 'SteklovLean.ModelLocalizedBootstrap.laplacianSmulLeftCLM_hasBoundedContinuousRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizedBootstrap.laplacianSmulLeftCLM_hasBoundedContinuousRepresentative

/-- info: 'SteklovLean.ModelLocalizedBootstrap.smulLeftCLM_secondOrder_hasBoundedContinuousRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizedBootstrap.smulLeftCLM_secondOrder_hasBoundedContinuousRepresentative

/-- info: 'SteklovLean.ModelLocalizedBootstrap.memSobolev_and_laplacian_of_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizedBootstrap.memSobolev_and_laplacian_of_schwartz

/-- info: 'SteklovLean.ModelLocalizedBootstrap.smulLeftCLM_toTemperedDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizedBootstrap.smulLeftCLM_toTemperedDistribution

end AxiomCheck
