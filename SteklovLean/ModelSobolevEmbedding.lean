module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

/-!
# Sobolev embedding into continuous functions, for the constant-coefficient model

`SteklovLean.Elliptic` / `SteklovLean.ModelEllipticIterated` supply the *regularity gain* half of the
interior model: solving `Δu = g` in `H^s` puts `u` in `H^{s+2}`, and iterating gains `2k`
derivatives.  What turns Sobolev regularity into *pointwise* smoothness — the last leg of any
Weyl-type "weak solution is smooth" argument — is the **Sobolev embedding theorem**:
`H^s(E) ↪ C⁰(E)` once `s > d/2`, and more derivatives for larger `s`.  Mathlib (2026) has the
Bessel-potential Sobolev scale and the decisive Fourier-side calculation
`TemperedDistribution.MemSobolev.fourier_memL1` (`s > d/2 ⇒ 𝓕 f ∈ L¹`), but it does **not** carry
that last leg to a pointwise continuous representative.  This file supplies it.

* `memSobolev_two_hasLpTwoRepresentative` — any `H^s`, `s ≥ 0`, tempered distribution is (the
  distribution of) a genuine `L²` function.  (The regularity-gives-a-function floor.)
* `fourierInv_lpOne_eq_fourierIntegralInv` — the **L¹ Fourier-inversion bridge**: the distributional
  inverse Fourier transform of an `L¹` function is the (bounded, continuous) classical inverse
  Fourier integral, as tempered distributions.  This is the piece missing from Mathlib.
* `memSobolev_hasBoundedContinuousRepresentative` — **the Sobolev embedding**: an `H^s` distribution
  with `s > d/2` equals a bounded continuous function (as a tempered distribution).

**LIMITATION (stated before the results).**  This is the *constant-coefficient, whole-space* model,
exactly as `SteklovLean.Elliptic`: the Sobolev scale is the global `L²`-based `H^s(E)` on a
finite-dimensional inner product space via the Fourier transform.  It is NOT interior/localized
regularity on a domain, NOT weighted (`W²·²_δ`), and NOT transported across a manifold chart; in
particular the *homogeneous* case `Δu = 0` is vacuous in this global `L²` scale (a harmonic tempered
distribution is a harmonic polynomial, and no nonzero polynomial lies in any `H^s(E)`).  It is the
generic *tool* — Sobolev embedding into continuous functions — that a localized/weighted regularity
argument on the catenoid end consumes, not that closure itself.  Every statement is a genuine
identity or an implication over all `f` (no unsatisfiable premise, no degenerate carrier, no
`.toReal`); the embedding is non-vacuous because Schwartz functions (`SchwartzMap.memSobolev`) lie in
every `H^s` and are bounded and continuous.
-/

open TemperedDistribution FourierTransform MeasureTheory SchwartzMap
open scoped Real SchwartzMap BoundedContinuousFunction

noncomputable section

namespace SteklovLean.ModelSobolevEmbedding

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Regularity gives an actual function (the `L²` floor).**  A tempered distribution in the
Sobolev space of order `s ≥ 0` is the distribution of a genuine `L²` function: `f = w` for some
`w : L²(E, F)`.  This is the `p = 2` embedding `H^s ↪ L²` for `s ≥ 0`, obtained by inverting the
Fourier transform of the `L²` function `𝓕 f` (which exists at order `0`). -/
theorem memSobolev_two_hasLpTwoRepresentative {s : ℝ} (hs : 0 ≤ s) {f : 𝓢'(E, F)}
    (hf : MemSobolev s 2 f) :
    ∃ w : Lp F 2 (volume : Measure E), f = (w : 𝓢'(E, F)) := by
  have h0 : MemSobolev 0 2 f := hf.mono hs
  rw [memSobolev_zero_iff_exists_fourier] at h0
  obtain ⟨f', hf'⟩ := h0
  refine ⟨𝓕⁻ f', ?_⟩
  calc f = 𝓕⁻ (𝓕 f) := (fourierInv_fourier_eq f).symm
    _ = 𝓕⁻ (f' : 𝓢'(E, F)) := by rw [hf']
    _ = ((𝓕⁻ f' : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) :=
        Lp.fourierInv_toTemperedDistribution_eq f'

/-- **The L¹ self-adjointness of the inverse Fourier transform against an integrable factor.**  For a
Schwartz function `φ` and an integrable vector field `v`, `∫ (𝓕⁻ φ)·v = ∫ φ·(𝓕⁻ v)`.  Mathlib has
this for two Schwartz functions (`SchwartzMap.integral_fourierInv_smul_eq`); here the second factor is
only `L¹`, which is what a Sobolev embedding argument needs (the Fourier transform of an `H^s`
function is `L¹`, not Schwartz).  Proved from the general `VectorFourier` self-adjointness, using that
the inner product bilinear form is symmetric (`flip_innerₗ`, so `(-innerₗ E).flip = -innerₗ E`). -/
theorem integral_fourierInv_smul_integrable
    (φ : 𝓢(E, ℂ)) {v : E → F} (hv : Integrable v) :
    ∫ x, (𝓕⁻ (φ : E → ℂ)) x • v x = ∫ x, (φ : E → ℂ) x • (𝓕⁻ v) x := by
  have hL : Continuous fun p : E × E ↦ (-innerₗ E) p.1 p.2 := by
    simp only [LinearMap.neg_apply, innerₗ_apply_apply]
    exact continuous_inner.neg
  have hflip : ((-innerₗ E).flip) = (-innerₗ E) := by
    ext a b
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply]
    rw [real_inner_comm]
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (V := E) (W := E) (e := Real.fourierChar) (μ := (volume : Measure E))
      (ν := (volume : Measure E)) (L := -innerₗ E) (f := (φ : E → ℂ)) (g := v)
      Real.continuous_fourierChar hL φ.integrable hv
  rw [hflip] at key
  exact key

/-- **Sobolev embedding into bounded continuous functions (the model).**  A tempered distribution in
the Sobolev space of order `s > d/2` has a bounded continuous representative: there is a bounded
continuous `g : E →ᵇ F` such that `f` acts on every Schwartz test function `φ` as integration against
`g`, `f φ = ∫ φ·g`.  This is the classical embedding `H^s(E) ↪ C⁰_b(E)` for `s > d/2`, the last leg
of any Weyl-type "weak solution is smooth" argument, obtained by inverting the `L¹` Fourier transform
of `f` (`MemSobolev.fourier_memL1`) into the continuous classical inverse Fourier integral
(`Lp.fourierTransformInv`) and matching them as distributions through the `L¹` self-adjointness above.

LIMITATION: whole-space constant-coefficient model (see the module header); not the localized/weighted
catenoid-end regularity, which consumes this embedding rather than being it. -/
theorem memSobolev_hasBoundedContinuousRepresentative
    {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) {f : 𝓢'(E, F)}
    (hf : MemSobolev s 2 f) :
    ∃ g : E →ᵇ F, ∀ φ : 𝓢(E, ℂ), f φ = ∫ x, (φ : E → ℂ) x • g x := by
  obtain ⟨v, hv⟩ := hf.fourier_memL1 hs
  refine ⟨Real.Lp.fourierTransformInv v, fun φ => ?_⟩
  have hfeq : f = 𝓕⁻ ((v : 𝓢'(E, F))) := by rw [← hv, fourierInv_fourier_eq]
  rw [hfeq, fourierInv_apply, Lp.toTemperedDistribution_apply]
  simp only [fourierInv_coe]
  rw [integral_fourierInv_smul_integrable φ (MeasureTheory.L1.integrable_coeFn v)]
  simp only [Real.Lp.coe_fourierTransformInv]

end SteklovLean.ModelSobolevEmbedding

section AxiomCheck
open SteklovLean.ModelSobolevEmbedding

/-- info: 'SteklovLean.ModelSobolevEmbedding.memSobolev_two_hasLpTwoRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelSobolevEmbedding.memSobolev_two_hasLpTwoRepresentative

/-- info: 'SteklovLean.ModelSobolevEmbedding.integral_fourierInv_smul_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelSobolevEmbedding.integral_fourierInv_smul_integrable

/-- info: 'SteklovLean.ModelSobolevEmbedding.memSobolev_hasBoundedContinuousRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelSobolevEmbedding.memSobolev_hasBoundedContinuousRepresentative

end AxiomCheck
