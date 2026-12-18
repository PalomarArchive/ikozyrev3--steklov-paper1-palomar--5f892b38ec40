module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ModelLocalizedBootstrap

@[expose] public section

/-!
# The harmonic-drop localization: the cut-off of a weakly harmonic distribution is governed by
strictly lower-order data — with a genuine nonzero harmonic witness (the affine head `b₀`)

`SteklovLean.ModelLocalizedBootstrap` chains the three model primitives (elliptic regularity gain,
Sobolev embedding, distributional Leibniz rule) into a localized weak-⇒-`C²` bootstrap on the
whole-space model, but its header only *describes in prose* the decisive specialization: "for a
harmonic `f` (`Δf = 0`) the term `χ·Δf` vanishes, so the localized Laplacian is governed entirely by
the strictly lower-order data `f, ∇f` against the compactly-supported `∇χ, Δχ` — this is the
localization mechanism that makes the whole-space model non-vacuous on the cylinder end."  It never
states that specialization as a theorem, and — crucially — it never exhibits a *nonzero* harmonic
tempered distribution witnessing it (a harmonic distribution in the `L²`-Sobolev scale is `0`, which
is exactly the vacuity obstruction the whole localization program exists to sidestep).

This module lands both:

* `harmonic_localized_laplacian` — **the harmonic-drop identity**: for `Δf = 0` and a
  compactly-supported smooth cutoff `χ`, the distributional Laplacian of the cut-off product is the
  strictly lower-order Leibniz data with the `χ·Δf` term *dropped*:
  `Δ(χ·f) = (Σᵢ ∂²_{bᵢ}χ)·f + 2·Σᵢ (∂_{bᵢ}χ)·(∂_{bᵢ}f)`.
* `harmonic_localized_secondOrder_hasBoundedContinuousRepresentative` — **the harmonic localized
  `C²` bootstrap**: consequently, for a weakly harmonic `f`, the full `C²` bootstrap of the cut-off
  product needs *only* the cut-off product `χ·f` and this strictly lower-order combination to lie in
  `H^s` (`d/2 < s`) — no control of `Δ(χ·f)` itself is assumed.  This is the exact form the catenoid
  end argument uses: on the end the field is weakly harmonic, so its cut-off is bootstrapped by the
  lower-order data alone.

**The nonzero harmonic witness (the affine head `b₀`).**  The constant field `1`, as a tempered
distribution `constDist`, is genuinely harmonic (`laplacian_constDist_eq_zero : Δ constDist = 0`) and
is the constant functional `φ ↦ ∫ φ` — manifestly **not** the zero distribution.  It is precisely the
`b₀` head mode of the paper's affine head field `u σ θ = σ` (the constant angular mode `n = 0`).  So
the harmonicity hypothesis `Δf = 0` of the two theorems above is satisfied non-vacuously by a
non-degenerate carrier, not only by `f = 0`.  The harmonicity is derived from the whole-line
fundamental theorem of calculus (`integral_schwartz_deriv_eq_zero : ∫ deriv u = 0` for Schwartz `u`)
through the distributional derivative's transpose action; this is the *interior* mechanism that the
`L²`-scale vacuity theorem cannot see.

**LIMITATION (stated before the results).**  This is the *whole-space, constant-coefficient* model,
exactly as `SteklovLean.ModelLocalizedBootstrap` / `SteklovLean.Elliptic`.  It supplies the harmonic
specialization of the localized bootstrap and a nonzero harmonic witness; it does NOT by itself close
rows 5/6.  What remains is the *localization-to-global glue*: recovering the field `f` itself (not the
cut-off product `χ·f`) on the region `{χ = 1}` and patching across a cover — i.e. identifying the
continuous representative of `χ·f` with that of `f` where `χ ≡ 1`, so that the classical `C²`-jet of
`ConjugateCylinderMemSobolevEmbedding` and the pointwise ODE conversion of
`CatenoidEndWeakLaplaceConversion` apply to `f`.  That glue, the weighted scale, and the conformal
chart transport are the surviving residual, so rows 5/6 stay `reduction`.  Every statement below is a
genuine identity/implication over all `f` (no unsatisfiable premise, no `.toReal`, no
`∑'`-without-summability); the harmonicity premise is met non-vacuously by `constDist`.
-/

open TemperedDistribution FourierTransform MeasureTheory Function
open Laplacian LineDeriv
open scoped Real SchwartzMap ContDiff BoundedContinuousFunction

noncomputable section

namespace SteklovLean.CatenoidEndLocalizedWeakHarmonic

open SteklovLean.Elliptic SteklovLean.ModelSobolevEmbedding SteklovLean.ModelLocalizationLeibniz
open SteklovLean.ModelLocalizedBootstrap

/-! ## The harmonic-drop identity and the harmonic localized `C²` bootstrap (general model) -/

section General

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- **The harmonic-drop localization identity.**  For a compactly-supported smooth cutoff `χ` and a
*weakly harmonic* tempered distribution `f` (`Δ f = 0`), the distributional Laplacian of the cut-off
product is the strictly lower-order Leibniz data, with the `χ·Δf` term dropped:

  `Δ(χ·f) = (Σᵢ ∂²_{bᵢ}χ)·f + 2·Σᵢ (∂_{bᵢ}χ)·(∂_{bᵢ}f)`

over the standard orthonormal basis `b`.  This is
`SteklovLean.ModelLocalizationLeibniz.laplacian_smulLeftCLM` with the last summand annihilated by
`Δ f = 0` (`map_zero` of the multiplier `smulLeftCLM F χ`).  It is the theorem the
`ModelLocalizedBootstrap` header only describes in prose: the Laplacian of the cut-off of a harmonic
field is governed entirely by `f, ∇f` against the compactly-supported `∇χ, Δχ`.

Non-vacuous: the premise `Δ f = 0` is satisfied by the nonzero constant harmonic distribution
`constDist` (`laplacian_constDist_eq_zero`), and `χ` by the nonzero bump
`ModelLocalizationLeibniz.exists_cutoff_witness`. -/
theorem harmonic_localized_laplacian {χ : E → ℂ} (hχc : HasCompactSupport χ)
    (hχs : ContDiff ℝ ∞ χ) {f : 𝓢'(E, F)} (hf : Δ f = 0) :
    Δ (smulLeftCLM F χ f)
      = smulLeftCLM F
          (fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ χ y (stdOrthonormalBasis ℝ E i)) x
            (stdOrthonormalBasis ℝ E i)) f
        + (2 : ℂ) • ∑ i, smulLeftCLM F (fun x => fderiv ℝ χ x (stdOrthonormalBasis ℝ E i))
            (∂_{stdOrthonormalBasis ℝ E i} f) := by
  rw [laplacian_smulLeftCLM hχc hχs f, hf, map_zero, add_zero]

/-- **The harmonic localized `C²` bootstrap (model).**  For a weakly harmonic `f` (`Δ f = 0`), a
compactly-supported smooth cutoff `χ`, and `d/2 < s`, if the cut-off product `χ·f` **and** the
strictly lower-order Leibniz combination

  `(Σᵢ ∂²_{bᵢ}χ)·f + 2·Σᵢ (∂_{bᵢ}χ)·(∂_{bᵢ}f)`

both lie in `H^s`, then `χ·f`, `∂_{m}(χ·f)`, and `∂_{m}∂_{m}(χ·f)` all have bounded continuous
representatives — the `C²`-regularity content, in the direction `m`.

This is the harmonic specialization of
`ModelLocalizedBootstrap.smulLeftCLM_secondOrder_hasBoundedContinuousRepresentative`: because
`Δ f = 0`, the Laplacian `Δ(χ·f)` **is** the lower-order combination (`harmonic_localized_laplacian`),
so the bootstrap's `H^s` hypothesis on `Δ(χ·f)` is discharged by the assumed control of `f, ∇f`
against the compactly-supported derivatives of `χ` — no direct control of `Δ(χ·f)` is needed.  This
is exactly why the whole-space model is non-vacuous on the cylinder end: the end field is weakly
harmonic, so its cut-off is bootstrapped by strictly lower-order data alone.

LIMITATION: whole-space constant-coefficient model; delivers continuous representatives of the
*distributional* derivatives, not the classical `HasDerivAt` jet, and only for the cut-off product
`χ·f` (the localization-to-global glue recovering `f` on `{χ = 1}` is the residual; see header). -/
theorem harmonic_localized_secondOrder_hasBoundedContinuousRepresentative
    {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    {χ : E → ℂ} (hχc : HasCompactSupport χ) (hχs : ContDiff ℝ ∞ χ)
    {f : 𝓢'(E, F)} (hf : Δ f = 0)
    (hmem : MemSobolev s 2 (smulLeftCLM F χ f))
    (hlow : MemSobolev s 2
      (smulLeftCLM F
          (fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ χ y (stdOrthonormalBasis ℝ E i)) x
            (stdOrthonormalBasis ℝ E i)) f
        + (2 : ℂ) • ∑ i, smulLeftCLM F (fun x => fderiv ℝ χ x (stdOrthonormalBasis ℝ E i))
            (∂_{stdOrthonormalBasis ℝ E i} f)))
    (m : E) :
    (∃ g : E →ᵇ F, ∀ φ : 𝓢(E, ℂ),
        (smulLeftCLM F χ f) φ = ∫ x, (φ : E → ℂ) x • g x) ∧
      (∃ g : E →ᵇ F, ∀ φ : 𝓢(E, ℂ),
        (∂_{m} (smulLeftCLM F χ f)) φ = ∫ x, (φ : E → ℂ) x • g x) ∧
      (∃ g : E →ᵇ F, ∀ φ : 𝓢(E, ℂ),
        (∂_{m} (∂_{m} (smulLeftCLM F χ f))) φ = ∫ x, (φ : E → ℂ) x • g x) := by
  have hΔ : MemSobolev s 2 (Δ (smulLeftCLM F χ f)) := by
    rw [harmonic_localized_laplacian hχc hχs hf]; exact hlow
  exact smulLeftCLM_secondOrder_hasBoundedContinuousRepresentative hs hχc hχs hmem hΔ m

end General

/-! ## The nonzero harmonic witness: the constant (affine head `b₀`) distribution on `ℝ` -/

/-- **The whole-line fundamental theorem of calculus for a Schwartz function.**  The integral of the
derivative of a Schwartz function on `ℝ` is `0` (it vanishes at `±∞` and its derivative is
integrable).  This is the interior mechanism behind the harmonicity of the constant distribution:
the transpose action of the distributional derivative integrates a total derivative to `0`. -/
theorem integral_schwartz_deriv_eq_zero (u : 𝓢(ℝ, ℂ)) :
    ∫ x, deriv (u : ℝ → ℂ) x = 0 := by
  have hderiv : ∀ x, HasDerivAt (u : ℝ → ℂ) (deriv (u : ℝ → ℂ) x) x := fun x => u.hasDerivAt x
  have hint' : Integrable (deriv (u : ℝ → ℂ)) := by
    have hEq : deriv (u : ℝ → ℂ) = fun x => (SchwartzMap.derivCLM ℝ ℂ u : ℝ → ℂ) x := by
      funext x; rw [SchwartzMap.derivCLM_apply]
    rw [hEq]; exact (SchwartzMap.derivCLM ℝ ℂ u).integrable
  exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv hint' u.integrable

/-- **The constant `1` field as a tempered distribution** — the constant functional `φ ↦ ∫ φ`.  This
is the `b₀` (constant angular mode `n = 0`) head of the paper's affine head field `u σ θ = σ`, viewed
on the conjugate radial line `ℝ`. -/
def constDist : 𝓢'(ℝ, ℂ) :=
  HasTemperateGrowth.toTemperedDistribution volume (HasTemperateGrowth.const (E := ℝ) (1 : ℂ))

@[simp]
theorem constDist_apply (φ : 𝓢(ℝ, ℂ)) : constDist φ = ∫ x, (φ : ℝ → ℂ) x := by
  simp only [constDist, HasTemperateGrowth.toTemperedDistribution_apply, smul_eq_mul, mul_one]

/-- **The constant distribution has vanishing distributional derivative in every direction.**  Its
transpose action integrates a total derivative to `0` (`integral_schwartz_deriv_eq_zero`), through
`∂_v u = v • deriv u` on the line. -/
theorem lineDerivOp_constDist_eq_zero (v : ℝ) : ∂_{v} constDist = 0 := by
  ext u
  rw [lineDerivOp_apply_apply, constDist_apply, zero_apply]
  have key : ∀ x, ((∂_{v} u : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x = v • deriv (u : ℝ → ℂ) x := fun x => by
    rw [SchwartzMap.lineDerivOp_apply, ((u.hasDerivAt x).hasFDerivAt.hasLineDerivAt v).lineDeriv,
      ContinuousLinearMap.toSpanSingleton_apply]
  calc ∫ x, ((- ∂_{v} u : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x
      = ∫ x, -(v • deriv (u : ℝ → ℂ) x) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by rw [neg_apply, key x])
    _ = -(v • ∫ x, deriv (u : ℝ → ℂ) x) := by rw [integral_neg, integral_smul]
    _ = 0 := by rw [integral_schwartz_deriv_eq_zero]; simp

/-- **The constant distribution is (weakly) harmonic** — `Δ constDist = 0`.  A genuine nonzero
harmonic tempered distribution: `constDist` is the constant functional `φ ↦ ∫ φ`, not the zero
distribution.  This is the non-vacuous witness for the harmonicity premise `Δ f = 0` of
`harmonic_localized_laplacian` and `harmonic_localized_secondOrder_hasBoundedContinuousRepresentative`
— the `b₀` affine head mode.  Contrast the `L²`-Sobolev scale, where the only harmonic distribution
is `0`; the constant is harmonic precisely because it is **not** in any `L²`-Sobolev space. -/
theorem laplacian_constDist_eq_zero : Δ constDist = 0 := by
  rw [laplacian_eq_sum (stdOrthonormalBasis ℝ ℝ)]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [lineDerivOp_constDist_eq_zero, lineDerivOp_zero]

/-- **Non-vacuity of the harmonic hypothesis is genuine** — packaged for the reader.  The
harmonicity premise `Δ f = 0` shared by the two localized-bootstrap theorems is satisfied by the
constant distribution, which is nonzero (it acts as `φ ↦ ∫ φ`).  In particular the theorems are not
vacuous: they have a non-degenerate harmonic carrier, the `b₀` affine head. -/
theorem exists_nonzero_harmonic : ∃ f : 𝓢'(ℝ, ℂ), Δ f = 0 ∧ ∀ φ, f φ = ∫ x, (φ : ℝ → ℂ) x :=
  ⟨constDist, laplacian_constDist_eq_zero, constDist_apply⟩

/-- **The cut-off of the constant distribution is the Schwartz distribution of the cutoff.**  For a
compactly-supported smooth cutoff `χ`, `χ · constDist` is the tempered distribution of the Schwartz
function `χ` (the pointwise product `1 · χ = χ`).  Hence `χ · constDist` lies in every Sobolev
space — the `hmem` hypothesis of the bootstrap, met non-vacuously. -/
theorem smulLeftCLM_constDist (χ : ℝ → ℂ) (hχc : HasCompactSupport χ) (hχs : ContDiff ℝ ∞ χ) :
    smulLeftCLM ℂ χ constDist = ((hχc.toSchwartzMap hχs : 𝓢(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) := by
  ext φ
  rw [smulLeftCLM_apply_apply, constDist_apply, SchwartzMap.coe_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply (hχc.hasTemperateGrowth hχs)]
  show χ x • φ x = φ x • χ x
  rw [smul_eq_mul, smul_eq_mul, mul_comm]

/-- **Full non-vacuity of the harmonic localized `C²` bootstrap.**  The nonzero constant harmonic
distribution `constDist` (the `b₀` affine head) together with any compactly-supported smooth cutoff
`χ` jointly satisfies *every* premise of
`harmonic_localized_secondOrder_hasBoundedContinuousRepresentative` at every order `s` with `1 < 2s`:
`Δ constDist = 0`; `χ·constDist ∈ H^s` (it is the Schwartz distribution of `χ`); and the strictly
lower-order Leibniz combination ∈ H^s — its `∇χ·∇(constDist)` part vanishes (`∇ constDist = 0`) and
its remaining part is `Δ(χ·constDist) = Δ(χ as Schwartz)`, again a Schwartz distribution.  So the
bootstrap genuinely fires on a non-degenerate harmonic carrier: continuous representatives of
`χ·constDist` and of its first and second distributional derivatives exist.  This is the witness that
the theorem is **not** vacuous. -/
theorem harmonic_localized_secondOrder_witness {s : ℝ} (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s)
    {χ : ℝ → ℂ} (hχc : HasCompactSupport χ) (hχs : ContDiff ℝ ∞ χ) (m : ℝ) :
    (∃ g : ℝ →ᵇ ℂ, ∀ φ : 𝓢(ℝ, ℂ),
        (smulLeftCLM ℂ χ constDist) φ = ∫ x, (φ : ℝ → ℂ) x • g x) ∧
      (∃ g : ℝ →ᵇ ℂ, ∀ φ : 𝓢(ℝ, ℂ),
        (∂_{m} (smulLeftCLM ℂ χ constDist)) φ = ∫ x, (φ : ℝ → ℂ) x • g x) ∧
      (∃ g : ℝ →ᵇ ℂ, ∀ φ : 𝓢(ℝ, ℂ),
        (∂_{m} (∂_{m} (smulLeftCLM ℂ χ constDist))) φ = ∫ x, (φ : ℝ → ℂ) x • g x) := by
  have hmem : MemSobolev s 2 (smulLeftCLM ℂ χ constDist) := by
    rw [smulLeftCLM_constDist χ hχc hχs]; exact (hχc.toSchwartzMap hχs).memSobolev
  have hlow : MemSobolev s 2 ((Δ (hχc.toSchwartzMap hχs) : 𝓢(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) :=
    SchwartzMap.memSobolev _
  rw [← laplacian_toTemperedDistributionCLM_eq, ← smulLeftCLM_constDist χ hχc hχs,
    harmonic_localized_laplacian hχc hχs laplacian_constDist_eq_zero] at hlow
  exact harmonic_localized_secondOrder_hasBoundedContinuousRepresentative hs hχc hχs
    laplacian_constDist_eq_zero hmem hlow m

end SteklovLean.CatenoidEndLocalizedWeakHarmonic

end

section AxiomCheck
open SteklovLean.CatenoidEndLocalizedWeakHarmonic

/-- info: 'SteklovLean.CatenoidEndLocalizedWeakHarmonic.harmonic_localized_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndLocalizedWeakHarmonic.harmonic_localized_laplacian

/-- info: 'SteklovLean.CatenoidEndLocalizedWeakHarmonic.harmonic_localized_secondOrder_hasBoundedContinuousRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndLocalizedWeakHarmonic.harmonic_localized_secondOrder_hasBoundedContinuousRepresentative

/-- info: 'SteklovLean.CatenoidEndLocalizedWeakHarmonic.integral_schwartz_deriv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndLocalizedWeakHarmonic.integral_schwartz_deriv_eq_zero

/-- info: 'SteklovLean.CatenoidEndLocalizedWeakHarmonic.constDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndLocalizedWeakHarmonic.constDist

/-- info: 'SteklovLean.CatenoidEndLocalizedWeakHarmonic.constDist_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndLocalizedWeakHarmonic.constDist_apply

/-- info: 'SteklovLean.CatenoidEndLocalizedWeakHarmonic.lineDerivOp_constDist_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndLocalizedWeakHarmonic.lineDerivOp_constDist_eq_zero

/-- info: 'SteklovLean.CatenoidEndLocalizedWeakHarmonic.laplacian_constDist_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndLocalizedWeakHarmonic.laplacian_constDist_eq_zero

/-- info: 'SteklovLean.CatenoidEndLocalizedWeakHarmonic.exists_nonzero_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndLocalizedWeakHarmonic.exists_nonzero_harmonic

/-- info: 'SteklovLean.CatenoidEndLocalizedWeakHarmonic.smulLeftCLM_constDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndLocalizedWeakHarmonic.smulLeftCLM_constDist

/-- info: 'SteklovLean.CatenoidEndLocalizedWeakHarmonic.harmonic_localized_secondOrder_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndLocalizedWeakHarmonic.harmonic_localized_secondOrder_witness

end AxiomCheck
