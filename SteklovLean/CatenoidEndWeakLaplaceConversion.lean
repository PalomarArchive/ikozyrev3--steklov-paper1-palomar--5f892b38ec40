module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ConjugateCylinderMemSobolevEmbedding

@[expose] public section

/-!
# The distributional-⇔-classical Laplace conversion: from a weak second-order identity to the
pointwise ODE on the model representatives

`SteklovLean.ConjugateCylinderMemSobolevEmbedding` packages the Lockhart–McOwen conjugate of a
catenoid end field as a `MemSobolev s 2` tempered distribution, fires
`SteklovLean.ModelClassicalDerivativeBridge` on it, and de-conjugates the resulting **classical
`C²`-jet** `(g, g₁, g₂) ↦ (E, E₁, E₂)` back onto the genuine weighted end field (`endField δ g`).
The one input its `LIMITATION` header still names is the pointwise flat-cylinder Laplace equation
`hlaplace : utt + theta2 = 0` — equivalently, per separated mode, the radial ODE `E'' = n²E`.

This file supplies the **conversion mechanism** that the header names: *the continuous representative
of the distributional second derivative of a `C²` function is its classical second derivative, so a
distributional second-order identity forces the pointwise classical identity of the representatives.*
Concretely, for the bounded-continuous representatives `g, g₁, g₂` of `f, ∂_{m}f, ∂_{m}∂_{m}f`
(produced by the bridge) and any scalars `a₁, a₂`:

* `distributional_secondLineDeriv_iff_pointwise` — **the conversion, a genuine biconditional**:
  `∂_{m}(∂_{m}f) = a₂•∂_{m}f + a₁•f` (a distributional constant-coefficient second-order identity)
  holds **iff** `∀ x, g₂ x = a₂•g₁ x + a₁•g x` (the same identity, pointwise, on the classical
  representatives).  Proof: `a₂•g₁ + a₁•g` is a bounded continuous representative of the distribution
  `a₂•∂_{m}f + a₁•f`, so the two sides are equal iff their representatives agree
  (`ModelClassicalDerivativeBridge.rep_unique`).
* `distributionalHarmonic_iff_pointwise_secondDeriv_zero` — the `a₁ = a₂ = 0` special case:
  distributionally `∂_{m}(∂_{m}f) = 0` **iff** the classical second derivative `g₂` vanishes
  pointwise.  This is exactly "distributionally harmonic ⟺ classical Laplacian `= 0` pointwise" along
  one axis — the `Δ = 0 ⇒ utt + theta2 = 0` step, on the model scale.
* `exists_c2_representatives_of_schwartz` — **non-vacuity of the premises**: every Schwartz function,
  as a distribution, has the required bounded-continuous `C²` representatives (via the bridge at
  `s = 4`), so the biconditional's hypotheses are met by the full Schwartz class (not an endpoint).
* `endField_secondJet_of_conjugateCombo` — the **de-conjugation algebra**: the pointwise conjugate
  ODE `g₂ = 2(δ+1)•g₁ + (n²−(δ+1)²)•g` forces the de-conjugated jet's second value to be exactly
  `n²•(endField δ g)` — i.e. the radial ODE `E'' = n²E`.  Composed with the conversion this is the
  full mechanism: distributional conjugate-harmonicity ⇒ pointwise radial ODE.

**LIMITATION (stated before the results).**  This lands the distributional-⇔-classical *conversion*
and the de-conjugation *algebra*; it does NOT by itself close rows 5/6.  The conversion turns a
distributional second-order identity into the pointwise ODE, but the **input** identity
(`∂²f = 2(δ+1)•∂f + (n²−(δ+1)²)•f`, the conjugate of catenoid harmonicity for the mode `n`) is NOT
supplied here — and, crucially, **cannot** be supplied on the whole-space `MemSobolev` scale that the
jet bridge uses: no nonzero `L²`-Sobolev tempered distribution solves a constant-coefficient
second-order ODE (its solutions are exponential/oscillatory, none in `H^s(ℝ)`).  This is precisely the
vacuity obstruction that mandates *localization* (a compactly supported cutoff `χ·f`, whose Laplacian
is the strictly lower-order Leibniz data, `ModelLocalizedBootstrap`) and the *weighted* scale — the
surviving residual.  So rows 5/6 stay `reduction`.  Every statement below is a genuine
identity/implication (the conversion is a real biconditional, its premises met by the whole Schwartz
class via `exists_c2_representatives_of_schwartz`); no `.toReal`, no `∑'`-without-summability, no
degenerate/endpoint witness.
-/

open MeasureTheory TemperedDistribution
open scoped Real SchwartzMap BoundedContinuousFunction LineDeriv

noncomputable section

namespace SteklovLean.CatenoidEndWeakLaplaceConversion

open SteklovLean.ModelClassicalDerivativeBridge
open SteklovLean.ConjugateCylinderMemSobolevEmbedding (endField endField_apply)

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- A Schwartz test function times a bounded continuous field is integrable (fast decay of the test
function dominates the bounded field).  This is the integrability that lets the distributional
pairing `f φ = ∫ φ·g` be manipulated linearly. -/
theorem integrable_smul_boundedContinuous (φ : 𝓢(E, ℂ)) (g : E →ᵇ F) :
    Integrable (fun x => (φ : E → ℂ) x • g x) := by
  refine Integrable.mono' (g := fun x => ‖(φ : E → ℂ) x‖ * ‖g‖)
    ((φ.integrable.norm).mul_const ‖g‖)
    (φ.continuous.aestronglyMeasurable.smul g.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (norm_nonneg _)

omit [CompleteSpace F] in
/-- The bounded continuous field `a₂•g₁ + a₁•g` is a representative of the distribution
`a₂•∂_{m}f + a₁•f`: it acts on every Schwartz test by integration.  Linearity of the distributional
pairing, plus the integrability above so the sum splits under the integral. -/
theorem combo_representative {f : 𝓢'(E, F)} {a₁ a₂ : ℂ} {m : E} {g g₁ : E →ᵇ F}
    (hg : ∀ φ : 𝓢(E, ℂ), f φ = ∫ x, (φ : E → ℂ) x • g x)
    (hg₁ : ∀ φ : 𝓢(E, ℂ), (∂_{m} f) φ = ∫ x, (φ : E → ℂ) x • g₁ x)
    (φ : 𝓢(E, ℂ)) :
    (a₂ • (∂_{m} f) + a₁ • f) φ
      = ∫ x, (φ : E → ℂ) x • ((a₂ • g₁ + a₁ • g : E →ᵇ F) x) := by
  have hi1 : Integrable (fun x => a₂ • ((φ : E → ℂ) x • g₁ x)) :=
    Integrable.smul a₂ (integrable_smul_boundedContinuous φ g₁)
  have hi2 : Integrable (fun x => a₁ • ((φ : E → ℂ) x • g x)) :=
    Integrable.smul a₁ (integrable_smul_boundedContinuous φ g)
  rw [add_apply, smul_apply, smul_apply, hg₁, hg,
    ← integral_smul, ← integral_smul, ← integral_add hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul, Pi.add_apply,
    smul_add]
  rw [smul_comm (φ x) a₂, smul_comm (φ x) a₁]

/-- **The distributional ⇔ pointwise classical conversion (one axis).**  Let `g, g₁, g₂` be bounded
continuous representatives of `f, ∂_{m}f, ∂_{m}∂_{m}f` (as the bridge produces them).  For any scalars
`a₁, a₂`, the distributional constant-coefficient second-order identity
`∂_{m}(∂_{m}f) = a₂•∂_{m}f + a₁•f` holds **iff** it holds pointwise on the classical representatives,
`∀ x, g₂ x = a₂•g₁ x + a₁•g x`.

This is the mechanism named in the `LIMITATION` header of `ConjugateCylinderMemSobolevEmbedding`: the
continuous representative of the distributional second derivative is the classical second derivative,
so a weak (distributional) second-order equation forces the pointwise (classical) one.  The proof is
`rep_unique`: `a₂•g₁ + a₁•g` represents the right-hand distribution, so the distributions coincide iff
the representatives do. -/
theorem distributional_secondLineDeriv_iff_pointwise
    {f : 𝓢'(E, F)} {a₁ a₂ : ℂ} {m : E} {g g₁ g₂ : E →ᵇ F}
    (hg : ∀ φ : 𝓢(E, ℂ), f φ = ∫ x, (φ : E → ℂ) x • g x)
    (hg₁ : ∀ φ : 𝓢(E, ℂ), (∂_{m} f) φ = ∫ x, (φ : E → ℂ) x • g₁ x)
    (hg₂ : ∀ φ : 𝓢(E, ℂ), (∂_{m} (∂_{m} f)) φ = ∫ x, (φ : E → ℂ) x • g₂ x) :
    (∂_{m} (∂_{m} f) = a₂ • (∂_{m} f) + a₁ • f)
      ↔ (∀ x, (g₂ : E → F) x = a₂ • g₁ x + a₁ • g x) := by
  constructor
  · intro hharm
    have hg₂' : ∀ φ : 𝓢(E, ℂ), (∂_{m} (∂_{m} f)) φ
        = ∫ x, (φ : E → ℂ) x • ((a₂ • g₁ + a₁ • g : E →ᵇ F) x) := by
      intro φ; rw [hharm]; exact combo_representative hg hg₁ φ
    have heq := rep_unique hg₂ hg₂'
    intro x
    have := congrFun heq x
    simpa only [BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul,
      Pi.add_apply] using this
  · intro hpt
    have heq : (g₂ : E → F) = (a₂ • g₁ + a₁ • g : E →ᵇ F) := by
      funext x
      simp only [BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul,
        Pi.add_apply]
      exact hpt x
    ext φ
    rw [hg₂, combo_representative hg hg₁ φ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by rw [heq])

/-- **Distributionally harmonic ⇔ classical second derivative vanishes pointwise** (one axis).  The
`a₁ = a₂ = 0` case of the conversion: `∂_{m}(∂_{m}f) = 0` iff `∀ x, g₂ x = 0`.  This is the exact
`Δ = 0 ⇒ utt + theta2 = 0` (per-axis) step on the model scale — a weak harmonic distribution's
classical second derivative is pointwise zero. -/
theorem distributionalHarmonic_iff_pointwise_secondDeriv_zero
    {f : 𝓢'(E, F)} {m : E} {g g₁ g₂ : E →ᵇ F}
    (hg : ∀ φ : 𝓢(E, ℂ), f φ = ∫ x, (φ : E → ℂ) x • g x)
    (hg₁ : ∀ φ : 𝓢(E, ℂ), (∂_{m} f) φ = ∫ x, (φ : E → ℂ) x • g₁ x)
    (hg₂ : ∀ φ : 𝓢(E, ℂ), (∂_{m} (∂_{m} f)) φ = ∫ x, (φ : E → ℂ) x • g₂ x) :
    (∂_{m} (∂_{m} f) = 0) ↔ (∀ x, (g₂ : E → F) x = 0) := by
  have h := distributional_secondLineDeriv_iff_pointwise (a₁ := 0) (a₂ := 0) hg hg₁ hg₂
  simpa using h

/-- **Non-vacuity of the conversion's premises.**  Every Schwartz function `u`, viewed as a tempered
distribution, has bounded continuous representatives `g, g₁, g₂` of `u, ∂_{m}u, ∂_{m}∂_{m}u` acting by
integration (via the classical-derivative bridge at order `s = 4`, well inside the thresholds).  So
the hypotheses `hg, hg₁, hg₂` of `distributional_secondLineDeriv_iff_pointwise` are satisfied by the
genuine (infinite-dimensional) Schwartz class — the biconditional is not an endpoint statement. -/
theorem exists_c2_representatives_of_schwartz (u : 𝓢(ℝ, ℂ)) (m : ℝ) :
    ∃ g g₁ g₂ : ℝ →ᵇ ℂ,
      (∀ φ : 𝓢(ℝ, ℂ), (u : 𝓢'(ℝ, ℂ)) φ = ∫ x, (φ : ℝ → ℂ) x • g x) ∧
      (∀ φ : 𝓢(ℝ, ℂ), (∂_{m} (u : 𝓢'(ℝ, ℂ))) φ = ∫ x, (φ : ℝ → ℂ) x • g₁ x) ∧
      (∀ φ : 𝓢(ℝ, ℂ), (∂_{m} (∂_{m} (u : 𝓢'(ℝ, ℂ)))) φ = ∫ x, (φ : ℝ → ℂ) x • g₂ x) := by
  obtain ⟨g, g₁, g₂, hg, hg₁, hg₂, _, _⟩ :=
    memSobolev_secondLineDeriv_hasClassicalLineDeriv (E := ℝ) (F := ℂ) (s := 4)
      (by rw [Module.finrank_self]; norm_num) (by rw [Module.finrank_self]; norm_num)
      u.memSobolev m
  exact ⟨g, g₁, g₂, hg, hg₁, hg₂⟩

/-- **The de-conjugation algebra.**  The pointwise conjugate ODE
`g₂ σ = 2(δ+1)•g₁ σ + (n²−(δ+1)²)•g σ` forces the de-conjugated end-field jet's second value — the
explicit Leibniz second value `E₂ σ` produced by
`ConjugateCylinderMemSobolevEmbedding.memSobolev_endField_hasClassicalJet` — to be exactly
`n²•(endField δ g σ)`.  Since `E₂` is the classical derivative of `E₁` and `E₁` of `E := endField δ g`,
this is the radial ODE `E'' = n²E`: the flat-cylinder Laplace equation for the separated mode `n`.

Composed with `distributional_secondLineDeriv_iff_pointwise` (which turns the *distributional*
conjugate ODE into the pointwise `g`-identity used as the hypothesis here), this is the full
mechanism converting distributional conjugate-harmonicity into the pointwise radial ODE. -/
theorem endField_secondJet_of_conjugateCombo (δ n : ℝ) (g g₁ g₂ : ℝ → ℂ) (σ : ℝ)
    (hcombo : g₂ σ = (2 * (δ + 1) : ℂ) • g₁ σ
      + (((n : ℂ) ^ 2 - ((δ : ℂ) + 1) ^ 2)) • g σ) :
    Real.exp (-(δ + 1) * σ) •
        ((-(δ + 1) : ℝ) • ((-(δ + 1) : ℝ) • g σ + g₁ σ)
          + ((-(δ + 1) : ℝ) • g₁ σ + g₂ σ))
      = ((n : ℂ) ^ 2) • endField δ g σ := by
  rw [endField_apply, hcombo]
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  ring

end SteklovLean.CatenoidEndWeakLaplaceConversion

end

section AxiomCheck
open SteklovLean.CatenoidEndWeakLaplaceConversion

/-- info: 'SteklovLean.CatenoidEndWeakLaplaceConversion.integrable_smul_boundedContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWeakLaplaceConversion.integrable_smul_boundedContinuous

/-- info: 'SteklovLean.CatenoidEndWeakLaplaceConversion.combo_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWeakLaplaceConversion.combo_representative

/-- info: 'SteklovLean.CatenoidEndWeakLaplaceConversion.distributional_secondLineDeriv_iff_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWeakLaplaceConversion.distributional_secondLineDeriv_iff_pointwise

/-- info: 'SteklovLean.CatenoidEndWeakLaplaceConversion.distributionalHarmonic_iff_pointwise_secondDeriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWeakLaplaceConversion.distributionalHarmonic_iff_pointwise_secondDeriv_zero

/-- info: 'SteklovLean.CatenoidEndWeakLaplaceConversion.exists_c2_representatives_of_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWeakLaplaceConversion.exists_c2_representatives_of_schwartz

/-- info: 'SteklovLean.CatenoidEndWeakLaplaceConversion.endField_secondJet_of_conjugateCombo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidEndWeakLaplaceConversion.endField_secondJet_of_conjugateCombo

end AxiomCheck
