module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ModelClassicalDerivativeBridge
public import SteklovLean.ConformalCylinderChartTransport
public import SteklovLean.CatenoidW22ParsevalIdentity
public import SteklovLean.CatenoidWeakHarmonicModeCompleteness

@[expose] public section

/-!
# The conjugate cylinder field as a `MemSobolev` tempered distribution, and its classical jet

This module closes the residual named in the `LIMITATION` header of
`SteklovLean.ConformalCylinderChartTransport`: it **packages the Lockhart–McOwen conjugate of a
cylinder/half-line field as a whole-space tempered distribution in a fixed `MemSobolev s 2` class**,
fires `SteklovLean.ModelClassicalDerivativeBridge` on it, and **de-conjugates the resulting classical
`C²`-jet back onto the genuine weighted catenoid end field** through the exponential intertwiner
`SteklovLean.ConformalCylinderChartTransport.hasDerivAt_expShift`.  It then wires that jet into the
derivative-hypothesis slots of
`SteklovLean.CatenoidWeakHarmonicModeCompleteness.isSeparatedHarmonic_toAngularField` (the completeness
consumer) via a genuine separated-mode cylinder field, and connects the model (unweighted `L²`) scale
of the conjugate to the intrinsic `(cosh σ)^{2δ+2}` weight through the landed weight bridge
(`SteklovLean.CatenoidW22ParsevalIdentity.endWeight_le_uniWeight`).

**The mechanism.**  The model bridge produces, from `MemSobolev s 2 f` on `𝓢'(ℝ, ℂ)`, bounded
continuous representatives `g, g₁, g₂` and the *classical* line-derivative relations
`HasLineDerivAt ℝ g (g₁ x) x 1`, `HasLineDerivAt ℝ g₁ (g₂ x) x 1`.  On the line these are honest
`HasDerivAt` relations (`hasDerivAt_of_hasLineDerivAt_one`).  The bounded continuous `g` is the
*conjugate* end field; the genuine weighted end field is its de-conjugation
`endField δ g = expShift (-(δ+1)) g` (multiplication by the nowhere-vanishing weight `e^{-(δ+1)σ}`,
the inverse of the Lockhart–McOwen conjugation).  `hasDerivAt_expShift` carries the classical
`C²`-jet of `g` to a classical `C²`-jet of `endField δ g` — this is the classical jet on the honest
weighted catenoid end field, the object the completeness projection consumes.

* `memSobolev_endField_hasClassicalJet` — the deliverable: from `MemSobolev s 2 f` (`1 < 2(s-1)`,
  `1 < 2(s-2)`, the whole-line thresholds) the de-conjugated end field `endField δ g` has an explicit
  classical `C²`-jet `HasDerivAt (endField δ g) (E₁ σ) σ`, `HasDerivAt E₁ (E₂ σ) σ`.
* `endField_of_schwartz` — non-vacuity: every Schwartz distribution meets the premise (at `s = 4`),
  so the packaging class is the genuine Schwartz class, not an endpoint; the jet fires.
* `endMode`, `continuous_endMode`, `hasDerivAt_endMode_long` — the completeness wiring: a genuine
  separated-mode cylinder field `u σ θ = endField δ g σ · e^{inθ}` on `ℝ × S¹` whose longitudinal
  first/second derivatives are *exactly* the `hlong`/`hlong2` derivative hypotheses of
  `isSeparatedHarmonic_toAngularField`, supplied by the de-conjugated jet.
* `sqnorm_endField_endWeight`, `sqnorm_le_uniWeight` — the weight bridge: the model (unweighted `L²`)
  density `‖g σ‖²` of the conjugate is the end-weighted density `‖endField δ g σ‖²·e^{(2δ+2)σ}` of the
  end field, hence (`endWeight_le_uniWeight`) dominated by its intrinsic `(cosh σ)^{2δ+2}` density.

**LIMITATION (stated before the results).**  This packages the conjugate as a `MemSobolev`
distribution and derives the classical `C²`-jet of the genuine weighted end field, wiring it into the
derivative slots of the completeness consumer.  It does NOT derive the *harmonicity* input
(`hlaplace : utt + theta2 = 0`, i.e. the radial ODE `E'' = n²E` for the separated mode) from bare
weak-`W²·²_δ` membership: that pointwise Laplace equation is the flat-cylinder PDE constraint, the
sole surviving residual, and is left as an explicit hypothesis of the completeness consumer.  Rows
5/6 therefore stay `reduction`.  Every statement below is a genuine identity/implication; the premise
`MemSobolev s 2 f` is non-vacuous (`endField_of_schwartz`), the model scale is the unweighted `L²`
scale (no `.toReal`, no `∑'`), and the intertwiner is the nowhere-vanishing exponential weight.
-/

open MeasureTheory Real TemperedDistribution
open scoped Real SchwartzMap BoundedContinuousFunction LineDeriv

noncomputable section

namespace SteklovLean.ConjugateCylinderMemSobolevEmbedding

open SteklovLean.ConformalCylinderChartTransport
open SteklovLean.ModelClassicalDerivativeBridge
open SteklovLean.CatenoidWeightedEndNorm (endWeight endWeight_pos)
open SteklovLean.CatenoidIntrinsicGradHess (uniWeight)
open SteklovLean.CatenoidW22ParsevalIdentity (endWeight_le_uniWeight)

/-! ## The line-derivative to classical-derivative conversion -/

/-- On the line, the model bridge's `HasLineDerivAt … x 1` **is** the classical `HasDerivAt`.
Translation-invariance of the derivative: `t ↦ g (x + t·1)` differentiable at `0` unwinds to `g`
differentiable at `x`. -/
theorem hasDerivAt_of_hasLineDerivAt_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {a : F} {x : ℝ} (h : HasLineDerivAt ℝ g a x 1) : HasDerivAt g a x := by
  have h0 : HasDerivAt (fun t : ℝ => g (x + t)) a 0 := by
    have := h
    rw [HasLineDerivAt] at this
    simpa using this
  have hx : HasDerivAt (fun t : ℝ => g (x + t)) a (x - x) := by simpa using h0
  have hcomp := HasDerivAt.comp_sub_const (f := fun t : ℝ => g (x + t)) (f' := a) x x hx
  have heq : (fun y : ℝ => g (x + (y - x))) = g := by funext y; congr 1; ring
  simpa only [heq] using hcomp

/-! ## The genuine weighted end field: the de-conjugation of the model representative -/

/-- **The genuine weighted catenoid end field.**  The de-conjugation `e^{-(δ+1)σ}·g` of the bounded
continuous model representative `g` of the conjugate.  Multiplication by the nowhere-vanishing inverse
Lockhart–McOwen weight `e^{-(δ+1)σ}` carries the unweighted model (`L²`) scale of `g` back onto the
weighted `W²·²_δ` end scale of the catenoid end. -/
def endField (δ : ℝ) (g : ℝ → ℂ) : ℝ → ℂ := expShift (-(δ + 1)) g

theorem endField_apply (δ : ℝ) (g : ℝ → ℂ) (σ : ℝ) :
    endField δ g σ = Real.exp (-(δ + 1) * σ) • g σ := rfl

theorem continuous_endField (δ : ℝ) (g : ℝ →ᵇ ℂ) : Continuous (endField δ g) := by
  unfold endField expShift
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul g.continuous

/-! ## The deliverable: packaging + classical jet on the weighted end field -/

/-- **The conjugate cylinder field packaged as a `MemSobolev` distribution, with its classical jet on
the genuine weighted end field.**  From `MemSobolev s 2 f` on `𝓢'(ℝ, ℂ)` with the whole-line
thresholds `1 < 2(s-1)`, `1 < 2(s-2)`, the model bridge produces bounded continuous representatives
`g, g₁, g₂` of `f`, `∂ f`, `∂² f`; the de-conjugated **genuine weighted end field** `endField δ g`
carries a genuine classical `C²`-jet: it is line-differentiable with derivative field `E₁`, itself
line-differentiable with derivative field `E₂`.  This is exactly the classical-derivative jet the
completeness projection consumes, now on the honest weighted catenoid end field (not the model scale).

The jet values are the Leibniz products of the model jet `(g, g₁, g₂)` with the inverse weight
`e^{-(δ+1)σ}` (`hasDerivAt_expShift`).

LIMITATION: the harmonicity constraint (radial ODE) is not derived here; see the module header. -/
theorem memSobolev_endField_hasClassicalJet (δ : ℝ) {s : ℝ}
    (hs1 : (1 : ℝ) < 2 * (s - 1)) (hs2 : (1 : ℝ) < 2 * (s - 2))
    {f : 𝓢'(ℝ, ℂ)} (hf : MemSobolev s 2 f) :
    ∃ (g g₁ g₂ : ℝ →ᵇ ℂ) (E₁ E₂ : ℝ → ℂ),
      (∀ φ : 𝓢(ℝ, ℂ), f φ = ∫ x, (φ : ℝ → ℂ) x • g x) ∧
      (∀ φ : 𝓢(ℝ, ℂ), (∂_{(1 : ℝ)} f) φ = ∫ x, (φ : ℝ → ℂ) x • g₁ x) ∧
      (∀ φ : 𝓢(ℝ, ℂ), (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f)) φ = ∫ x, (φ : ℝ → ℂ) x • g₂ x) ∧
      (∀ σ, HasDerivAt (endField δ g) (E₁ σ) σ) ∧
      (∀ σ, HasDerivAt E₁ (E₂ σ) σ) := by
  have hfr1 : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) := by
    rw [Module.finrank_self]; exact_mod_cast hs1
  have hfr2 : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 2) := by
    rw [Module.finrank_self]; exact_mod_cast hs2
  obtain ⟨g, g₁, g₂, hg, hg₁, hg₂, hline1, hline2⟩ :=
    memSobolev_secondLineDeriv_hasClassicalLineDeriv (E := ℝ) (F := ℂ) hfr1 hfr2 hf (1 : ℝ)
  have hd1 : ∀ x, HasDerivAt (g : ℝ → ℂ) (g₁ x) x := fun x =>
    hasDerivAt_of_hasLineDerivAt_one (hline1 x)
  have hd2 : ∀ x, HasDerivAt (g₁ : ℝ → ℂ) (g₂ x) x := fun x =>
    hasDerivAt_of_hasLineDerivAt_one (hline2 x)
  refine ⟨g, g₁, g₂,
    (fun σ => Real.exp (-(δ + 1) * σ) • ((-(δ + 1) : ℝ) • (g : ℝ → ℂ) σ + g₁ σ)),
    (fun σ => Real.exp (-(δ + 1) * σ) •
      ((-(δ + 1) : ℝ) • ((-(δ + 1) : ℝ) • (g : ℝ → ℂ) σ + g₁ σ)
        + ((-(δ + 1) : ℝ) • g₁ σ + g₂ σ))),
    hg, hg₁, hg₂, ?_, ?_⟩
  · intro σ
    simpa only [endField] using hasDerivAt_expShift (-(δ + 1)) (hd1 σ)
  · intro σ
    have hh : HasDerivAt (fun τ => (-(δ + 1) : ℝ) • (g : ℝ → ℂ) τ + g₁ τ)
        ((-(δ + 1) : ℝ) • g₁ σ + g₂ σ) σ := ((hd1 σ).const_smul (-(δ + 1))).add (hd2 σ)
    exact hasDerivAt_expShift (-(δ + 1)) hh

/-- **Non-vacuity.**  Every Schwartz function `u`, packaged as the tempered distribution `(u : 𝓢')`,
meets the premise of `memSobolev_endField_hasClassicalJet` at order `s = 4` (well inside the
thresholds `1 < 2·3` and `1 < 2·2`), so the packaging class is the genuine Schwartz class — not an
endpoint — and the classical `C²`-jet on the de-conjugated weighted end field genuinely fires. -/
theorem endField_of_schwartz (δ : ℝ) (u : 𝓢(ℝ, ℂ)) :
    ∃ (g g₁ g₂ : ℝ →ᵇ ℂ) (E₁ E₂ : ℝ → ℂ),
      (∀ φ : 𝓢(ℝ, ℂ), (u : 𝓢'(ℝ, ℂ)) φ = ∫ x, (φ : ℝ → ℂ) x • g x) ∧
      (∀ φ : 𝓢(ℝ, ℂ), (∂_{(1 : ℝ)} (u : 𝓢'(ℝ, ℂ))) φ = ∫ x, (φ : ℝ → ℂ) x • g₁ x) ∧
      (∀ φ : 𝓢(ℝ, ℂ), (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (u : 𝓢'(ℝ, ℂ)))) φ
        = ∫ x, (φ : ℝ → ℂ) x • g₂ x) ∧
      (∀ σ, HasDerivAt (endField δ g) (E₁ σ) σ) ∧
      (∀ σ, HasDerivAt E₁ (E₂ σ) σ) :=
  memSobolev_endField_hasClassicalJet δ (s := 4) (by norm_num) (by norm_num) u.memSobolev

/-! ## The weight bridge: model (unweighted `L²`) scale ↔ intrinsic `(cosh σ)^{2δ+2}` scale -/

/-- **The scale identity.**  The unweighted model (`L²`) density `‖g σ‖²` of the conjugate `g` is the
end-weighted density `‖endField δ g σ‖²·e^{(2δ+2)σ}` of the de-conjugated end field: the inverse
conjugation turns the `e^{(2δ+2)σ}` weight into an ordinary square, so a *model-scale* `L²` control of
`g` is *exactly* a weighted `W²·²_δ` control of `endField δ g`.  Holds for any `g` (no smoothness). -/
theorem sqnorm_endField_endWeight (δ : ℝ) (g : ℝ → ℂ) (σ : ℝ) :
    ‖endField δ g σ‖ ^ 2 * endWeight δ σ = ‖g σ‖ ^ 2 := by
  have hexp : Real.exp (-(δ + 1) * σ) ^ 2 * endWeight δ σ = 1 := by
    rw [endWeight, ← Real.exp_nat_mul, ← Real.exp_add,
      show ((2 : ℕ) : ℝ) * (-(δ + 1) * σ) + (2 * δ + 2) * σ = 0 by push_cast; ring]
    exact Real.exp_zero
  rw [endField_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
  calc Real.exp (-(δ + 1) * σ) ^ 2 * ‖g σ‖ ^ 2 * endWeight δ σ
      = (Real.exp (-(δ + 1) * σ) ^ 2 * endWeight δ σ) * ‖g σ‖ ^ 2 := by ring
    _ = ‖g σ‖ ^ 2 := by rw [hexp, one_mul]

/-- **Weight-bridge domination.**  For `σ ≥ 0` and `2δ+2 < 0` (the catenoid window `δ < -2`), the
model (`L²`) density `‖g σ‖²` of the conjugate is dominated by the genuine intrinsic
`(cosh σ)^{2δ+2}`-weighted density of the end field.  This is the arccosh-free connection of the
model scale to the paper's intrinsic weight, through the landed `endWeight_le_uniWeight`. -/
theorem sqnorm_le_uniWeight {δ : ℝ} (hδ : 2 * δ + 2 < 0) {σ : ℝ} (hσ : 0 ≤ σ) (g : ℝ → ℂ) :
    ‖g σ‖ ^ 2 ≤ ‖endField δ g σ‖ ^ 2 * uniWeight δ σ := by
  rw [← sqnorm_endField_endWeight δ g σ]
  exact mul_le_mul_of_nonneg_left (endWeight_le_uniWeight hδ hσ) (sq_nonneg _)

/-! ## Wiring into the completeness consumer: the genuine separated-mode cylinder field -/

/-- **The separated-mode cylinder field on `ℝ × S¹`.**  The genuine weighted end field `E` tensored
with the angular character `e^{inθ}` (`fourier n`): `u σ θ = E σ · e^{inθ}`, exactly the field type
consumed by `isSeparatedHarmonic_toAngularField`. -/
def endMode (E : ℝ → ℂ) (n : ℤ) : ℝ → AddCircle (2 * Real.pi) → ℂ :=
  fun σ θ => E σ * (fourier n θ : ℂ)

/-- Joint continuity of the separated-mode cylinder field — the joint-continuity hypothesis `hu` of
the completeness consumer. -/
theorem continuous_endMode {E : ℝ → ℂ} (hE : Continuous E) (n : ℤ) :
    Continuous fun p : ℝ × AddCircle (2 * Real.pi) => endMode E n p.1 p.2 := by
  unfold endMode
  exact (hE.comp continuous_fst).mul ((fourier n).continuous.comp continuous_snd)

/-- **The longitudinal derivative of the separated-mode field is the de-conjugated jet.**  Given the
classical derivative field `E₁` of the end field `E` (as produced by
`memSobolev_endField_hasClassicalJet`), each longitudinal slice `s ↦ endMode E n s θ` of the
separated-mode field has the classical derivative `E₁ σ · e^{inθ}` — precisely the `hlong` (and, at
the next order, `hlong2`) derivative hypothesis of `isSeparatedHarmonic_toAngularField`.  So the
model-bridge jet supplies the completeness consumer's longitudinal-derivative slots. -/
theorem hasDerivAt_endMode_long {E E₁ : ℝ → ℂ} (hE : ∀ σ, HasDerivAt E (E₁ σ) σ)
    (n : ℤ) (θ : AddCircle (2 * Real.pi)) (σ : ℝ) :
    HasDerivAt (fun s => endMode E n s θ) (E₁ σ * (fourier n θ : ℂ)) σ := by
  unfold endMode
  exact (hE σ).mul_const _

/-- **Non-vacuity of the completeness wiring.**  For every Schwartz `u` the separated-mode field built
from the de-conjugated end field is jointly continuous and its longitudinal slices carry the classical
derivative supplied by the bridge jet — so the wiring fires on a genuine (non-degenerate) end field,
not only on constants. -/
theorem endMode_long_of_schwartz (δ : ℝ) (u : 𝓢(ℝ, ℂ)) (n : ℤ) :
    ∃ (g : ℝ →ᵇ ℂ) (E₁ : ℝ → ℂ),
      Continuous (fun p : ℝ × AddCircle (2 * Real.pi) => endMode (endField δ g) n p.1 p.2) ∧
      (∀ θ σ, HasDerivAt (fun s => endMode (endField δ g) n s θ) (E₁ σ * (fourier n θ : ℂ)) σ) := by
  obtain ⟨g, g₁, g₂, E₁, E₂, _, _, _, hE, _⟩ := endField_of_schwartz δ u
  exact ⟨g, E₁, continuous_endMode (continuous_endField δ g) n,
    fun θ σ => hasDerivAt_endMode_long hE n θ σ⟩

end SteklovLean.ConjugateCylinderMemSobolevEmbedding

end

section AxiomCheck
open SteklovLean.ConjugateCylinderMemSobolevEmbedding

/-- info: 'SteklovLean.ConjugateCylinderMemSobolevEmbedding.hasDerivAt_of_hasLineDerivAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateCylinderMemSobolevEmbedding.hasDerivAt_of_hasLineDerivAt_one

/-- info: 'SteklovLean.ConjugateCylinderMemSobolevEmbedding.endField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateCylinderMemSobolevEmbedding.endField

/-- info: 'SteklovLean.ConjugateCylinderMemSobolevEmbedding.endField_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateCylinderMemSobolevEmbedding.endField_apply

/-- info: 'SteklovLean.ConjugateCylinderMemSobolevEmbedding.continuous_endField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateCylinderMemSobolevEmbedding.continuous_endField

/-- info: 'SteklovLean.ConjugateCylinderMemSobolevEmbedding.memSobolev_endField_hasClassicalJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateCylinderMemSobolevEmbedding.memSobolev_endField_hasClassicalJet

/-- info: 'SteklovLean.ConjugateCylinderMemSobolevEmbedding.endField_of_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateCylinderMemSobolevEmbedding.endField_of_schwartz

/-- info: 'SteklovLean.ConjugateCylinderMemSobolevEmbedding.sqnorm_endField_endWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateCylinderMemSobolevEmbedding.sqnorm_endField_endWeight

/-- info: 'SteklovLean.ConjugateCylinderMemSobolevEmbedding.sqnorm_le_uniWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateCylinderMemSobolevEmbedding.sqnorm_le_uniWeight

/-- info: 'SteklovLean.ConjugateCylinderMemSobolevEmbedding.endMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateCylinderMemSobolevEmbedding.endMode

/-- info: 'SteklovLean.ConjugateCylinderMemSobolevEmbedding.continuous_endMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateCylinderMemSobolevEmbedding.continuous_endMode

/-- info: 'SteklovLean.ConjugateCylinderMemSobolevEmbedding.hasDerivAt_endMode_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateCylinderMemSobolevEmbedding.hasDerivAt_endMode_long

/-- info: 'SteklovLean.ConjugateCylinderMemSobolevEmbedding.endMode_long_of_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateCylinderMemSobolevEmbedding.endMode_long_of_schwartz

end AxiomCheck
