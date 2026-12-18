module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Green's first and second identities on a flat cylinder, in genuine integrals

## Scope, stated before the results

This file proves the **one-dimensional cores** of Green's first and second identities in the
direction of the flat cylinder `ℝ × S¹`, as *genuine* interval integrals (no abstract functional
placeholders): they are the Fundamental Theorem of Calculus applied to the exact-derivative
integrands `(φ')² + φ φ''` and `φ ξ'' − ξ φ''`.

The point of the file is the concrete route around Mathlib's missing surface-with-boundary
divergence theorem that `SteklovLean.GreenExhaustion.ExhaustionSetup` needs for its fields
`green_first` (field 7) and `green_second` (field 9): the catenoid end is conformal to a flat
cylinder, and on the flat cylinder the two Green identities reduce, slice by slice, to the FTC in
the axial variable `σ` (proved here) and, in the angular variable `θ`, to the vanishing of a full
periodic integral (`flatCylinder_angularGreen_periodic_eq_zero`).

## What is and is NOT proved here

* **Proved, and non-vacuous** (a concrete satisfying witness is exhibited,
  `flatCylinder_radialGreenFirst_exp`, from the actual harmonic radial factor `e^{-σ}`):
    * `flatCylinder_radialGreenFirst` — the σ-slice of Green's *first* identity,
      `∫_a^b ((φ')² + φ φ'') = φ b · φ' b − φ a · φ' a`.
    * `flatCylinder_radialGreenSecond` — the σ-slice of Green's *second* identity,
      `∫_a^b (φ ξ'' − ξ φ'') = (φ ξ' − ξ φ')|_a^b`.
    * `flatCylinder_angularGreen_periodic_eq_zero` — on a period, the angular Green integrand
      `(ψ')² + ψ ψ''` integrates to `0`, the periodic boundary term of the θ-direction.
* **NOT proved here.**  This file does *not* build a full two–dimensional integral over
  `[a,b] × S¹`, does not assemble an `ExhaustionSetup`, and does not touch the catenoid↔cylinder
  conformal change of variables.  Assembling `gradSq`/`lapPair`/`cutFlux` as two-dimensional
  integrals and discharging `green_first`/`green_second` from the slices below (Fubini over `θ`)
  is the remaining step; the analytic-heart field `decay` (field 20) and the free-boundary field
  `fb` (field 21) are untouched.  So **rows 10/17 of the ledger stay `reduction`.**

Everything is stated in `ℝ`, never `ℝ≥0∞`; the integrands are signed.
-/

open MeasureTheory intervalIntegral
open scoped Real

noncomputable section

namespace SteklovLean.FlatCylinderGreenIdentity

variable {a b : ℝ}

/-- **The σ-slice of Green's first identity on the flat cylinder**, as a genuine interval integral.

For a function `φ` on the axial line with first derivative `φ'` and second derivative `φ''`
(everywhere; the actual radial factors of cylinder harmonics are entire, so this is not a
restriction), the Dirichlet-plus-Laplacian integrand `(φ')² + φ φ''` is the exact derivative of
`φ φ'`, so the Fundamental Theorem of Calculus gives
`∫_a^b ((φ')² + φ φ'') = φ b · φ' b − φ a · φ' a`.

This is the axial half of Green's first identity `∫|∇u|² + ∫ u Δu = ∫_∂ u ∂_ν u` on
`[a,b] × S¹`: on each angular slice the σ-part contributes exactly the flux `[u ∂_σ u]_{σ=a}^{b}`.
No abstract functional is used — the two sides are honest integrals of real functions. -/
theorem flatCylinder_radialGreenFirst
    (φ φ' φ'' : ℝ → ℝ)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hc : Continuous φ) (hc' : Continuous φ') (hc'' : Continuous φ'') :
    ∫ x in a..b, ((φ' x) ^ 2 + φ x * φ'' x) = φ b * φ' b - φ a * φ' a := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => φ y * φ' y) ((φ' x) ^ 2 + φ x * φ'' x) x := by
    intro x _
    have h := (hφ x).mul (hφ' x)
    have he : (φ' x) ^ 2 + φ x * φ'' x = φ' x * φ' x + φ x * φ'' x := by ring
    rw [he]; exact h
  have hint : IntervalIntegrable (fun x => (φ' x) ^ 2 + φ x * φ'' x) volume a b :=
    ((hc'.pow 2).add (hc.mul hc'')).intervalIntegrable a b
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- **The σ-slice of Green's second identity on the flat cylinder**, as a genuine interval integral.

For two functions `φ, ξ` with two derivatives each, the antisymmetric integrand `φ ξ'' − ξ φ''`
is the exact derivative of the Wronskian-like `φ ξ' − ξ φ'`, so
`∫_a^b (φ ξ'' − ξ φ'') = (φ ξ' − ξ φ')|_a^b`.

This is the axial half of Green's second identity
`∫_∂ (v ∂_ν u − u ∂_ν v) = 0` for a harmonic pair: on each angular slice the σ-part contributes
the boundary Wronskian `[u ∂_σ v − v ∂_σ u]_{σ=a}^{b}`. -/
theorem flatCylinder_radialGreenSecond
    (φ φ' φ'' ξ ξ' ξ'' : ℝ → ℝ)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hξ : ∀ x, HasDerivAt ξ (ξ' x) x)
    (hξ' : ∀ x, HasDerivAt ξ' (ξ'' x) x)
    (hcφ : Continuous φ) (hcφ'' : Continuous φ'')
    (hcξ : Continuous ξ) (hcξ'' : Continuous ξ'') :
    ∫ x in a..b, (φ x * ξ'' x - ξ x * φ'' x)
      = (φ b * ξ' b - ξ b * φ' b) - (φ a * ξ' a - ξ a * φ' a) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => φ y * ξ' y - ξ y * φ' y) (φ x * ξ'' x - ξ x * φ'' x) x := by
    intro x _
    have h := ((hφ x).mul (hξ' x)).sub ((hξ x).mul (hφ' x))
    have he : φ x * ξ'' x - ξ x * φ'' x
        = (φ' x * ξ' x + φ x * ξ'' x) - (ξ' x * φ' x + ξ x * φ'' x) := by ring
    rw [he]; exact h
  have hint : IntervalIntegrable (fun x => φ x * ξ'' x - ξ x * φ'' x) volume a b :=
    ((hcφ.mul hcξ'').sub (hcξ.mul hcφ'')).intervalIntegrable a b
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- **The angular Green integrand integrates to zero over a full period.**

The θ-direction of the flat cylinder is a circle: a function `ψ` with `ψ 0 = ψ T` and
`ψ' 0 = ψ' T` (periodicity of the value and of the derivative) has
`∫_0^T ((ψ')² + ψ ψ'') = 0`.

This is the θ-half of Green's first identity: on the closed angular slice there is no boundary,
so the angular contribution to the flux vanishes.  It is `flatCylinder_radialGreenFirst`
specialised to a period, with the boundary term killed by periodicity. -/
theorem flatCylinder_angularGreen_periodic_eq_zero
    (T : ℝ) (ψ ψ' ψ'' : ℝ → ℝ)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hc : Continuous ψ) (hc' : Continuous ψ') (hc'' : Continuous ψ'')
    (hper : ψ 0 = ψ T) (hper' : ψ' 0 = ψ' T) :
    ∫ x in (0 : ℝ)..T, ((ψ' x) ^ 2 + ψ x * ψ'' x) = 0 := by
  rw [flatCylinder_radialGreenFirst ψ ψ' ψ'' hψ hψ' hc hc' hc'']
  rw [← hper, ← hper']
  ring

/-! ## Non-vacuity: the actual harmonic radial factor `e^{-σ}` -/

/-- The everywhere-derivative facts for the radial factor `φ(σ) = e^{-σ}` of the cylinder harmonic
`e^{-σ} cos θ` (which solves `∂_σ² + ∂_θ² = 0`): `φ' = -e^{-σ}`, `φ'' = e^{-σ}`. -/
theorem hasDerivAt_expNeg (x : ℝ) :
    HasDerivAt (fun σ : ℝ => Real.exp (-σ)) (-(Real.exp (-x))) x := by
  have h : HasDerivAt (fun σ : ℝ => Real.exp (-σ)) (Real.exp (-x) * -1) x :=
    (hasDerivAt_neg' (x := x)).exp
  rwa [mul_neg_one] at h

/-- **The σ-slice Green first identity is not vacuous.**  Its hypotheses are satisfied by the
genuine harmonic radial factor `φ(σ) = e^{-σ}` (with `φ' = -e^{-σ}`, `φ'' = e^{-σ}`), and the
identity there reads `∫_a^b (e^{-2σ}·2 - e^{-2σ}) = ...`.  Concretely it evaluates the flux of the
cylinder harmonic `e^{-σ} cos θ` across the axial slices `σ = a` and `σ = b`. -/
theorem flatCylinder_radialGreenFirst_exp (a b : ℝ) :
    ∫ x in a..b,
        (((-(Real.exp (-x))) : ℝ)) ^ 2 + Real.exp (-x) * Real.exp (-x)
      = Real.exp (-b) * (-(Real.exp (-b))) - Real.exp (-a) * (-(Real.exp (-a))) :=
  flatCylinder_radialGreenFirst
    (fun σ => Real.exp (-σ)) (fun σ => -(Real.exp (-σ))) (fun σ => Real.exp (-σ))
    hasDerivAt_expNeg
    (fun x => by
      have h := (hasDerivAt_expNeg x).neg
      rwa [neg_neg] at h)
    (by fun_prop) (by fun_prop) (by fun_prop)

/-! ## Guarded axiom checks -/

/-- info: 'SteklovLean.FlatCylinderGreenIdentity.flatCylinder_radialGreenFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatCylinder_radialGreenFirst

/-- info: 'SteklovLean.FlatCylinderGreenIdentity.flatCylinder_radialGreenSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatCylinder_radialGreenSecond

/-- info: 'SteklovLean.FlatCylinderGreenIdentity.flatCylinder_angularGreen_periodic_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatCylinder_angularGreen_periodic_eq_zero

/-- info: 'SteklovLean.FlatCylinderGreenIdentity.hasDerivAt_expNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_expNeg

/-- info: 'SteklovLean.FlatCylinderGreenIdentity.flatCylinder_radialGreenFirst_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatCylinder_radialGreenFirst_exp

end SteklovLean.FlatCylinderGreenIdentity
