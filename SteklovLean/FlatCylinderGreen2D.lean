module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.FlatCylinderGreenIdentity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Two-dimensional Green's identities on the flat cylinder `[a,R] × S¹`, from the 1-D slices

## Scope, stated before the results

`SteklovLean.FlatCylinderGreenIdentity` proved the **one-dimensional axial and angular cores** of
Green's first and second identities as genuine interval integrals.  This file assembles them into
the genuine **two-dimensional** Green identities on the rectangle `[a,b] × [0,T]` (the flat model
of `[a,R] × S¹`), for a **separated** field `u(σ,θ) = φ(σ)·ψ(θ)`.  This is exactly the
Fubini-over-`θ` step that the next-closure route for
`SteklovLean.ConcreteBoundaryExhaustion.ConcreteBoundaryInteriorResidual.green_first` /
`green_second` requires — the interior half of

  `∫_{Σ_R} |∇u|² + ∫_{Σ_R} u Δu = ∫_{∂Σ} u ∂_ν u + ∫_{r=R} u ∂_ν̂ u`.

Everything below is a genuine double integral of real functions; nothing is an abstract functional
placeholder, and all quantities are real (`ℝ`), never `ℝ≥0∞`.

## What is and is NOT proved here

* **Proved, non-vacuously** (witnessed by the actual cylinder harmonic `e^{-σ} cos θ`,
  `flatCylinder2D_greenFirst_mode`):
    * `flatCylinder2D_greenFirst` — the iterated 2-D Green first identity: the interior integral of
      `|∇u|² + u Δu` on `[a,b] × [0,T]` equals the **axial flux difference**
      `(φ b·φ' b − φ a·φ' a)·∫₀ᵀ ψ²`, the θ-boundary term vanishing by periodicity of `ψ`.
    * `flatCylinder2D_greenFirst_setIntegral` — the *same* identity for the honest product-measure
      integral `∫ over (Ioc a b ×ˢ Ioc 0 T)` (`volume.prod volume`), obtained from the iterated
      form by Fubini (`MeasureTheory.setIntegral_prod`, integrability from continuity on the
      compact rectangle).
    * `flatCylinder2D_greenSecond` — the iterated 2-D Green *second* identity for a harmonic pair
      `u = φ·ψ`, `v = χ·η`: the interior integral of `u Δv − v Δu` equals the axial Wronskian flux
      difference times `∫₀ᵀ ψ·η`, the θ-boundary term vanishing by periodicity of `ψ, η`.
* **NOT proved here.**  This file does *not* build an `ExhaustionSetup` or a
  `ConcreteBoundaryInteriorResidual`, and does *not* identify the axial boundary term at `σ = a`
  with the concrete boundary Fourier pairing `ActualBoundarySobolevScale.bdry (tr u) (cn u)` — that
  seam↔boundary identification is the remaining wall.  It does *not* touch `decay` (field 20) or the
  free-boundary field `fb` (field 21).  **So rows 10/17 of the ledger stay `reduction`.**
-/

open MeasureTheory intervalIntegral
open scoped Real

noncomputable section

namespace SteklovLean.FlatCylinderGreen2D

open SteklovLean.FlatCylinderGreenIdentity

variable {a b : ℝ}

/-! ## 1. The angular half of Green's *second* identity vanishes on a period -/

/-- **The angular Green-second integrand integrates to zero over a full period.**

For `ψ, η` with matched endpoint values and derivatives (periodicity on `[0,T]`), the antisymmetric
angular integrand `ψ η'' − η ψ''` integrates to `0`: the closed angular slice has no boundary, so
its Wronskian boundary term vanishes.  It is `flatCylinder_radialGreenSecond` specialised to a
period, with the endpoint Wronskian killed by periodicity. -/
theorem flatCylinder_angularGreenSecond_periodic_eq_zero
    (T : ℝ) (ψ ψ' ψ'' η η' η'' : ℝ → ℝ)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hη : ∀ x, HasDerivAt η (η' x) x) (hη' : ∀ x, HasDerivAt η' (η'' x) x)
    (hcψ : Continuous ψ) (hcψ'' : Continuous ψ'')
    (hcη : Continuous η) (hcη'' : Continuous η'')
    (hψper : ψ 0 = ψ T) (hψ'per : ψ' 0 = ψ' T)
    (hηper : η 0 = η T) (hη'per : η' 0 = η' T) :
    ∫ x in (0 : ℝ)..T, (ψ x * η'' x - η x * ψ'' x) = 0 := by
  rw [flatCylinder_radialGreenSecond ψ ψ' ψ'' η η' η'' hψ hψ' hη hη' hcψ hcψ'' hcη hcη'']
  rw [← hψper, ← hψ'per, ← hηper, ← hη'per]
  ring

/-! ## 2. The 2-D Green first identity (iterated integral) -/

/-- **Green's first identity on `[a,b] × [0,T]`, iterated form**, for a separated field
`u(σ,θ) = φ(σ)·ψ(θ)`.

The flat-cylinder Laplacian is `Δu = φ'' ψ + φ ψ''` and `|∇u|² = (φ' ψ)² + (φ ψ')²`, so the
Green-first integrand is
`|∇u|² + u Δu = ψ²·((φ')² + φ φ'') + φ²·((ψ')² + ψ ψ'')`.
Integrating in `θ` first: the second summand's angular factor integrates to `0` by periodicity of
`ψ` (`flatCylinder_angularGreen_periodic_eq_zero`), leaving `((φ')² + φ φ'')·∫₀ᵀ ψ²`; integrating in
`σ` then gives the axial flux `(φ b·φ' b − φ a·φ' a)` by `flatCylinder_radialGreenFirst`.  Hence the
interior integral equals the axial flux difference times `∫₀ᵀ ψ²`.  This is the interior side of
Green's first identity; the θ-direction contributes no boundary term. -/
theorem flatCylinder2D_greenFirst
    (φ φ' φ'' ψ ψ' ψ'' : ℝ → ℝ) (T : ℝ)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hcφ : Continuous φ) (hcφ' : Continuous φ') (hcφ'' : Continuous φ'')
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hcψ : Continuous ψ) (hcψ' : Continuous ψ') (hcψ'' : Continuous ψ'')
    (hψper : ψ 0 = ψ T) (hψ'per : ψ' 0 = ψ' T) :
    (∫ σ in a..b, ∫ θ in (0 : ℝ)..T,
        ((φ' σ * ψ θ) ^ 2 + (φ σ * ψ' θ) ^ 2
          + (φ σ * ψ θ) * (φ'' σ * ψ θ + φ σ * ψ'' θ)))
      = (φ b * φ' b - φ a * φ' a) * (∫ θ in (0 : ℝ)..T, (ψ θ) ^ 2) := by
  -- inner integral in θ, at a fixed σ
  have inner : ∀ σ : ℝ,
      (∫ θ in (0 : ℝ)..T,
          ((φ' σ * ψ θ) ^ 2 + (φ σ * ψ' θ) ^ 2
            + (φ σ * ψ θ) * (φ'' σ * ψ θ + φ σ * ψ'' θ)))
        = ((φ' σ) ^ 2 + φ σ * φ'' σ) * (∫ θ in (0 : ℝ)..T, (ψ θ) ^ 2) := by
    intro σ
    -- rearrange the integrand into two separated pieces
    rw [intervalIntegral.integral_congr
        (g := fun θ => ((φ' σ) ^ 2 + φ σ * φ'' σ) * (ψ θ) ^ 2
          + (φ σ) ^ 2 * ((ψ' θ) ^ 2 + ψ θ * ψ'' θ))
        (fun θ _ => by ring)]
    have hI1 : IntervalIntegrable
        (fun θ => ((φ' σ) ^ 2 + φ σ * φ'' σ) * (ψ θ) ^ 2) volume 0 T :=
      (by fun_prop : Continuous fun θ => ((φ' σ) ^ 2 + φ σ * φ'' σ) * (ψ θ) ^ 2).intervalIntegrable
        0 T
    have hI2 : IntervalIntegrable
        (fun θ => (φ σ) ^ 2 * ((ψ' θ) ^ 2 + ψ θ * ψ'' θ)) volume 0 T :=
      (by fun_prop :
        Continuous fun θ => (φ σ) ^ 2 * ((ψ' θ) ^ 2 + ψ θ * ψ'' θ)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      flatCylinder_angularGreen_periodic_eq_zero T ψ ψ' ψ'' hψ hψ' hcψ hcψ' hcψ'' hψper hψ'per]
    ring
  -- outer integral in σ
  rw [intervalIntegral.integral_congr (fun σ _ => inner σ),
    intervalIntegral.integral_mul_const,
    flatCylinder_radialGreenFirst φ φ' φ'' hφ hφ' hcφ hcφ' hcφ'']

/-! ## 3. The 2-D Green second identity (iterated integral) -/

/-- **Green's second identity on `[a,b] × [0,T]`, iterated form**, for two separated harmonic-type
fields `u(σ,θ) = φ(σ)·ψ(θ)` and `v(σ,θ) = χ(σ)·η(θ)`.

`u Δv − v Δu = ψη·(φ χ'' − χ φ'') + φχ·(ψ η'' − η ψ'')`.  The second summand's angular factor
integrates to `0` by periodicity of `ψ, η` (`flatCylinder_angularGreenSecond_periodic_eq_zero`),
leaving the axial Wronskian `(φ χ'' − χ φ'')` integrated against `∫₀ᵀ ψη`; the axial integral is the
boundary Wronskian by `flatCylinder_radialGreenSecond`. -/
theorem flatCylinder2D_greenSecond
    (φ φ' φ'' χ χ' χ'' ψ ψ' ψ'' η η' η'' : ℝ → ℝ) (T : ℝ)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hχ : ∀ x, HasDerivAt χ (χ' x) x) (hχ' : ∀ x, HasDerivAt χ' (χ'' x) x)
    (hcφ : Continuous φ) (hcφ'' : Continuous φ'')
    (hcχ : Continuous χ) (hcχ'' : Continuous χ'')
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hη : ∀ x, HasDerivAt η (η' x) x) (hη' : ∀ x, HasDerivAt η' (η'' x) x)
    (hcψ : Continuous ψ) (hcψ'' : Continuous ψ'')
    (hcη : Continuous η) (hcη'' : Continuous η'')
    (hψper : ψ 0 = ψ T) (hψ'per : ψ' 0 = ψ' T)
    (hηper : η 0 = η T) (hη'per : η' 0 = η' T) :
    (∫ σ in a..b, ∫ θ in (0 : ℝ)..T,
        ((φ σ * ψ θ) * (χ'' σ * η θ + χ σ * η'' θ)
          - (χ σ * η θ) * (φ'' σ * ψ θ + φ σ * ψ'' θ)))
      = ((φ b * χ' b - χ b * φ' b) - (φ a * χ' a - χ a * φ' a))
        * (∫ θ in (0 : ℝ)..T, ψ θ * η θ) := by
  have inner : ∀ σ : ℝ,
      (∫ θ in (0 : ℝ)..T,
          ((φ σ * ψ θ) * (χ'' σ * η θ + χ σ * η'' θ)
            - (χ σ * η θ) * (φ'' σ * ψ θ + φ σ * ψ'' θ)))
        = (φ σ * χ'' σ - χ σ * φ'' σ) * (∫ θ in (0 : ℝ)..T, ψ θ * η θ) := by
    intro σ
    rw [intervalIntegral.integral_congr
        (g := fun θ => (φ σ * χ'' σ - χ σ * φ'' σ) * (ψ θ * η θ)
          + (φ σ * χ σ) * (ψ θ * η'' θ - η θ * ψ'' θ))
        (fun θ _ => by ring)]
    have hI1 : IntervalIntegrable
        (fun θ => (φ σ * χ'' σ - χ σ * φ'' σ) * (ψ θ * η θ)) volume 0 T :=
      (by fun_prop :
        Continuous fun θ => (φ σ * χ'' σ - χ σ * φ'' σ) * (ψ θ * η θ)).intervalIntegrable 0 T
    have hI2 : IntervalIntegrable
        (fun θ => (φ σ * χ σ) * (ψ θ * η'' θ - η θ * ψ'' θ)) volume 0 T :=
      (by fun_prop :
        Continuous fun θ => (φ σ * χ σ) * (ψ θ * η'' θ - η θ * ψ'' θ)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      flatCylinder_angularGreenSecond_periodic_eq_zero T ψ ψ' ψ'' η η' η''
        hψ hψ' hη hη' hcψ hcψ'' hcη hcη'' hψper hψ'per hηper hη'per]
    ring
  rw [intervalIntegral.integral_congr (fun σ _ => inner σ),
    intervalIntegral.integral_mul_const,
    flatCylinder_radialGreenSecond φ φ' φ'' χ χ' χ'' hφ hφ' hχ hχ' hcφ hcφ'' hcχ hcχ'']

/-! ## 4. The 2-D Green first identity, as a genuine product-measure integral -/

/-- **Green's first identity on the rectangle as a honest product-measure integral.**

The same statement as `flatCylinder2D_greenFirst`, but the left side is the genuine 2-D integral
`∫ z in (Ioc a b) ×ˢ (Ioc 0 T), … ∂(volume.prod volume)`.  It is reduced to the iterated form by
`MeasureTheory.setIntegral_prod` (Fubini), whose integrability side-goal is discharged by
continuity of the integrand on the compact rectangle `Icc a b × Icc 0 T`. -/
theorem flatCylinder2D_greenFirst_setIntegral
    (φ φ' φ'' ψ ψ' ψ'' : ℝ → ℝ) (T : ℝ) (hab : a ≤ b) (hT : (0 : ℝ) ≤ T)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hcφ : Continuous φ) (hcφ' : Continuous φ') (hcφ'' : Continuous φ'')
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hcψ : Continuous ψ) (hcψ' : Continuous ψ') (hcψ'' : Continuous ψ'')
    (hψper : ψ 0 = ψ T) (hψ'per : ψ' 0 = ψ' T) :
    (∫ z in (Set.Ioc a b) ×ˢ (Set.Ioc (0 : ℝ) T),
        ((φ' z.1 * ψ z.2) ^ 2 + (φ z.1 * ψ' z.2) ^ 2
          + (φ z.1 * ψ z.2) * (φ'' z.1 * ψ z.2 + φ z.1 * ψ'' z.2))
        ∂(volume.prod volume))
      = (φ b * φ' b - φ a * φ' a) * (∫ θ in (0 : ℝ)..T, (ψ θ) ^ 2) := by
  set F : ℝ × ℝ → ℝ := fun z =>
    (φ' z.1 * ψ z.2) ^ 2 + (φ z.1 * ψ' z.2) ^ 2
      + (φ z.1 * ψ z.2) * (φ'' z.1 * ψ z.2 + φ z.1 * ψ'' z.2) with hF
  have hcont : Continuous F := by rw [hF]; fun_prop
  -- integrable on the compact rectangle, hence on its `Ioc × Ioc` subset
  have hcompact : IsCompact ((Set.Icc a b) ×ˢ (Set.Icc (0 : ℝ) T)) :=
    (isCompact_Icc).prod (isCompact_Icc)
  have hIntC : IntegrableOn F ((Set.Icc a b) ×ˢ (Set.Icc (0 : ℝ) T)) (volume.prod volume) :=
    hcont.continuousOn.integrableOn_compact hcompact
  have hsub : (Set.Ioc a b) ×ˢ (Set.Ioc (0 : ℝ) T)
      ⊆ (Set.Icc a b) ×ˢ (Set.Icc (0 : ℝ) T) :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hInt : IntegrableOn F ((Set.Ioc a b) ×ˢ (Set.Ioc (0 : ℝ) T)) (volume.prod volume) :=
    hIntC.mono_set hsub
  rw [setIntegral_prod F hInt]
  -- convert the two `Ioc` integrals back to interval integrals
  have hconv : (∫ x in Set.Ioc a b, ∫ y in Set.Ioc (0 : ℝ) T, F (x, y)) =
      ∫ σ in a..b, ∫ θ in (0 : ℝ)..T, F (σ, θ) := by
    rw [← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_congr ?_
    intro σ _
    exact (intervalIntegral.integral_of_le hT).symm
  rw [hconv]
  simpa [hF] using
    flatCylinder2D_greenFirst φ φ' φ'' ψ ψ' ψ'' T hφ hφ' hcφ hcφ' hcφ''
      hψ hψ' hcψ hcψ' hcψ'' hψper hψ'per

/-! ## 5. Non-vacuity: the actual cylinder harmonic `e^{-σ} cos θ` -/

/-- Second-derivative data for `θ ↦ cos θ`: `cos' = -sin`, `cos'' = -cos`. -/
theorem hasDerivAt_negSin (x : ℝ) :
    HasDerivAt (fun θ : ℝ => -Real.sin θ) (-(Real.cos x)) x :=
  (Real.hasDerivAt_sin x).neg

/-- **The 2-D Green first identity is not vacuous.**  Its hypotheses are met by the genuine cylinder
harmonic `u(σ,θ) = e^{-σ} cos θ` (radial factor `φ = e^{-σ}` with `φ' = -e^{-σ}`, `φ'' = e^{-σ}`;
angular factor `ψ = cos` with `ψ' = -sin`, `ψ'' = -cos`, `2π`-periodic in value and derivative).  It
computes the actual axial flux of that harmonic across `σ = a` and `σ = b`. -/
theorem flatCylinder2D_greenFirst_mode (a b : ℝ) :
    (∫ σ in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((-(Real.exp (-σ))) * Real.cos θ) ^ 2
          + (Real.exp (-σ) * (-Real.sin θ)) ^ 2
          + (Real.exp (-σ) * Real.cos θ)
            * (Real.exp (-σ) * Real.cos θ + Real.exp (-σ) * (-Real.cos θ))))
      = (Real.exp (-b) * (-(Real.exp (-b))) - Real.exp (-a) * (-(Real.exp (-a))))
        * (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2) :=
  flatCylinder2D_greenFirst
    (fun σ => Real.exp (-σ)) (fun σ => -(Real.exp (-σ))) (fun σ => Real.exp (-σ))
    (fun θ => Real.cos θ) (fun θ => -Real.sin θ) (fun θ => -Real.cos θ)
    (2 * Real.pi)
    hasDerivAt_expNeg
    (fun x => by have h := (hasDerivAt_expNeg x).neg; rwa [neg_neg] at h)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x => Real.hasDerivAt_cos x)
    hasDerivAt_negSin
    (by fun_prop) (by fun_prop) (by fun_prop)
    (by rw [Real.cos_zero, Real.cos_two_pi])
    (by rw [Real.sin_zero, Real.sin_two_pi])

/-! ## Guarded axiom checks -/

/-- info: 'SteklovLean.FlatCylinderGreen2D.flatCylinder_angularGreenSecond_periodic_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatCylinder_angularGreenSecond_periodic_eq_zero

/-- info: 'SteklovLean.FlatCylinderGreen2D.flatCylinder2D_greenFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatCylinder2D_greenFirst

/-- info: 'SteklovLean.FlatCylinderGreen2D.flatCylinder2D_greenSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatCylinder2D_greenSecond

/-- info: 'SteklovLean.FlatCylinderGreen2D.flatCylinder2D_greenFirst_setIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatCylinder2D_greenFirst_setIntegral

/-- info: 'SteklovLean.FlatCylinderGreen2D.hasDerivAt_negSin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_negSin

/-- info: 'SteklovLean.FlatCylinderGreen2D.flatCylinder2D_greenFirst_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatCylinder2D_greenFirst_mode

end SteklovLean.FlatCylinderGreen2D
