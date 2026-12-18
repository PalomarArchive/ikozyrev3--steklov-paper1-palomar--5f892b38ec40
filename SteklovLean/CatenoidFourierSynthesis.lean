module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidHarmonicEndData
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-!
# Fourier synthesis / completeness on the conformal cylinder's angular circle

**Scope, stated before any declaration.**  `SteklovLean.CatenoidHarmonicEndData` builds the genuine
minimal-catenoid *separated*-harmonic-mode theory: from the derived isothermal first fundamental form
`E = G = cosh²σ`, `F = 0` it obtains the conformal factor `λ = cosh²σ` and, by 2-D conformal
invariance, the catenoid Laplace–Beltrami separated-mode equation coincides on the nose with the flat
cylinder equation (`catenoid_conformal_harmonic_iff`, `catLapSeparated_eq_catModeRadial`).  The exact
residual flagged there (Parts C, D; ledger rows 5–8) is: the identification of the **full** geometric
harmonic function space with the **L²-span / completion of the separated modes** — Fourier
synthesis / completeness on the conformal cylinder — was not proved.

This file supplies the analytic heart of that residual on the cylinder's **angular** factor.  The
conformal factor `cosh²σ` depends on the longitudinal coordinate `σ` only, so it is *constant along
each angular circle* `{σ} × S¹`; hence on that circle the induced measure is a positive constant
multiple of arclength and the angular `L²` structure is the flat one.  The circle factor of the
conformal cylinder is `S¹ = AddCircle (2π)`, and its `L²` space is `Lp ℂ 2 haarAddCircle`.  The
separated angular harmonic modes are exactly the Fourier characters `fourier n` (angular frequency
`n`, angular eigen-equation `A'' = -n²A`).  We prove:

* the separated angular modes are orthonormal and their `L²`-span (topological closure of the linear
  span) is the **whole** angular `L²` space (`catenoid_angular_fourier_synthesis`) — this is Fourier
  completeness on the conformal cylinder's circle;
* every angular `L²` datum is the `L²`-limit (`HasSum`) of its projections onto the separated modes
  (`catenoid_angular_hasSum`), with Parseval (`catenoid_angular_parseval`) — this is Fourier
  synthesis;
* the concrete real angular characters `cos (nθ)`, `sin (nθ)` satisfy the separated-mode angular
  eigen-equation `A'' = -n²A` (`angularCos_eigen`, `angularSin_eigen`) and therefore feed the
  catenoid Laplace–Beltrami mode reduction of Part D through the *derived* conformal factor
  (`catLapSeparated_angularCos`, `catLapSeparated_angularSin`): a genuine Fourier angular mode is a
  legitimate catenoid separated-harmonic angular factor, on the conformal-factor machinery Part D
  uses.

**LIMITATION (the exact remaining residual, before the results).**  This is *angular* completeness /
synthesis only: it identifies the full angular `L²` space `Lp ℂ 2 haarAddCircle` with the
`L²`-completion of the separated angular modes.  It does **not** build the full two-dimensional
identification: the radial-direction harmonic identification (which separated radial profiles are
admissible, i.e. the radial ODE `R'' = n²R` and its weighted-`L²`/decay theory on the `σ`-line), the
weak-`W²·²` membership of the full harmonic space, the topology/boundedness of the coefficient
extraction functionals (field 5), and the geometric cut-flux integral and its limit (field 6) are
NOT constructed here.  Consequently rows 5–8 are *not* promoted to `proved` by this file; the angular
synthesis narrows their shared residual to the radial identification plus each row's own residual.
-/

open Real Complex MeasureTheory AddCircle
open scoped Real ENNReal

noncomputable section

namespace SteklovLean.CatenoidFourierSynthesis

open SteklovLean.CatenoidHarmonicEndData

/-- The angular period of the conformal cylinder's circle factor: the catenoid's angular coordinate
`θ` ranges over `S¹` of circumference `2π`. -/
abbrev catAngularPeriod : ℝ := 2 * Real.pi

instance catAngularPeriod_fact : Fact (0 < catAngularPeriod) :=
  ⟨by have := Real.pi_pos; simp only [catAngularPeriod]; linarith⟩

/-- The **angular `L²` space** on the conformal cylinder's circle factor `S¹ = AddCircle (2π)`.  On
each angular circle `{σ} × S¹` the conformal factor `cosh²σ` is constant, so this flat angular `L²`
is the genuine angular Hilbert space of the catenoid end. -/
abbrev angularL2 : Type := Lp ℂ 2 (haarAddCircle (T := catAngularPeriod))

/-- The **separated angular harmonic modes**: the Fourier characters `fourier n`, viewed as elements
of the angular `L²`.  Character `n` has angular frequency `n` and angular eigen-equation `A'' = -n²A`
(`angularCos_eigen`/`angularSin_eigen` for its real/imaginary parts). -/
abbrev angularSeparatedMode (n : ℤ) : angularL2 := fourierLp (T := catAngularPeriod) 2 n

/-- The separated angular modes are orthonormal in the angular `L²`. -/
theorem angularSeparatedMode_orthonormal : Orthonormal ℂ angularSeparatedMode :=
  orthonormal_fourier

/-- **Fourier completeness on the conformal cylinder's circle (the synthesis residual, angular
half).**  The `L²`-span — the topological closure of the linear span — of the separated angular
harmonic modes is the *entire* angular `L²` space.  This is exactly the completeness statement flagged
as unproved in `CatenoidHarmonicEndData` (Parts C, D), on the cylinder's angular factor.

LIMITATION: angular only; the radial-direction identification of the full harmonic space is not built
here. -/
theorem catenoid_angular_fourier_synthesis :
    (Submodule.span ℂ (Set.range angularSeparatedMode)).topologicalClosure = ⊤ :=
  span_fourierLp_closure_eq_top (by simp)

/-- **Fourier synthesis on the conformal cylinder's circle.**  Every angular `L²` datum `f` is the
`L²`-limit (`HasSum`) of its projections onto the separated angular modes, the projection onto mode
`n` being `fourierCoeff f n • angularSeparatedMode n`.  This synthesises an arbitrary angular datum
from the separated modes. -/
theorem catenoid_angular_hasSum (f : angularL2) :
    HasSum (fun n : ℤ => fourierCoeff (⇑f) n • angularSeparatedMode n) f :=
  hasSum_fourier_series_L2 f

/-- **Parseval on the conformal cylinder's circle.**  The angular `L²` norm of a datum is recovered
from the squared moduli of its separated-mode coefficients — the isometry underlying the synthesis. -/
theorem catenoid_angular_parseval (f : angularL2) :
    ∑' n : ℤ, ‖fourierCoeff (⇑f) n‖ ^ 2
      = ∫ θ : AddCircle catAngularPeriod, ‖f θ‖ ^ 2 ∂haarAddCircle :=
  tsum_sq_fourierCoeff f

/-- The separated angular harmonic modes assembled as a **Hilbert basis** of the angular `L²` space:
the isometric identification of the full angular `L²` with `ℓ²(ℤ)` of separated-mode coefficients. -/
def catenoidAngularHilbertBasis : HilbertBasis ℤ ℂ angularL2 :=
  fourierBasis

/-! ### Bridge to Part D: real angular characters are catenoid separated-harmonic angular factors

The real characters `cos (nθ)`, `sin (nθ)` are the real/imaginary parts of `fourier n`.  We show they
satisfy the separated-mode angular eigen-equation `A'' = -n²A` used throughout Parts B–D, hence — via
the *derived* conformal factor `cosh²σ` — feed the catenoid Laplace–Beltrami mode reduction
`catLapSeparated_eq_catModeRadial`.  This links Fourier synthesis to the conformal-factor machinery.
-/

theorem hasDerivAt_cos_angular (n θ : ℝ) :
    HasDerivAt (fun θ => Real.cos (n * θ)) (-(n * Real.sin (n * θ))) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => n * θ) n θ := by
    simpa using (hasDerivAt_id θ).const_mul n
  have h := (Real.hasDerivAt_cos (n * θ)).comp θ h1
  have he : -Real.sin (n * θ) * n = -(n * Real.sin (n * θ)) := by ring
  rw [he] at h
  exact h

theorem deriv_cos_angular (n : ℝ) :
    deriv (fun θ => Real.cos (n * θ)) = fun θ => -(n * Real.sin (n * θ)) := by
  funext θ; exact (hasDerivAt_cos_angular n θ).deriv

theorem hasDerivAt_dcos_angular (n θ : ℝ) :
    HasDerivAt (fun θ => -(n * Real.sin (n * θ))) (-n ^ 2 * Real.cos (n * θ)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => n * θ) n θ := by
    simpa using (hasDerivAt_id θ).const_mul n
  have hsin := (Real.hasDerivAt_sin (n * θ)).comp θ h1
  have h := (hsin.const_mul n).neg
  have he : -(n * (Real.cos (n * θ) * n)) = -n ^ 2 * Real.cos (n * θ) := by ring
  rw [he] at h
  exact h

/-- The real angular character `cos (nθ)` solves the separated-mode angular eigen-equation
`A'' = -n²A`. -/
theorem angularCos_eigen (n : ℝ) (θ : ℝ) :
    deriv (deriv (fun θ => Real.cos (n * θ))) θ = -n ^ 2 * Real.cos (n * θ) := by
  rw [deriv_cos_angular n]
  exact (hasDerivAt_dcos_angular n θ).deriv

theorem hasDerivAt_sin_angular (n θ : ℝ) :
    HasDerivAt (fun θ => Real.sin (n * θ)) (n * Real.cos (n * θ)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => n * θ) n θ := by
    simpa using (hasDerivAt_id θ).const_mul n
  have h := (Real.hasDerivAt_sin (n * θ)).comp θ h1
  have he : Real.cos (n * θ) * n = n * Real.cos (n * θ) := by ring
  rw [he] at h
  exact h

theorem deriv_sin_angular (n : ℝ) :
    deriv (fun θ => Real.sin (n * θ)) = fun θ => n * Real.cos (n * θ) := by
  funext θ; exact (hasDerivAt_sin_angular n θ).deriv

theorem hasDerivAt_dsin_angular (n θ : ℝ) :
    HasDerivAt (fun θ => n * Real.cos (n * θ)) (-n ^ 2 * Real.sin (n * θ)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => n * θ) n θ := by
    simpa using (hasDerivAt_id θ).const_mul n
  have hcos := (Real.hasDerivAt_cos (n * θ)).comp θ h1
  have h := hcos.const_mul n
  have he : n * (-Real.sin (n * θ) * n) = -n ^ 2 * Real.sin (n * θ) := by ring
  rw [he] at h
  exact h

/-- The real angular character `sin (nθ)` solves the separated-mode angular eigen-equation
`A'' = -n²A`. -/
theorem angularSin_eigen (n : ℝ) (θ : ℝ) :
    deriv (deriv (fun θ => Real.sin (n * θ))) θ = -n ^ 2 * Real.sin (n * θ) := by
  rw [deriv_sin_angular n]
  exact (hasDerivAt_dsin_angular n θ).deriv

/-- **A Fourier `cos`-mode is a catenoid separated-harmonic angular factor.**  On the derived
conformal factor `cosh²σ` (Part A) the catenoid Laplace–Beltrami operator of `R(σ)·cos(nθ)` factors
as the radial operator `catModeRadial n R` times the angular character — reusing Part D's reduction
with a genuine Fourier angular mode. -/
theorem catLapSeparated_angularCos (R : ℝ → ℝ) (n : ℝ) (σ θ : ℝ) :
    catLapSeparated R (fun θ => Real.cos (n * θ)) σ θ
      = catModeRadial n R σ * Real.cos (n * θ) :=
  catLapSeparated_eq_catModeRadial R (fun θ => Real.cos (n * θ)) n (angularCos_eigen n) σ θ

/-- **A Fourier `sin`-mode is a catenoid separated-harmonic angular factor** (the `sin` companion of
`catLapSeparated_angularCos`). -/
theorem catLapSeparated_angularSin (R : ℝ → ℝ) (n : ℝ) (σ θ : ℝ) :
    catLapSeparated R (fun θ => Real.sin (n * θ)) σ θ
      = catModeRadial n R σ * Real.sin (n * θ) :=
  catLapSeparated_eq_catModeRadial R (fun θ => Real.sin (n * θ)) n (angularSin_eigen n) σ θ

/-- **`paper1_catenoid_fourier_synthesis` (angular synthesis/completeness).**  On the conformal
cylinder's circle factor the separated angular harmonic modes are `L²`-complete (their `L²`-span is
the whole angular `L²` space) and synthesise every angular datum (`HasSum` of the mode projections).

LIMITATION: angular half of the shared residual of ledger rows 5–8; the radial-direction full
harmonic-space identification, weak-`W²·²` membership, extraction topology (field 5), and cut-flux
limit (field 6) are not built, so no row is promoted to `proved` by this. -/
theorem paper1_catenoid_fourier_synthesis :
    (Submodule.span ℂ (Set.range angularSeparatedMode)).topologicalClosure = ⊤ ∧
      ∀ f : angularL2, HasSum (fun n : ℤ => fourierCoeff (⇑f) n • angularSeparatedMode n) f :=
  ⟨catenoid_angular_fourier_synthesis, catenoid_angular_hasSum⟩

end SteklovLean.CatenoidFourierSynthesis

section AxiomCheck

/-- info: 'SteklovLean.CatenoidFourierSynthesis.catAngularPeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.catAngularPeriod

/-- info: 'SteklovLean.CatenoidFourierSynthesis.catAngularPeriod_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.catAngularPeriod_fact

/-- info: 'SteklovLean.CatenoidFourierSynthesis.angularL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.angularL2

/-- info: 'SteklovLean.CatenoidFourierSynthesis.angularSeparatedMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.angularSeparatedMode

/-- info: 'SteklovLean.CatenoidFourierSynthesis.angularSeparatedMode_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.angularSeparatedMode_orthonormal

/-- info: 'SteklovLean.CatenoidFourierSynthesis.catenoid_angular_fourier_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.catenoid_angular_fourier_synthesis

/-- info: 'SteklovLean.CatenoidFourierSynthesis.catenoid_angular_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.catenoid_angular_hasSum

/-- info: 'SteklovLean.CatenoidFourierSynthesis.catenoid_angular_parseval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.catenoid_angular_parseval

/-- info: 'SteklovLean.CatenoidFourierSynthesis.catenoidAngularHilbertBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.catenoidAngularHilbertBasis

/-- info: 'SteklovLean.CatenoidFourierSynthesis.hasDerivAt_cos_angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.hasDerivAt_cos_angular

/-- info: 'SteklovLean.CatenoidFourierSynthesis.deriv_cos_angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.deriv_cos_angular

/-- info: 'SteklovLean.CatenoidFourierSynthesis.hasDerivAt_dcos_angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.hasDerivAt_dcos_angular

/-- info: 'SteklovLean.CatenoidFourierSynthesis.angularCos_eigen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.angularCos_eigen

/-- info: 'SteklovLean.CatenoidFourierSynthesis.hasDerivAt_sin_angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.hasDerivAt_sin_angular

/-- info: 'SteklovLean.CatenoidFourierSynthesis.deriv_sin_angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.deriv_sin_angular

/-- info: 'SteklovLean.CatenoidFourierSynthesis.hasDerivAt_dsin_angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.hasDerivAt_dsin_angular

/-- info: 'SteklovLean.CatenoidFourierSynthesis.angularSin_eigen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.angularSin_eigen

/-- info: 'SteklovLean.CatenoidFourierSynthesis.catLapSeparated_angularCos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.catLapSeparated_angularCos

/-- info: 'SteklovLean.CatenoidFourierSynthesis.catLapSeparated_angularSin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.catLapSeparated_angularSin

/-- info: 'SteklovLean.CatenoidFourierSynthesis.paper1_catenoid_fourier_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidFourierSynthesis.paper1_catenoid_fourier_synthesis

end AxiomCheck
