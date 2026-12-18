module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidFourierSynthesis
public import SteklovLean.EndDecay
public import SteklovLean.FlatEndDataMap

@[expose] public section

/-!
# Radial-direction harmonic identification and the 2-D separated-mode assembly

**Scope, stated before any declaration.**  `SteklovLean.CatenoidFourierSynthesis` supplied the
*angular* half of the rows 5–8 shared residual: on the conformal cylinder's circle factor
`S¹ = AddCircle (2π)` the separated angular harmonic modes (the Fourier characters `fourier n`) are
`L²`-complete and synthesise every angular datum (`catenoid_angular_hasSum`,
`catenoidAngularHilbertBasis`).  The residual it explicitly left open (its "What I did NOT do"
section) is the **radial** half: the radial ODE `R'' = n²R` on the longitudinal `σ`-line, its
weighted-`L²`/decay theory, the characterization of the admissible separated radial profiles per
frequency `n`, and the assembly of the full 2-D separated-mode harmonic object as a Hilbert sum over
modes of `(radial profile) ⊗ (angular Fourier character)`.

This file closes that named radial half, staying on the derived-conformal-factor route (Part A/D of
`CatenoidHarmonicEndData`); it does not reopen the Mathlib `arccosh` large-argument asymptotic gap.

* **Radial ODE on the `σ`-line.**  The frequency-`n` radial equation `R'' = n²R` is exactly
  `CrossSection.Solves n` (the flat-cylinder model equation), which the derived conformal factor
  `cosh²σ` makes coincide with the catenoid Laplace–Beltrami radial operator `catModeRadial n`
  (Part D hook): `catRadialSolutions n` is the genuine per-frequency radial solution space, a
  `Submodule` of `ℝ → ℝ`, characterized against `catModeRadial` and `CatenoidSolves`
  (`mem_catRadialSolutions_iff_catModeRadial`, `mem_catRadialSolutions_iff_catenoidSolves`) and
  inhabited by the honest growing/decaying exponentials `exp(±nσ)`.
* **Weighted-`L²`/decay admissibility.**  For `n > 0`, a frequency-`n` radial solution that lies in a
  weighted space `L²_δ` with `-n < δ < n` is forced to be the pure decaying exponential
  `σ ↦ R(0)·exp(-nσ)` (`catRadial_admissible_eq`, reusing `CrossSection.unique_solution`): the unique
  admissible separated radial profile of frequency `n`, pinned by its boundary value.
* **2-D assembly as a Hilbert sum over modes.**  A 2-D field is a radial family of angular `L²` data
  `F : ℝ → angularL2`; its radial profile at frequency `n` is `fieldRadialProfile F n = fourierCoeff
  (F ·) n`.  At each `σ` the angular slice `F σ` is the `L²`-`HasSum` of `(radial profile at σ) ⊗
  (angular Fourier character n)` (`field_hasSum_radialProfile`, reusing `catenoid_angular_hasSum`).
  The field is *separated-harmonic* (`IsSeparatedHarmonic`) when every radial profile solves the
  frequency-`n` radial ODE; `separatedHarmonic_assembly` packages the two halves — angular Hilbert
  sum + radial `catModeRadial`-annihilation.  A single genuine mode `(radial)⊗(fourier n₀)`
  (`separatedModeField`) is separated-harmonic exactly when its radial profile solves the ODE
  (`isSeparatedHarmonic_separatedModeField`); the decaying exponential gives a concrete nonzero
  witness (`isSeparatedHarmonic_decayMode`), so the object is non-vacuous.

**LIMITATION (the exact remaining residual, before the results).**  This identifies the separated
2-D harmonic object mode-by-mode (radial ODE per frequency) and its angular Hilbert-sum synthesis; it
does **not** prove the analytic pieces that remain each row's own: the topology/boundedness of the
coefficient-extraction functionals (field 5), the geometric cut-flux integral and its limit
(field 6), and a full weak-`W²·²` global regularity theory.  Rows 5–8 therefore stay `reduction`;
this file narrows their shared residual by removing the radial-identification and 2-D-assembly gaps.
-/

open Real Complex MeasureTheory AddCircle
open scoped Real

noncomputable section

namespace SteklovLean.CatenoidRadialHarmonic

open SteklovLean.CatenoidHarmonicEndData
open SteklovLean.CatenoidFourierSynthesis
open SteklovLean.CylindricalEnd.CrossSection (Solves unique_solution)
open SteklovLean.HalfLine (InWeighted)

/-! ## Part R1 — the radial ODE `R'' = n²R` on the `σ`-line as a per-frequency solution space -/

/-- **The frequency-`n` radial solution space on the `σ`-line.**  Its carrier is the set of radial
profiles solving the separated-mode radial ODE `R'' = n²R`, i.e. `CrossSection.Solves n` — the
flat-cylinder model equation which, by the derived conformal factor `cosh²σ` (Part A/D), coincides
with the catenoid Laplace–Beltrami radial operator `catModeRadial n`.  A genuine `ℝ`-submodule of
`ℝ → ℝ` (closed under the model operations `solves_zero`/`solves_add`/`solves_smul`). -/
def catRadialSolutions (n : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {R | Solves n R}
  zero_mem' := SteklovLean.FlatEndDataMap.solves_zero n
  add_mem' := fun hu hv => SteklovLean.FlatEndDataMap.solves_add hu hv
  smul_mem' := fun _ _ hu => SteklovLean.FlatEndDataMap.solves_smul hu

@[simp] theorem mem_catRadialSolutions {n : ℝ} {R : ℝ → ℝ} :
    R ∈ catRadialSolutions n ↔ Solves n R := Iff.rfl

/-- A radial profile lies in the frequency-`n` radial solution space iff it is `C¹`-with-`C¹`
derivative and the catenoid radial operator `catModeRadial` (Part D hook) vanishes identically: the
radial ODE `R'' = n²R` is exactly the vanishing of the geometric radial operator. -/
theorem mem_catRadialSolutions_iff_catModeRadial {n : ℝ} {R : ℝ → ℝ} :
    R ∈ catRadialSolutions n ↔
      Differentiable ℝ R ∧ Differentiable ℝ (deriv R) ∧ ∀ σ, catModeRadial n R σ = 0 := by
  rw [mem_catRadialSolutions]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun σ => (catModeRadial_eq_zero_iff n R σ).mpr (h3 σ)⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun σ => (catModeRadial_eq_zero_iff n R σ).mp (h3 σ)⟩⟩

/-- The frequency-`n` radial solution space is exactly the catenoid separated-harmonic radial
condition `CatenoidSolves n` (Part D), via the conformal-factor equivalence `catenoidSolves_iff_solves`. -/
theorem mem_catRadialSolutions_iff_catenoidSolves {n : ℝ} {R : ℝ → ℝ} :
    R ∈ catRadialSolutions n ↔ CatenoidSolves n R :=
  mem_catRadialSolutions.trans (catenoidSolves_iff_solves n R).symm

/-- **Non-vacuity, decaying branch.**  The decaying exponential `σ ↦ exp(-nσ)` is a genuine
frequency-`n` radial solution. -/
theorem expNeg_mem_catRadialSolutions (n : ℝ) :
    (fun σ => Real.exp (-n * σ)) ∈ catRadialSolutions n :=
  SteklovLean.EndDecay.solves_expNeg n

/-- **Non-vacuity, growing branch.**  The growing exponential `σ ↦ exp(nσ)` is a genuine
frequency-`n` radial solution. -/
theorem expPos_mem_catRadialSolutions (n : ℝ) :
    (fun σ => Real.exp (n * σ)) ∈ catRadialSolutions n :=
  SteklovLean.FlatEndDataMap.solves_expPos n

/-! ## Part R2 — weighted-`L²`/decay: the admissible radial profile per frequency -/

/-- **The admissible separated radial profile per frequency (weighted-`L²`/decay theory).**  For
`n > 0`, a frequency-`n` radial solution that lies in a weighted space `L²_δ` with `-n < δ < n` is
forced to be the pure decaying exponential `σ ↦ R(0)·exp(-nσ)` — the unique admissible separated
radial profile of frequency `n`, its Cauchy data pinned by its boundary value.  This is the radial
decay theory the residual named; it reuses `CrossSection.unique_solution`. -/
theorem catRadial_admissible_eq {n δ : ℝ} (hn : 0 < n) (h1 : -n < δ) (h2 : δ < n)
    {R : ℝ → ℝ} (hR : R ∈ catRadialSolutions n) (hmem : InWeighted δ R) :
    ∀ σ, R σ = R 0 * Real.exp (-n * σ) :=
  unique_solution hn h1 h2 (mem_catRadialSolutions.mp hR) hmem

/-! ## Part R3 — a genuine catenoid null-mode: (radial solution) ⊗ (angular character)

On the derived conformal factor `cosh²σ` the catenoid Laplace–Beltrami operator annihilates the
separated mode `(radial profile) ⊗ (angular character)` exactly when the radial profile solves the
frequency-`n` radial ODE.  Combining Part R1 with Part D's `catLapSeparated_angularCos/Sin`. -/

/-- A radial solution tensored with the real angular character `cos(nθ)` is a genuine catenoid
Laplace–Beltrami null-mode: `Δ_g (R·cos(n·)) = 0` pointwise. -/
theorem catLapSeparated_cos_eq_zero {n : ℝ} {R : ℝ → ℝ} (hR : R ∈ catRadialSolutions n) (σ θ : ℝ) :
    catLapSeparated R (fun θ => Real.cos (n * θ)) σ θ = 0 := by
  rw [catLapSeparated_angularCos, (mem_catRadialSolutions_iff_catModeRadial.mp hR).2.2 σ, zero_mul]

/-- A radial solution tensored with the real angular character `sin(nθ)` is a genuine catenoid
Laplace–Beltrami null-mode: `Δ_g (R·sin(n·)) = 0` pointwise. -/
theorem catLapSeparated_sin_eq_zero {n : ℝ} {R : ℝ → ℝ} (hR : R ∈ catRadialSolutions n) (σ θ : ℝ) :
    catLapSeparated R (fun θ => Real.sin (n * θ)) σ θ = 0 := by
  rw [catLapSeparated_angularSin, (mem_catRadialSolutions_iff_catModeRadial.mp hR).2.2 σ, zero_mul]

/-! ## Part R4 — the 2-D separated-mode harmonic object as a Hilbert sum over modes -/

/-- The **radial profile of a 2-D field at angular frequency `n`**: the `n`-th angular Fourier
coefficient of the angular slice `F σ`, as a (complex-valued) function of the longitudinal coordinate
`σ`.  It is the coefficient appearing in the angular Hilbert-sum synthesis of `F σ`. -/
def fieldRadialProfile (F : ℝ → angularL2) (n : ℤ) (σ : ℝ) : ℂ := fourierCoeff (⇑(F σ)) n

/-- **Hilbert-sum synthesis of a 2-D field.**  At each longitudinal `σ` the angular slice `F σ` is
the `L²`-`HasSum` of its separated modes `(radial profile at σ) ⊗ (angular Fourier character n)` —
i.e. the 2-D field is assembled slice-by-slice as a Hilbert sum over frequency of
radial-profile-times-angular-character, reusing the landed angular synthesis `catenoid_angular_hasSum`. -/
theorem field_hasSum_radialProfile (F : ℝ → angularL2) (σ : ℝ) :
    HasSum (fun n : ℤ => fieldRadialProfile F n σ • angularSeparatedMode n) (F σ) :=
  catenoid_angular_hasSum (F σ)

/-- The genuine single-frequency 2-D field `σ ↦ R(σ)·(angular character n₀)`: a real radial profile
`R` tensored with the separated angular mode of frequency `n₀`. -/
def separatedModeField (n₀ : ℤ) (R : ℝ → ℝ) : ℝ → angularL2 :=
  fun σ => (R σ : ℂ) • angularSeparatedMode n₀

/-- The radial profile of the single-mode field `separatedModeField n₀ R` at frequency `n` is
`R(σ)` at `n = n₀` and `0` elsewhere: the angular Fourier coefficients of a single character are the
Kronecker delta, so the field's only radial profile is `R` at its own frequency. -/
theorem fieldRadialProfile_separatedModeField (n₀ : ℤ) (R : ℝ → ℝ) (n : ℤ) (σ : ℝ) :
    fieldRadialProfile (separatedModeField n₀ R) n σ = if n = n₀ then (R σ : ℂ) else 0 := by
  have h1 : fieldRadialProfile (separatedModeField n₀ R) n σ
      = (R σ : ℂ) • fourierCoeff (⇑(angularSeparatedMode n₀)) n := by
    unfold fieldRadialProfile separatedModeField
    rw [fourierCoeff_congr_ae (Lp.coeFn_smul (R σ : ℂ) (angularSeparatedMode n₀)),
      fourierCoeff.const_smul]
  have h2 : fourierCoeff (⇑(angularSeparatedMode n₀)) n = if n = n₀ then (1 : ℂ) else 0 := by
    have e : fourierCoeff (⇑(angularSeparatedMode n₀)) = fourierCoeff (⇑(fourier n₀)) :=
      fourierCoeff_congr_ae (coeFn_fourierLp (T := catAngularPeriod) 2 n₀)
    rw [e, fourierCoeff_fourier, Pi.single_apply]
  rw [h1, h2, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- **A 2-D field is separated-harmonic** iff every radial profile — the real and imaginary parts of
its angular Fourier coefficient of frequency `n` — solves the frequency-`n` radial ODE `R'' = n²R`.
This is the radial-direction harmonic condition: with the angular Hilbert-sum synthesis
(`field_hasSum_radialProfile`) it identifies the full 2-D separated-mode harmonic object. -/
def IsSeparatedHarmonic (F : ℝ → angularL2) : Prop :=
  ∀ n : ℤ, (fun σ => (fieldRadialProfile F n σ).re) ∈ catRadialSolutions (n : ℝ) ∧
    (fun σ => (fieldRadialProfile F n σ).im) ∈ catRadialSolutions (n : ℝ)

/-- **A single genuine catenoid mode is separated-harmonic.**  If the real radial profile `R` solves
the frequency-`n₀` radial ODE, the 2-D field `σ ↦ R(σ)·(angular character n₀)` is separated-harmonic:
its only nonzero radial profile is `R` at frequency `n₀`, which solves the ODE by hypothesis; every
other frequency's radial profile is `0`. -/
theorem isSeparatedHarmonic_separatedModeField {n₀ : ℤ} {R : ℝ → ℝ}
    (hR : R ∈ catRadialSolutions (n₀ : ℝ)) :
    IsSeparatedHarmonic (separatedModeField n₀ R) := by
  intro n
  have hprof : ∀ σ, fieldRadialProfile (separatedModeField n₀ R) n σ
      = if n = n₀ then (R σ : ℂ) else 0 := fun σ => fieldRadialProfile_separatedModeField n₀ R n σ
  rcases eq_or_ne n n₀ with heq | hne
  · have hre : (fun σ => (fieldRadialProfile (separatedModeField n₀ R) n σ).re) = R := by
      funext σ; rw [hprof σ, heq]; simp
    have him : (fun σ => (fieldRadialProfile (separatedModeField n₀ R) n σ).im) = fun _ => 0 := by
      funext σ; rw [hprof σ, heq]; simp
    exact ⟨by rw [hre, heq]; exact hR, by rw [him]; exact (catRadialSolutions (n : ℝ)).zero_mem⟩
  · have hzero : ∀ σ, fieldRadialProfile (separatedModeField n₀ R) n σ = 0 := by
      intro σ; rw [hprof σ]; simp [hne]
    have hre : (fun σ => (fieldRadialProfile (separatedModeField n₀ R) n σ).re) = fun _ => 0 := by
      funext σ; rw [hzero σ]; simp
    have him : (fun σ => (fieldRadialProfile (separatedModeField n₀ R) n σ).im) = fun _ => 0 := by
      funext σ; rw [hzero σ]; simp
    exact ⟨by rw [hre]; exact (catRadialSolutions (n : ℝ)).zero_mem,
      by rw [him]; exact (catRadialSolutions (n : ℝ)).zero_mem⟩

/-- **Concrete nonzero witness.**  The decaying single mode `σ ↦ exp(-n₀σ)·(angular character n₀)`
is a genuine separated-harmonic 2-D field, so `IsSeparatedHarmonic` is non-vacuous. -/
theorem isSeparatedHarmonic_decayMode (n₀ : ℤ) :
    IsSeparatedHarmonic (separatedModeField n₀ (fun σ => Real.exp (-(n₀ : ℝ) * σ))) :=
  isSeparatedHarmonic_separatedModeField (expNeg_mem_catRadialSolutions _)

/-- **The 2-D separated-mode harmonic object.**  A separated-harmonic 2-D field is completely
assembled from its separated modes: (i) at each `σ` its angular slice is the Hilbert sum over
frequency of `(radial profile) ⊗ (angular Fourier character)` (reusing `catenoid_angular_hasSum`),
and (ii) each radial profile (real/imag parts) is annihilated by the catenoid Laplace–Beltrami radial
operator `catModeRadial` of its frequency — the radial-direction identification on the derived
conformal factor `cosh²σ`.  This is the full 2-D identification connecting the radial ODE theory to
the already-landed angular synthesis. -/
theorem separatedHarmonic_assembly {F : ℝ → angularL2} (hF : IsSeparatedHarmonic F) :
    (∀ σ, HasSum (fun n : ℤ => fieldRadialProfile F n σ • angularSeparatedMode n) (F σ)) ∧
      (∀ n : ℤ, ∀ σ, catModeRadial (n : ℝ) (fun σ => (fieldRadialProfile F n σ).re) σ = 0 ∧
        catModeRadial (n : ℝ) (fun σ => (fieldRadialProfile F n σ).im) σ = 0) := by
  refine ⟨fun σ => field_hasSum_radialProfile F σ, fun n σ => ?_⟩
  obtain ⟨hre, him⟩ := hF n
  exact ⟨(mem_catRadialSolutions_iff_catModeRadial.mp hre).2.2 σ,
    (mem_catRadialSolutions_iff_catModeRadial.mp him).2.2 σ⟩

/-- **`paper1_catenoid_radial_harmonic_assembly` (radial half of the rows 5–8 residual).**  The
separated-mode 2-D harmonic object is identified: every genuine radial solution tensored with an
angular Fourier character yields a separated-harmonic field, and every separated-harmonic field is
the angular Hilbert sum of its `(radial profile) ⊗ (angular character)` modes.

LIMITATION: mode-by-mode radial ODE + angular Hilbert-sum synthesis; the extraction-map topology
(field 5), the geometric cut-flux integral and its limit (field 6), and a full weak-`W²·²` global
regularity theory remain each row's own residual, so no row is promoted to `proved` here. -/
theorem paper1_catenoid_radial_harmonic_assembly :
    (∀ (n₀ : ℤ) (R : ℝ → ℝ), R ∈ catRadialSolutions (n₀ : ℝ) →
        IsSeparatedHarmonic (separatedModeField n₀ R)) ∧
      (∀ F : ℝ → angularL2, IsSeparatedHarmonic F →
        ∀ σ, HasSum (fun n : ℤ => fieldRadialProfile F n σ • angularSeparatedMode n) (F σ)) :=
  ⟨fun _ _ hR => isSeparatedHarmonic_separatedModeField hR,
    fun _ hF => (separatedHarmonic_assembly hF).1⟩

end SteklovLean.CatenoidRadialHarmonic

section AxiomCheck

/-- info: 'SteklovLean.CatenoidRadialHarmonic.catRadialSolutions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.catRadialSolutions

/-- info: 'SteklovLean.CatenoidRadialHarmonic.mem_catRadialSolutions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.mem_catRadialSolutions

/-- info: 'SteklovLean.CatenoidRadialHarmonic.mem_catRadialSolutions_iff_catModeRadial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.mem_catRadialSolutions_iff_catModeRadial

/-- info: 'SteklovLean.CatenoidRadialHarmonic.mem_catRadialSolutions_iff_catenoidSolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.mem_catRadialSolutions_iff_catenoidSolves

/-- info: 'SteklovLean.CatenoidRadialHarmonic.expNeg_mem_catRadialSolutions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.expNeg_mem_catRadialSolutions

/-- info: 'SteklovLean.CatenoidRadialHarmonic.expPos_mem_catRadialSolutions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.expPos_mem_catRadialSolutions

/-- info: 'SteklovLean.CatenoidRadialHarmonic.catRadial_admissible_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.catRadial_admissible_eq

/-- info: 'SteklovLean.CatenoidRadialHarmonic.catLapSeparated_cos_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.catLapSeparated_cos_eq_zero

/-- info: 'SteklovLean.CatenoidRadialHarmonic.catLapSeparated_sin_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.catLapSeparated_sin_eq_zero

/-- info: 'SteklovLean.CatenoidRadialHarmonic.fieldRadialProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.fieldRadialProfile

/-- info: 'SteklovLean.CatenoidRadialHarmonic.field_hasSum_radialProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.field_hasSum_radialProfile

/-- info: 'SteklovLean.CatenoidRadialHarmonic.separatedModeField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.separatedModeField

/-- info: 'SteklovLean.CatenoidRadialHarmonic.fieldRadialProfile_separatedModeField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.fieldRadialProfile_separatedModeField

/-- info: 'SteklovLean.CatenoidRadialHarmonic.IsSeparatedHarmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.IsSeparatedHarmonic

/-- info: 'SteklovLean.CatenoidRadialHarmonic.isSeparatedHarmonic_separatedModeField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.isSeparatedHarmonic_separatedModeField

/-- info: 'SteklovLean.CatenoidRadialHarmonic.isSeparatedHarmonic_decayMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.isSeparatedHarmonic_decayMode

/-- info: 'SteklovLean.CatenoidRadialHarmonic.separatedHarmonic_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.separatedHarmonic_assembly

/-- info: 'SteklovLean.CatenoidRadialHarmonic.paper1_catenoid_radial_harmonic_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidRadialHarmonic.paper1_catenoid_radial_harmonic_assembly

end AxiomCheck
