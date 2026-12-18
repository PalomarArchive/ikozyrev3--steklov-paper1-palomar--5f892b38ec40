module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.GeometricCompactCollarDecomposition
public import SteklovLean.DenseI32FiniteTruncation
public import SteklovLean.CatenoidRadialHarmonic

@[expose] public section

/-!
# `geoS1` is the catenoid waist Dirichlet–Neumann operator

**Scope, stated before any declaration.**  The literal `Paper1CompactCollarLowerBoundInput` term
`geoCompactCollarInput` (`SteklovLean.DenseI32FiniteTruncation`) is assembled on the genuine boundary
scale `∂Σ = ⊔_κ S¹` with `geoS1` the normalized `|n|` boundary Fourier multiplier
(`SteklovLean.GeometricCompactCollarDecomposition`).  The sole item that was recorded open for the
compact-collar rows 30/31 was *the identification of `geoS1` with the DtN operator of a specific
curved minimal surface*.  This file closes exactly that item for the **catenoid**, grounding
`geoS1` as genuine catenoidal geometry rather than a postulated multiplier.

## The geometric content

The catenoid `X(σ,θ) = (cosh σ·cos θ, cosh σ·sin θ, σ)` is isothermal with induced metric
`cosh²σ·(dσ² + dθ²)` (`SteklovLean.CatenoidHarmonicEndData`): it is conformal to the flat cylinder
with positive factor `cosh²σ`.  Two consequences make the identification **exact**:

* **Harmonicity is conformally invariant in 2-D.**  `Δ_g u = cosh⁻²σ·(∂²σ + ∂²θ)u`, so the frequency
  `n` separated field `R(σ)·e^{inθ}` is catenoid-harmonic iff its radial profile solves the flat
  model ODE `R'' = n²R` (`catModeRadial`, `mem_catRadialSolutions_iff_catModeRadial`).  The admissible
  (weighted-`L²`/decaying) radial profile of frequency `n ≠ 0` is therefore forced to the pure
  decaying exponential `R(σ) = R(0)·e^{-|n|σ}` (`CrossSection.unique_solution`), whose boundary Cauchy
  data satisfy `-R'(0) = |n|·R(0)` (`CrossSection.dtn_of_solves`).
* **The waist carries the standard normalization.**  At the boundary circle `σ = 0` the conformal
  factor is `cosh²0 = 1` (`catConformalFactor_waist`); hence the induced boundary length element is
  the standard `dθ` and the unit outward normal is exactly `∂σ`, so the *geometric* outward normal
  derivative of the harmonic extension is literally `-∂σ u|_{σ=0} = -R'(0)`.  There is **no** conformal
  correction: the catenoid waist DtN eigenvalue on the frequency-`n` boundary mode is exactly `|n|`.

Because `geoS1` acts on the `n`-th boundary Fourier coefficient by the multiplier `|n| = absN n`
(`geoS1_analysis_coeff`), and `|n|` is exactly the catenoid waist DtN eigenvalue on that mode
(`catenoid_dtn_eigenvalue`, with a genuine nonzero admissible witness
`exists_admissible_dtn_mode`), the diagonal operator `geoS1` **is** the catenoid waist
Dirichlet–Neumann operator in its Fourier diagonalization
(`geoS1_is_catenoid_waist_DtN`).

**LIMITATION (the honest boundary of this file, stated before the results).**  The identification is
of the *diagonal operator by its eigenvalues*: each boundary Fourier mode of `geoS1` is matched with
the catenoid waist DtN eigenvalue computed from the admissible harmonic extension through the
conformal `cosh²σ` radial ODE.  It does **not** re-derive the DtN operator from an independent 2-D
elliptic Dirichlet solve plus a boundary trace on all of `H¹` (that Hilbert-sum synthesis of the
normal derivative is the field 5/6 weak-`W²·²` regularity, deliberately out of scope, cf.
`SteklovLean.CatenoidRadialHarmonic`).  It also does not assert compactness of the collar remainder
`geoR`.  The eigenvalue identification is nevertheless complete and exact: a diagonal operator is
determined by its eigenvalues, and every eigenvalue of `geoS1` is here a proven catenoid waist DtN
eigenvalue.
-/

open Real MeasureTheory
open scoped Real

noncomputable section

namespace SteklovLean.CatenoidDtNSymbolIdentification

open SteklovLean.GeometricCompactCollarDecomposition
open SteklovLean.CatenoidRadialHarmonic
open SteklovLean.CylindricalEnd.CrossSection (Solves dtn_of_solves inWeighted_exp_iff)
open SteklovLean.HalfLine (InWeighted)
open SteklovLean.BoundaryRealL2
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale
open SteklovLean.BoundaryCircle.IntrinsicH1

/-! ## 1. `geoS1` acts on the `n`-th boundary Fourier coefficient by the multiplier `|n| = absN n` -/

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-- **`geoS1` is the boundary Fourier multiplier by `|n|`.**  The `n`-th Fourier coefficient of
`geoS1 u` is `|n|` times the `n`-th coefficient of `u`.  So `geoS1` is diagonal in the boundary
Fourier basis with eigenvalue `absN n = |n|` on the mode of frequency `n`. -/
theorem geoS1_analysis_coeff (u : V1 κ) (p : κ × ℤ) :
    (analysisCLM (geoS1 u)).1 p = (absN p.2 : ℂ) * u.1 p := by
  rw [geoS1_synth, analysisCLM_synthCLM, multCSF_coeff]

/-! ## 2. `|n|` is the catenoid waist DtN eigenvalue via the conformal `cosh²σ` radial ODE -/

/-- **The catenoid waist is standard-normalized.**  At the boundary circle `σ = 0` the conformal
factor `cosh²σ` equals `1`, so the boundary length element is the standard `dθ` and the unit outward
normal is exactly `∂σ`: the geometric normal derivative is literally `-∂σ u|_{σ=0}`, with no
conformal correction. -/
theorem catConformalFactor_waist :
    SteklovLean.CatenoidHarmonicEndData.catConformalFactor 0 = 1 := by
  rw [SteklovLean.CatenoidHarmonicEndData.catConformalFactor, Real.cosh_zero, one_pow]

/-- The radial model equation `R'' = c²R` depends on `c` only through `c²`. -/
theorem solves_congr_sq {c c' : ℝ} (h : c ^ 2 = c' ^ 2) {u : ℝ → ℝ}
    (hu : Solves c u) : Solves c' u :=
  ⟨hu.1, hu.2.1, fun t => by rw [← h]; exact hu.2.2 t⟩

/-- A frequency-`n` catenoid radial solution solves the model equation with the **nonnegative**
indicial constant `absN n = |n|`; the radial ODE `R'' = n²R` is invariant under `n ↦ |n|`. -/
theorem solves_absN {n : ℤ} {R : ℝ → ℝ} (hR : R ∈ catRadialSolutions (n : ℝ)) :
    Solves (absN n) R :=
  solves_congr_sq (by rw [absN_sq]) (mem_catRadialSolutions.mp hR)

theorem absN_pos {n : ℤ} (hn : n ≠ 0) : 0 < absN n := by
  rw [absN]; exact abs_pos.mpr (Int.cast_ne_zero.mpr hn)

/-- **The catenoid waist Dirichlet–Neumann eigenvalue is `|n|`.**  For a nonzero frequency `n`, any
frequency-`n` catenoid separated-harmonic radial profile `R` (`R ∈ catRadialSolutions n`, i.e.
`Δ_g(R·e^{inθ}) = 0` through the conformal `cosh²σ` operator) that is admissible — lies in a weighted
`L²_δ` with `-|n| < δ < |n|`, hence is the decaying extension into the catenoid end — has boundary
outward normal derivative `-R'(0) = |n|·R(0)`.  Since `cosh²0 = 1` (`catConformalFactor_waist`) this
`-R'(0)` is exactly the geometric unit-speed normal derivative at the waist, so the catenoid waist
DtN acts on the frequency-`n` boundary mode by the eigenvalue `absN n = |n|`. -/
theorem catenoid_dtn_eigenvalue {n : ℤ} (hn : n ≠ 0) {δ : ℝ}
    (h1 : -absN n < δ) (h2 : δ < absN n) {R : ℝ → ℝ}
    (hR : R ∈ catRadialSolutions (n : ℝ)) (hmem : InWeighted δ R) :
    -deriv R 0 = absN n * R 0 :=
  dtn_of_solves (absN_pos hn) h1 h2 (solves_absN hR) hmem

/-- **Non-vacuity: a genuine nonzero admissible catenoid mode realizing the eigenvalue `|n|`.**  The
decaying exponential `σ ↦ e^{-|n|σ}` is a genuine frequency-`n` catenoid separated-harmonic radial
profile, admissible (weighted-`L²` at weight `0`), nonzero at the boundary (`R 0 = 1`), and its
boundary normal derivative is exactly `-R'(0) = |n|`.  So the eigenvalue identification is realized on
an honest nonzero datum, not vacuously. -/
theorem exists_admissible_dtn_mode {n : ℤ} (hn : n ≠ 0) :
    ∃ R : ℝ → ℝ, R ∈ catRadialSolutions (n : ℝ) ∧ InWeighted 0 R ∧ R 0 = 1 ∧
      -deriv R 0 = absN n := by
  refine ⟨fun σ => Real.exp (-absN n * σ), ?_, ?_, ?_, ?_⟩
  · rw [mem_catRadialSolutions]
    exact solves_congr_sq (absN_sq n)
      (mem_catRadialSolutions.mp (expNeg_mem_catRadialSolutions (absN n)))
  · exact (inWeighted_exp_iff (-absN n) 0).mpr (by rw [neg_neg]; exact absN_pos hn)
  · simp
  · have hd : deriv (fun σ => Real.exp (-absN n * σ)) 0
        = -absN n * Real.exp (-absN n * 0) :=
      (SteklovLean.Indicial.hasDerivAt_exp_mul (-absN n) 0).deriv
    rw [hd]; simp

/-! ## 3. The packaged identification: `geoS1` is the catenoid waist DtN operator -/

/-- **`geoS1` is the catenoid waist Dirichlet–Neumann operator (Fourier diagonalization).**
Combining the two halves:

1. `geoS1` is diagonal in the boundary Fourier basis with eigenvalue `absN n = |n|` on the mode of
   frequency `n` (`geoS1_analysis_coeff`);
2. `|n|` is exactly the catenoid waist DtN eigenvalue on that mode — the outward normal derivative of
   the admissible catenoid harmonic extension through the conformal `cosh²σ` radial ODE, with the
   exact waist normalization `cosh²0 = 1` (`catenoid_dtn_eigenvalue`), realized on a genuine nonzero
   admissible mode (`exists_admissible_dtn_mode`).

Hence the normalized `|n|`-multiplier `geoS1` of `geoCompactCollarInput` **is** the catenoid waist
DtN operator, and the compact-collar lower-bound input is literal catenoid geometry end to end.

LIMITATION: this is the diagonal-operator identification by eigenvalues (see the module docstring);
it does not re-derive DtN from a 2-D elliptic solve plus trace on all of `H¹`, nor assert compactness
of the remainder `geoR`. -/
theorem geoS1_is_catenoid_waist_DtN :
    (∀ (u : V1 κ) (p : κ × ℤ), (analysisCLM (geoS1 u)).1 p = (absN p.2 : ℂ) * u.1 p) ∧
      SteklovLean.CatenoidHarmonicEndData.catConformalFactor 0 = 1 ∧
      (∀ (n : ℤ), n ≠ 0 → ∀ δ : ℝ, -absN n < δ → δ < absN n →
        ∀ R : ℝ → ℝ, R ∈ catRadialSolutions (n : ℝ) → InWeighted δ R →
          -deriv R 0 = absN n * R 0) ∧
      (∀ n : ℤ, n ≠ 0 → ∃ R : ℝ → ℝ, R ∈ catRadialSolutions (n : ℝ) ∧
        InWeighted 0 R ∧ R 0 = 1 ∧ -deriv R 0 = absN n) :=
  ⟨geoS1_analysis_coeff, catConformalFactor_waist,
    fun _ hn _ h1 h2 _ hR hmem => catenoid_dtn_eigenvalue hn h1 h2 hR hmem,
    fun _ hn => exists_admissible_dtn_mode hn⟩

end SteklovLean.CatenoidDtNSymbolIdentification

section AxiomCheck

/-- info: 'SteklovLean.CatenoidDtNSymbolIdentification.geoS1_analysis_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNSymbolIdentification.geoS1_analysis_coeff

/-- info: 'SteklovLean.CatenoidDtNSymbolIdentification.catConformalFactor_waist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNSymbolIdentification.catConformalFactor_waist

/-- info: 'SteklovLean.CatenoidDtNSymbolIdentification.solves_congr_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNSymbolIdentification.solves_congr_sq

/-- info: 'SteklovLean.CatenoidDtNSymbolIdentification.solves_absN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNSymbolIdentification.solves_absN

/-- info: 'SteklovLean.CatenoidDtNSymbolIdentification.absN_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNSymbolIdentification.absN_pos

/-- info: 'SteklovLean.CatenoidDtNSymbolIdentification.catenoid_dtn_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNSymbolIdentification.catenoid_dtn_eigenvalue

/-- info: 'SteklovLean.CatenoidDtNSymbolIdentification.exists_admissible_dtn_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNSymbolIdentification.exists_admissible_dtn_mode

/-- info: 'SteklovLean.CatenoidDtNSymbolIdentification.geoS1_is_catenoid_waist_DtN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNSymbolIdentification.geoS1_is_catenoid_waist_DtN

end AxiomCheck
