module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidCutFlux
public import SteklovLean.CatenoidRadialHarmonic

@[expose] public section

/-!
# Representative independence of the geometric cut-flux limit (field 6, `om`)

**Scope, stated before any declaration.**  `SteklovLean.CatenoidCutFlux` constructed the genuine
geometric boundary cut-flux integral `catenoidCutFlux` over the cut circle `{σ = R} × S¹` of the
minimal-catenoid isothermal end, and proved (`catenoidCutFlux_headField_eq`,
`paper1_cut_flux_limit_eq_endAsymptoticData_omega`) that on the **canonical head representatives**
`headField` of the six asymptotic coefficients its `R → ∞` cut-limit equals the transported
asymptotic symplectic form `catenoidAdataOmega`.  The residual it explicitly left (ledger row 6,
`next_closure_theorem: catenoidCutFlux_representative_independence`) was **representative
independence**: a general same-data catenoid field has, on top of the head representative, higher
separated modes whose per-mode cut-flux was not shown to drop out.

This file closes that residual for same-data fields obtained by adjoining an admissible
(weighted-`L²`/decaying) higher separated mode of angular frequency `k ≥ 2` — a genuine catenoid
Laplace–Beltrami mode `decayMode k α β = exp(-kσ)·(α cos kθ + β sin kθ)` (`catLap2_decayMode`) whose
radial profile is the pure decaying exponential singled out by the radial admissibility theory
(`catRadial_admissible_eq`).  Because such a tail carries **no** `n = 0, 1` data, the assembled field
`headField + decayMode` realises exactly the same six coefficients as its head representative.

## What is proved

* `catenoidCutFlux_headField_decayMode` / `catenoidCutFlux_decayMode_decayMode` — the per-mode
  cut-flux of a head field against a frequency-`k ≥ 2` decaying mode, and of two decaying modes of
  frequency `≥ 2`, **vanishes at every cut radius `R`** (not merely in the limit).  The head–tail
  vanishing is angular orthogonality of the frequency-`k` characters against the frequencies `0, 1`
  of the head (`orth_prod`); the tail–tail vanishing is the same orthogonality when the two
  frequencies differ, and the **pure-decaying Wronskian collapse** (both radial profiles are
  proportional to `exp(-kσ)`, so their Wronskian integrand is identically zero) when they coincide.
* `catenoidCutFlux_representative_independence` — for arbitrary same-data fields
  `headField _ + decayMode k₁ α₁ β₁` and `headField _ + decayMode k₂ α₂ β₂` (`k₁, k₂ ≥ 2`) the
  geometric cut-flux equals the head–head cut-flux at every `R`, via bilinearity
  (`catenoidCutFlux_add_left`, `catenoidCutFlux_add_right`, `catenoidCutFlux_swap`) and the vanishing
  lemmas.
* `paper1_cut_flux_limit_eq_endAsymptoticData_omega_repIndep` — the `R → ∞` cut-limit of the
  geometric flux of two **arbitrary same-data** fields equals the transported symplectic form
  `catenoidAdataOmega` on the shared data classes: `paper1_cut_flux_limit_eq_endAsymptoticData_omega`
  strengthened from head representatives to arbitrary same-data fields (of this admissible tail form).

**LIMITATION (the exact remaining residual, before the results).**  The admissible tail handled here
is a *single* decaying higher mode per representative (equivalently, by iterating the bilinear
expansion, any finite superposition of decaying higher modes).  The convergence of an *infinite*
Fourier tail — interchanging the (`L²`-`HasSum`) mode synthesis of `CatenoidRadialHarmonic`
(`field_hasSum_radialProfile`, `catenoid_angular_hasSum`) with the cut-flux `θ`-integral and the
`R → ∞` limit — is **not** carried out here.  So representative independence is established for the
finite-tail same-data class, and row 6 stays `reduction` with its residual narrowed to exactly that
interchange.  Nothing is faked: `decayMode` is a genuine catenoid harmonic mode (`catLap2_decayMode`),
the tails carry no `n = 0, 1` data (so the six coefficients are unchanged), the flux is the genuine
angular integral, and `catenoidCutFlux_zero_mode_pair_ne_zero` already exhibits a nonzero flux.
-/

open Real intervalIntegral MeasureTheory Filter Topology
open scoped Real

noncomputable section

namespace SteklovLean.CatenoidCutFluxRepIndependence

open SteklovLean.EndAsymptoticData
open SteklovLean.FlatEndDataMap
open SteklovLean.CatenoidHarmonicEndData
open SteklovLean.CatenoidFourierSynthesis
open SteklovLean.CatenoidCutFlux

/-! ## Part 1 — angular orthogonality of integer-frequency trigonometric characters -/

/-- `∫₀^{2π} cos(kθ) dθ = 0` for a nonzero integer frequency `k`: the antiderivative `sin(kθ)/k`
vanishes at both endpoints because `sin(2πk) = 0`. -/
theorem integral_cos_intMul {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in (0:ℝ)..(2 * Real.pi), Real.cos ((k:ℝ) * θ) = 0 := by
  have hkR : (k:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hderiv : ∀ θ ∈ Set.uIcc (0:ℝ) (2 * Real.pi),
      HasDerivAt (fun θ => Real.sin ((k:ℝ) * θ) / (k:ℝ)) (Real.cos ((k:ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ => (k:ℝ) * θ) (k:ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k:ℝ)
    have h3 := (h1.sin).div_const (k:ℝ)
    simpa [mul_div_assoc, div_self hkR] using h3
  rw [integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have e2π : (k:ℝ) * (2 * Real.pi) = ((2 * k:ℤ):ℝ) * Real.pi := by push_cast; ring
  rw [e2π, Real.sin_int_mul_pi]
  simp

/-- `∫₀^{2π} sin(kθ) dθ = 0` for a nonzero integer frequency `k`: the antiderivative `-cos(kθ)/k`
vanishes at both endpoints because `cos(2πk) = 1`. -/
theorem integral_sin_intMul {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in (0:ℝ)..(2 * Real.pi), Real.sin ((k:ℝ) * θ) = 0 := by
  have hkR : (k:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hderiv : ∀ θ ∈ Set.uIcc (0:ℝ) (2 * Real.pi),
      HasDerivAt (fun θ => -Real.cos ((k:ℝ) * θ) / (k:ℝ)) (Real.sin ((k:ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ => (k:ℝ) * θ) (k:ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k:ℝ)
    have h3 := ((h1.cos).neg).div_const (k:ℝ)
    simpa [mul_div_assoc, div_self hkR] using h3
  rw [integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  rw [Real.cos_int_mul_two_pi]
  simp

/-- Orthogonality of two cosine characters at distinct (in the sense `k ∓ l ≠ 0`) integer
frequencies, via the product-to-sum identity `cos·cos = ½(cos(k-l)· + cos(k+l)·)`. -/
theorem integral_cosk_cosl {k l : ℤ} (h1 : k - l ≠ 0) (h2 : k + l ≠ 0) :
    ∫ θ in (0:ℝ)..(2 * Real.pi), Real.cos ((k:ℝ) * θ) * Real.cos ((l:ℝ) * θ) = 0 := by
  have hrw : (fun θ => Real.cos ((k:ℝ) * θ) * Real.cos ((l:ℝ) * θ))
      = fun θ => (Real.cos (((k - l:ℤ):ℝ) * θ) + Real.cos (((k + l:ℤ):ℝ) * θ)) / 2 := by
    funext θ
    have hs := Real.cos_sub ((k:ℝ) * θ) ((l:ℝ) * θ)
    have ha := Real.cos_add ((k:ℝ) * θ) ((l:ℝ) * θ)
    have e1 : ((k - l:ℤ):ℝ) * θ = (k:ℝ) * θ - (l:ℝ) * θ := by push_cast; ring
    have e2 : ((k + l:ℤ):ℝ) * θ = (k:ℝ) * θ + (l:ℝ) * θ := by push_cast; ring
    rw [e1, e2, hs, ha]; ring
  rw [hrw, intervalIntegral.integral_div,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_cos_intMul h1, integral_cos_intMul h2]
  simp

/-- Orthogonality of two sine characters at frequencies with `k ∓ l ≠ 0`, via
`sin·sin = ½(cos(k-l)· − cos(k+l)·)`. -/
theorem integral_sink_sinl {k l : ℤ} (h1 : k - l ≠ 0) (h2 : k + l ≠ 0) :
    ∫ θ in (0:ℝ)..(2 * Real.pi), Real.sin ((k:ℝ) * θ) * Real.sin ((l:ℝ) * θ) = 0 := by
  have hrw : (fun θ => Real.sin ((k:ℝ) * θ) * Real.sin ((l:ℝ) * θ))
      = fun θ => (Real.cos (((k - l:ℤ):ℝ) * θ) - Real.cos (((k + l:ℤ):ℝ) * θ)) / 2 := by
    funext θ
    have hs := Real.cos_sub ((k:ℝ) * θ) ((l:ℝ) * θ)
    have ha := Real.cos_add ((k:ℝ) * θ) ((l:ℝ) * θ)
    have e1 : ((k - l:ℤ):ℝ) * θ = (k:ℝ) * θ - (l:ℝ) * θ := by push_cast; ring
    have e2 : ((k + l:ℤ):ℝ) * θ = (k:ℝ) * θ + (l:ℝ) * θ := by push_cast; ring
    rw [e1, e2, hs, ha]; ring
  rw [hrw, intervalIntegral.integral_div,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_cos_intMul h1, integral_cos_intMul h2]
  simp

/-- Orthogonality of a sine against a cosine character at frequencies with `k ∓ l ≠ 0`, via
`sin·cos = ½(sin(k+l)· + sin(k-l)·)`. -/
theorem integral_sink_cosl {k l : ℤ} (h1 : k - l ≠ 0) (h2 : k + l ≠ 0) :
    ∫ θ in (0:ℝ)..(2 * Real.pi), Real.sin ((k:ℝ) * θ) * Real.cos ((l:ℝ) * θ) = 0 := by
  have hrw : (fun θ => Real.sin ((k:ℝ) * θ) * Real.cos ((l:ℝ) * θ))
      = fun θ => (Real.sin (((k + l:ℤ):ℝ) * θ) + Real.sin (((k - l:ℤ):ℝ) * θ)) / 2 := by
    funext θ
    have hs := Real.sin_sub ((k:ℝ) * θ) ((l:ℝ) * θ)
    have ha := Real.sin_add ((k:ℝ) * θ) ((l:ℝ) * θ)
    have e1 : ((k - l:ℤ):ℝ) * θ = (k:ℝ) * θ - (l:ℝ) * θ := by push_cast; ring
    have e2 : ((k + l:ℤ):ℝ) * θ = (k:ℝ) * θ + (l:ℝ) * θ := by push_cast; ring
    rw [e1, e2, hs, ha]; ring
  rw [hrw, intervalIntegral.integral_div,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_sin_intMul h2, integral_sin_intMul h1]
  simp

/-- Orthogonality of a cosine against a sine character at frequencies with `k ∓ l ≠ 0`, via
`cos·sin = ½(sin(k+l)· − sin(k-l)·)`. -/
theorem integral_cosk_sinl {k l : ℤ} (h1 : k - l ≠ 0) (h2 : k + l ≠ 0) :
    ∫ θ in (0:ℝ)..(2 * Real.pi), Real.cos ((k:ℝ) * θ) * Real.sin ((l:ℝ) * θ) = 0 := by
  have hrw : (fun θ => Real.cos ((k:ℝ) * θ) * Real.sin ((l:ℝ) * θ))
      = fun θ => (Real.sin (((k + l:ℤ):ℝ) * θ) - Real.sin (((k - l:ℤ):ℝ) * θ)) / 2 := by
    funext θ
    have hs := Real.sin_sub ((k:ℝ) * θ) ((l:ℝ) * θ)
    have ha := Real.sin_add ((k:ℝ) * θ) ((l:ℝ) * θ)
    have e1 : ((k - l:ℤ):ℝ) * θ = (k:ℝ) * θ - (l:ℝ) * θ := by push_cast; ring
    have e2 : ((k + l:ℤ):ℝ) * θ = (k:ℝ) * θ + (l:ℝ) * θ := by push_cast; ring
    rw [e1, e2, hs, ha]; ring
  rw [hrw, intervalIntegral.integral_div,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_sin_intMul h2, integral_sin_intMul h1]
  simp

/-- **A frequency-`k ≥ 2` character is angularly orthogonal to the head modes (frequencies `0, 1`).**
The angular integral of `(α cos kθ + β sin kθ)` against any head-mode trigonometric polynomial
`c₀ + c₁ cos θ + c₂ sin θ` vanishes.  This is the orthogonality that kills the head–tail cross flux. -/
theorem orth_prod {k : ℤ} (hk : 2 ≤ k) (α β c0 c1 c2 : ℝ) :
    ∫ θ in (0:ℝ)..(2 * Real.pi),
        (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ))
          * (c0 + c1 * Real.cos θ + c2 * Real.sin θ) = 0 := by
  have hne0 : k ≠ 0 := by omega
  have hm1 : k - 1 ≠ 0 := by omega
  have hp1 : k + 1 ≠ 0 := by omega
  have i0c : ∫ θ in (0:ℝ)..(2 * Real.pi), Real.cos ((k:ℝ) * θ) = 0 := integral_cos_intMul hne0
  have i0s : ∫ θ in (0:ℝ)..(2 * Real.pi), Real.sin ((k:ℝ) * θ) = 0 := integral_sin_intMul hne0
  have icc : ∫ θ in (0:ℝ)..(2 * Real.pi), Real.cos ((k:ℝ) * θ) * Real.cos θ = 0 := by
    simpa using integral_cosk_cosl (k := k) (l := 1) hm1 hp1
  have ics : ∫ θ in (0:ℝ)..(2 * Real.pi), Real.cos ((k:ℝ) * θ) * Real.sin θ = 0 := by
    simpa using integral_cosk_sinl (k := k) (l := 1) hm1 hp1
  have isc : ∫ θ in (0:ℝ)..(2 * Real.pi), Real.sin ((k:ℝ) * θ) * Real.cos θ = 0 := by
    simpa using integral_sink_cosl (k := k) (l := 1) hm1 hp1
  have iss : ∫ θ in (0:ℝ)..(2 * Real.pi), Real.sin ((k:ℝ) * θ) * Real.sin θ = 0 := by
    simpa using integral_sink_sinl (k := k) (l := 1) hm1 hp1
  rw [show (fun θ => (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ))
          * (c0 + c1 * Real.cos θ + c2 * Real.sin θ))
        = (fun θ => (α * c0) * Real.cos ((k:ℝ) * θ) + ((β * c0) * Real.sin ((k:ℝ) * θ)
          + ((α * c1) * (Real.cos ((k:ℝ) * θ) * Real.cos θ)
          + ((β * c1) * (Real.sin ((k:ℝ) * θ) * Real.cos θ)
          + ((α * c2) * (Real.cos ((k:ℝ) * θ) * Real.sin θ)
          + (β * c2) * (Real.sin ((k:ℝ) * θ) * Real.sin θ))))))
        from by funext θ; ring]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      i0c, i0s, icc, ics, isc, iss]
  ring

/-- **Two decaying modes of distinct frequency are angularly orthogonal.**  The angular integral of
`(α₁ cos k₁θ + β₁ sin k₁θ)(α₂ cos k₂θ + β₂ sin k₂θ)` vanishes when `k₁ ≠ k₂` (both `≥ 2`), by the
four character-orthogonality integrals. -/
theorem orth_twoFreq {k1 k2 : ℤ} (hk1 : 2 ≤ k1) (hk2 : 2 ≤ k2) (hne : k1 ≠ k2)
    (α1 β1 α2 β2 : ℝ) :
    ∫ θ in (0:ℝ)..(2 * Real.pi),
        (α1 * Real.cos ((k1:ℝ) * θ) + β1 * Real.sin ((k1:ℝ) * θ))
          * (α2 * Real.cos ((k2:ℝ) * θ) + β2 * Real.sin ((k2:ℝ) * θ)) = 0 := by
  have hm : k1 - k2 ≠ 0 := sub_ne_zero.mpr hne
  have hp : k1 + k2 ≠ 0 := by omega
  have icc := integral_cosk_cosl (k := k1) (l := k2) hm hp
  have iss := integral_sink_sinl (k := k1) (l := k2) hm hp
  have isc := integral_sink_cosl (k := k1) (l := k2) hm hp
  have ics := integral_cosk_sinl (k := k1) (l := k2) hm hp
  rw [show (fun θ => (α1 * Real.cos ((k1:ℝ) * θ) + β1 * Real.sin ((k1:ℝ) * θ))
          * (α2 * Real.cos ((k2:ℝ) * θ) + β2 * Real.sin ((k2:ℝ) * θ)))
        = (fun θ => (α1 * α2) * (Real.cos ((k1:ℝ) * θ) * Real.cos ((k2:ℝ) * θ))
          + ((α1 * β2) * (Real.cos ((k1:ℝ) * θ) * Real.sin ((k2:ℝ) * θ))
          + ((β1 * α2) * (Real.sin ((k1:ℝ) * θ) * Real.cos ((k2:ℝ) * θ))
          + (β1 * β2) * (Real.sin ((k1:ℝ) * θ) * Real.sin ((k2:ℝ) * θ)))))
        from by funext θ; ring]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      icc, ics, isc, iss]
  ring

/-! ## Part 2 — the admissible decaying higher mode as a catenoid harmonic function -/

/-- The **admissible decaying separated mode** of angular frequency `k`: the pure decaying radial
profile `exp(-kσ)` (the unique admissible frequency-`k` radial profile pinned by
`catRadial_admissible_eq`) tensored with the real angular character `α cos kθ + β sin kθ`. -/
def decayMode (k : ℤ) (α β : ℝ) : ℝ → ℝ → ℝ := fun σ θ =>
  Real.exp (-(k:ℝ) * σ) * (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ))

/-- The longitudinal derivative `∂σ (decayMode)`: `-k exp(-kσ)·(α cos kθ + β sin kθ)`. -/
theorem hasDerivAt_decayMode_σ (k : ℤ) (α β θ σ : ℝ) :
    HasDerivAt (fun s => decayMode k α β s θ)
      (Real.exp (-(k:ℝ) * σ) * -(k:ℝ) * (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ))) σ := by
  have hlin : HasDerivAt (fun s : ℝ => -(k:ℝ) * s) (-(k:ℝ)) σ := by
    simpa using (hasDerivAt_id σ).const_mul (-(k:ℝ))
  simpa [decayMode] using
    (hlin.exp.mul_const (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ)))

theorem deriv_decayMode_σ (k : ℤ) (α β θ σ : ℝ) :
    deriv (fun s => decayMode k α β s θ) σ
      = -(k:ℝ) * Real.exp (-(k:ℝ) * σ) * (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ)) := by
  rw [(hasDerivAt_decayMode_σ k α β θ σ).deriv]; ring

theorem differentiableAt_decayMode_σ (k : ℤ) (α β θ σ : ℝ) :
    DifferentiableAt ℝ (fun s => decayMode k α β s θ) σ :=
  (hasDerivAt_decayMode_σ k α β θ σ).differentiableAt

theorem differentiableAt_headField_σ (a₀ b₀ a₁ c₁ at₁ ct₁ θ σ : ℝ) :
    DifferentiableAt ℝ (fun s => headField a₀ b₀ a₁ c₁ at₁ ct₁ s θ) σ :=
  (hasDerivAt_headField_σ a₀ b₀ a₁ c₁ at₁ ct₁ θ σ).differentiableAt

/-! ## Part 2′ — `decayMode` is a genuine catenoid Laplace–Beltrami harmonic function -/

/-- The longitudinal second derivative of `decayMode`: `∂²σ = k² exp(-kσ)·(α cos kθ + β sin kθ)`
(the radial ODE `R'' = k²R` for the decaying exponential). -/
theorem deriv2_decayMode_σ (k : ℤ) (α β θ σ : ℝ) :
    deriv (deriv (fun s => decayMode k α β s θ)) σ
      = (k:ℝ) ^ 2 * Real.exp (-(k:ℝ) * σ) * (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ)) := by
  have hfun : deriv (fun s => decayMode k α β s θ)
      = fun σ => -(k:ℝ) * Real.exp (-(k:ℝ) * σ)
          * (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ)) := by
    funext σ; exact deriv_decayMode_σ k α β θ σ
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ => -(k:ℝ) * s) (-(k:ℝ)) σ := by
    simpa using (hasDerivAt_id σ).const_mul (-(k:ℝ))
  have h := (hlin.exp.const_mul (-(k:ℝ))).mul_const
    (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ))
  rw [h.deriv]; ring

/-- The angular second derivative of `decayMode`: `∂²θ = -k² exp(-kσ)·(α cos kθ + β sin kθ)`
(the angular eigen-equation `A'' = -k²A` of the frequency-`k` characters). -/
theorem deriv2_decayMode_θ (k : ℤ) (α β σ θ : ℝ) :
    deriv (deriv (fun t => decayMode k α β σ t)) θ
      = -((k:ℝ) ^ 2) * (Real.exp (-(k:ℝ) * σ)
          * (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ))) := by
  have hdiff_cos : Differentiable ℝ (fun t : ℝ => Real.cos ((k:ℝ) * t)) := by fun_prop
  have hdiff_sin : Differentiable ℝ (fun t : ℝ => Real.sin ((k:ℝ) * t)) := by fun_prop
  have hg : (fun t => decayMode k α β σ t)
      = fun t => Real.exp (-(k:ℝ) * σ) * (α * Real.cos ((k:ℝ) * t) + β * Real.sin ((k:ℝ) * t)) := rfl
  rw [hg]
  have hfirst : deriv (fun t => α * Real.cos ((k:ℝ) * t) + β * Real.sin ((k:ℝ) * t))
      = fun t => α * (-((k:ℝ) * Real.sin ((k:ℝ) * t))) + β * ((k:ℝ) * Real.cos ((k:ℝ) * t)) := by
    funext t
    exact (((hasDerivAt_cos_angular (k:ℝ) t).const_mul α).add
      ((hasDerivAt_sin_angular (k:ℝ) t).const_mul β)).deriv
  have hd1 : deriv (fun t => Real.exp (-(k:ℝ) * σ)
        * (α * Real.cos ((k:ℝ) * t) + β * Real.sin ((k:ℝ) * t)))
      = fun t => Real.exp (-(k:ℝ) * σ)
          * deriv (fun t => α * Real.cos ((k:ℝ) * t) + β * Real.sin ((k:ℝ) * t)) t := by
    funext t
    exact deriv_const_mul _ (((hdiff_cos.const_mul α).add (hdiff_sin.const_mul β)) t)
  rw [hd1]
  have hd2 : deriv (fun t => Real.exp (-(k:ℝ) * σ)
        * deriv (fun t => α * Real.cos ((k:ℝ) * t) + β * Real.sin ((k:ℝ) * t)) t) θ
      = Real.exp (-(k:ℝ) * σ)
        * deriv (deriv (fun t => α * Real.cos ((k:ℝ) * t) + β * Real.sin ((k:ℝ) * t))) θ := by
    apply deriv_const_mul
    rw [hfirst]; fun_prop
  rw [hd2, hfirst]
  have H2 : HasDerivAt
      (fun t => α * (-((k:ℝ) * Real.sin ((k:ℝ) * t))) + β * ((k:ℝ) * Real.cos ((k:ℝ) * t)))
      (α * (-((k:ℝ) * ((k:ℝ) * Real.cos ((k:ℝ) * θ)))) + β * ((k:ℝ) * (-((k:ℝ) * Real.sin ((k:ℝ) * θ))))) θ :=
    (((hasDerivAt_sin_angular (k:ℝ) θ).const_mul (k:ℝ)).neg.const_mul α).add
      ((hasDerivAt_cos_angular (k:ℝ) θ).const_mul (k:ℝ) |>.const_mul β)
  rw [H2.deriv]; ring

/-- **`decayMode` is a genuine catenoid Laplace–Beltrami harmonic function.**  On the isothermal
chart `Δ_g(decayMode) = (cosh²σ)⁻¹ (∂²σ + ∂²θ)(decayMode) = 0` pointwise: the radial ODE contributes
`+k²`, the angular eigen-equation `-k²`, and they cancel.  So the admissible tail adjoined to a head
representative is an honest catenoid harmonic mode, not an arbitrary perturbation. -/
theorem catLap2_decayMode (k : ℤ) (α β σ θ : ℝ) :
    catLap2 (decayMode k α β) σ θ = 0 := by
  rw [catLap2, deriv2_decayMode_σ, deriv2_decayMode_θ]; ring

/-! ## Part 3 — the per-mode cut-flux vanishing lemmas -/

/-- **Head–tail cut-flux vanishes at every `R`.**  The geometric cut-flux of a head field against a
frequency-`k ≥ 2` decaying mode is zero, by angular orthogonality (`orth_prod`) of the frequency-`k`
character against the head frequencies `0, 1`. -/
theorem catenoidCutFlux_headField_decayMode
    (a₀ b₀ a₁ c₁ at₁ ct₁ : ℝ) {k : ℤ} (hk : 2 ≤ k) (α β R : ℝ) :
    catenoidCutFlux (headField a₀ b₀ a₁ c₁ at₁ ct₁) (decayMode k α β) R = 0 := by
  rw [catenoidCutFlux]
  simp only [deriv_headField_σ, deriv_decayMode_σ]
  rw [show (fun θ => decayMode k α β R θ
          * (b₀ + (a₁ * Real.exp R - c₁ * Real.exp (-R)) * Real.cos θ
            + (at₁ * Real.exp R - ct₁ * Real.exp (-R)) * Real.sin θ)
          - headField a₀ b₀ a₁ c₁ at₁ ct₁ R θ
            * (-(k:ℝ) * Real.exp (-(k:ℝ) * R)
              * (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ))))
        = (fun θ => Real.exp (-(k:ℝ) * R)
            * ((α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ))
              * ((b₀ + (k:ℝ) * (a₀ + b₀ * R))
                + ((a₁ * Real.exp R - c₁ * Real.exp (-R)) + (k:ℝ) * (a₁ * Real.exp R + c₁ * Real.exp (-R))) * Real.cos θ
                + ((at₁ * Real.exp R - ct₁ * Real.exp (-R)) + (k:ℝ) * (at₁ * Real.exp R + ct₁ * Real.exp (-R))) * Real.sin θ)))
        from by funext θ; simp only [decayMode, headField]; ring]
  rw [intervalIntegral.integral_const_mul, orth_prod hk]
  ring

/-- **Tail–tail cut-flux vanishes at every `R`.**  The geometric cut-flux of two frequency-`≥ 2`
decaying modes is zero: for equal frequencies the Wronskian integrand is identically zero (both
radial profiles are proportional to `exp(-kσ)`), and for distinct frequencies it vanishes by angular
orthogonality (`orth_twoFreq`). -/
theorem catenoidCutFlux_decayMode_decayMode
    {k1 k2 : ℤ} (hk1 : 2 ≤ k1) (hk2 : 2 ≤ k2) (α1 β1 α2 β2 R : ℝ) :
    catenoidCutFlux (decayMode k1 α1 β1) (decayMode k2 α2 β2) R = 0 := by
  rw [catenoidCutFlux]
  simp only [deriv_decayMode_σ]
  rcases eq_or_ne k1 k2 with h | h
  · subst h
    rw [show (fun θ => decayMode k1 α2 β2 R θ
            * (-(k1:ℝ) * Real.exp (-(k1:ℝ) * R) * (α1 * Real.cos ((k1:ℝ) * θ) + β1 * Real.sin ((k1:ℝ) * θ)))
            - decayMode k1 α1 β1 R θ
              * (-(k1:ℝ) * Real.exp (-(k1:ℝ) * R) * (α2 * Real.cos ((k1:ℝ) * θ) + β2 * Real.sin ((k1:ℝ) * θ))))
          = (fun _ => (0:ℝ)) from by funext θ; simp only [decayMode]; ring]
    simp
  · rw [show (fun θ => decayMode k2 α2 β2 R θ
            * (-(k1:ℝ) * Real.exp (-(k1:ℝ) * R) * (α1 * Real.cos ((k1:ℝ) * θ) + β1 * Real.sin ((k1:ℝ) * θ)))
            - decayMode k1 α1 β1 R θ
              * (-(k2:ℝ) * Real.exp (-(k2:ℝ) * R) * (α2 * Real.cos ((k2:ℝ) * θ) + β2 * Real.sin ((k2:ℝ) * θ))))
          = (fun θ => (Real.exp (-(k1:ℝ) * R) * Real.exp (-(k2:ℝ) * R) * ((k2:ℝ) - (k1:ℝ)))
              * ((α1 * Real.cos ((k1:ℝ) * θ) + β1 * Real.sin ((k1:ℝ) * θ))
                * (α2 * Real.cos ((k2:ℝ) * θ) + β2 * Real.sin ((k2:ℝ) * θ))))
          from by funext θ; simp only [decayMode]; ring]
    rw [intervalIntegral.integral_const_mul, orth_twoFreq hk1 hk2 h]
    ring

/-! ## Part 4 — bilinearity of the geometric cut-flux -/

/-- The geometric cut-flux is antisymmetric in its two field arguments. -/
theorem catenoidCutFlux_swap (U V : ℝ → ℝ → ℝ) (R : ℝ) :
    catenoidCutFlux V U R = - catenoidCutFlux U V R := by
  rw [catenoidCutFlux, catenoidCutFlux, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  ring

/-- Additivity of the geometric cut-flux in its **first** field argument (given differentiability of
the two summand longitudinal slices and integrability of the two cut-flux integrands). -/
theorem catenoidCutFlux_add_left (U1 U2 V : ℝ → ℝ → ℝ) (R : ℝ)
    (hU1 : ∀ θ, DifferentiableAt ℝ (fun σ => U1 σ θ) R)
    (hU2 : ∀ θ, DifferentiableAt ℝ (fun σ => U2 σ θ) R)
    (hi1 : IntervalIntegrable
      (fun θ => V R θ * deriv (fun σ => U1 σ θ) R - U1 R θ * deriv (fun σ => V σ θ) R)
      volume 0 (2 * Real.pi))
    (hi2 : IntervalIntegrable
      (fun θ => V R θ * deriv (fun σ => U2 σ θ) R - U2 R θ * deriv (fun σ => V σ θ) R)
      volume 0 (2 * Real.pi)) :
    catenoidCutFlux (fun σ θ => U1 σ θ + U2 σ θ) V R
      = catenoidCutFlux U1 V R + catenoidCutFlux U2 V R := by
  rw [catenoidCutFlux, catenoidCutFlux, catenoidCutFlux, ← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  have hd : deriv (fun σ => U1 σ θ + U2 σ θ) R
      = deriv (fun σ => U1 σ θ) R + deriv (fun σ => U2 σ θ) R := deriv_add (hU1 θ) (hU2 θ)
  simp only [hd]
  ring

/-- Additivity of the geometric cut-flux in its **second** field argument, from antisymmetry and
first-slot additivity. -/
theorem catenoidCutFlux_add_right (U V1 V2 : ℝ → ℝ → ℝ) (R : ℝ)
    (hV1 : ∀ θ, DifferentiableAt ℝ (fun σ => V1 σ θ) R)
    (hV2 : ∀ θ, DifferentiableAt ℝ (fun σ => V2 σ θ) R)
    (hi1 : IntervalIntegrable
      (fun θ => U R θ * deriv (fun σ => V1 σ θ) R - V1 R θ * deriv (fun σ => U σ θ) R)
      volume 0 (2 * Real.pi))
    (hi2 : IntervalIntegrable
      (fun θ => U R θ * deriv (fun σ => V2 σ θ) R - V2 R θ * deriv (fun σ => U σ θ) R)
      volume 0 (2 * Real.pi)) :
    catenoidCutFlux U (fun σ θ => V1 σ θ + V2 σ θ) R
      = catenoidCutFlux U V1 R + catenoidCutFlux U V2 R := by
  rw [catenoidCutFlux_swap (fun σ θ => V1 σ θ + V2 σ θ) U R,
      catenoidCutFlux_add_left V1 V2 U R hV1 hV2 hi1 hi2,
      catenoidCutFlux_swap U V1 R, catenoidCutFlux_swap U V2 R]
  ring

/-! ## Part 5 — integrability of the concrete cut-flux integrands -/

/-- The cut-flux integrand of two fields whose longitudinal slices have continuous closed-form
derivatives and continuous boundary values is interval-integrable. -/
theorem fluxIntegrable (U V : ℝ → ℝ → ℝ) (R : ℝ) (dU dV : ℝ → ℝ)
    (hU : ∀ θ, deriv (fun σ => U σ θ) R = dU θ) (hV : ∀ θ, deriv (fun σ => V σ θ) R = dV θ)
    (cU : Continuous (fun θ => U R θ)) (cV : Continuous (fun θ => V R θ))
    (cdU : Continuous dU) (cdV : Continuous dV) :
    IntervalIntegrable
      (fun θ => V R θ * deriv (fun σ => U σ θ) R - U R θ * deriv (fun σ => V σ θ) R)
      volume 0 (2 * Real.pi) := by
  have hrw : (fun θ => V R θ * deriv (fun σ => U σ θ) R - U R θ * deriv (fun σ => V σ θ) R)
      = (fun θ => V R θ * dU θ - U R θ * dV θ) := by funext θ; rw [hU, hV]
  rw [hrw]
  exact ((cV.mul cdU).sub (cU.mul cdV)).intervalIntegrable _ _

theorem continuous_headField_val (a₀ b₀ a₁ c₁ at₁ ct₁ R : ℝ) :
    Continuous (fun θ => headField a₀ b₀ a₁ c₁ at₁ ct₁ R θ) := by
  unfold headField; fun_prop

theorem continuous_decayMode_val (k : ℤ) (α β R : ℝ) :
    Continuous (fun θ => decayMode k α β R θ) := by
  unfold decayMode; fun_prop

theorem continuous_headField_deriv (a₀ b₀ a₁ c₁ at₁ ct₁ R : ℝ) :
    Continuous (fun θ => b₀ + (a₁ * Real.exp R - c₁ * Real.exp (-R)) * Real.cos θ
      + (at₁ * Real.exp R - ct₁ * Real.exp (-R)) * Real.sin θ) := by fun_prop

theorem continuous_decayMode_deriv (k : ℤ) (α β R : ℝ) :
    Continuous (fun θ => -(k:ℝ) * Real.exp (-(k:ℝ) * R)
      * (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ))) := by fun_prop

/-- The longitudinal slice derivative of the assembled field `headField + decayMode`, in closed
form: the head slope plus the decaying mode's radial derivative. -/
theorem deriv_headAddDecay_σ (a₀ b₀ a₁ c₁ at₁ ct₁ : ℝ) (k : ℤ) (α β θ σ : ℝ) :
    deriv (fun s => headField a₀ b₀ a₁ c₁ at₁ ct₁ s θ + decayMode k α β s θ) σ
      = (b₀ + (a₁ * Real.exp σ - c₁ * Real.exp (-σ)) * Real.cos θ
          + (at₁ * Real.exp σ - ct₁ * Real.exp (-σ)) * Real.sin θ)
        + (-(k:ℝ) * Real.exp (-(k:ℝ) * σ)
            * (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ))) := by
  have h : HasDerivAt (fun s => headField a₀ b₀ a₁ c₁ at₁ ct₁ s θ + decayMode k α β s θ)
      ((b₀ + (a₁ * Real.exp σ - c₁ * Real.exp (-σ)) * Real.cos θ
          + (at₁ * Real.exp σ - ct₁ * Real.exp (-σ)) * Real.sin θ)
        + Real.exp (-(k:ℝ) * σ) * -(k:ℝ)
            * (α * Real.cos ((k:ℝ) * θ) + β * Real.sin ((k:ℝ) * θ))) σ :=
    (hasDerivAt_headField_σ a₀ b₀ a₁ c₁ at₁ ct₁ θ σ).add (hasDerivAt_decayMode_σ k α β θ σ)
  rw [h.deriv]; ring

/-! ## Part 6 — representative independence of the geometric cut-flux -/

/-- **Representative independence of the geometric cut-flux (field 6, `om`).**  For arbitrary
same-data catenoid fields — the head representatives `headField _` perturbed by admissible decaying
higher modes `decayMode k₁ α₁ β₁`, `decayMode k₂ α₂ β₂` of frequencies `k₁, k₂ ≥ 2` (which carry no
`n = 0, 1` data, hence realise the *same* six coefficients) — the geometric cut-flux over
`{σ = R} × S¹` equals the head–head cut-flux at **every** cut radius `R`.  The higher separated
modes' per-mode Wronskian cut-flux drops out entirely (`catenoidCutFlux_headField_decayMode`,
`catenoidCutFlux_decayMode_decayMode`), via bilinearity of the flux. -/
theorem catenoidCutFlux_representative_independence
    (a₀ b₀ a₁ c₁ at₁ ct₁ A₀ B₀ A₁ C₁ At₁ Ct₁ : ℝ)
    {k1 k2 : ℤ} (hk1 : 2 ≤ k1) (hk2 : 2 ≤ k2) (α1 β1 α2 β2 R : ℝ) :
    catenoidCutFlux
        (fun σ θ => headField a₀ b₀ a₁ c₁ at₁ ct₁ σ θ + decayMode k1 α1 β1 σ θ)
        (fun σ θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + decayMode k2 α2 β2 σ θ) R
      = catenoidCutFlux (headField a₀ b₀ a₁ c₁ at₁ ct₁) (headField A₀ B₀ A₁ C₁ At₁ Ct₁) R := by
  -- closed-form slice derivatives (∀ θ) for the four fields and the assembled second field
  have hdU1 : ∀ θ, deriv (fun σ => headField a₀ b₀ a₁ c₁ at₁ ct₁ σ θ) R
      = b₀ + (a₁ * Real.exp R - c₁ * Real.exp (-R)) * Real.cos θ
          + (at₁ * Real.exp R - ct₁ * Real.exp (-R)) * Real.sin θ :=
    fun θ => deriv_headField_σ a₀ b₀ a₁ c₁ at₁ ct₁ θ R
  have hdU2 : ∀ θ, deriv (fun σ => decayMode k1 α1 β1 σ θ) R
      = -(k1:ℝ) * Real.exp (-(k1:ℝ) * R) * (α1 * Real.cos ((k1:ℝ) * θ) + β1 * Real.sin ((k1:ℝ) * θ)) :=
    fun θ => deriv_decayMode_σ k1 α1 β1 θ R
  have hdV1 : ∀ θ, deriv (fun σ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ) R
      = B₀ + (A₁ * Real.exp R - C₁ * Real.exp (-R)) * Real.cos θ
          + (At₁ * Real.exp R - Ct₁ * Real.exp (-R)) * Real.sin θ :=
    fun θ => deriv_headField_σ A₀ B₀ A₁ C₁ At₁ Ct₁ θ R
  have hdV2 : ∀ θ, deriv (fun σ => decayMode k2 α2 β2 σ θ) R
      = -(k2:ℝ) * Real.exp (-(k2:ℝ) * R) * (α2 * Real.cos ((k2:ℝ) * θ) + β2 * Real.sin ((k2:ℝ) * θ)) :=
    fun θ => deriv_decayMode_σ k2 α2 β2 θ R
  have hdVsum : ∀ θ, deriv (fun σ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + decayMode k2 α2 β2 σ θ) R
      = (B₀ + (A₁ * Real.exp R - C₁ * Real.exp (-R)) * Real.cos θ
          + (At₁ * Real.exp R - Ct₁ * Real.exp (-R)) * Real.sin θ)
        + (-(k2:ℝ) * Real.exp (-(k2:ℝ) * R)
            * (α2 * Real.cos ((k2:ℝ) * θ) + β2 * Real.sin ((k2:ℝ) * θ))) :=
    fun θ => deriv_headAddDecay_σ A₀ B₀ A₁ C₁ At₁ Ct₁ k2 α2 β2 θ R
  -- continuity of the boundary values and of the closed-form derivatives
  have chu := continuous_headField_val a₀ b₀ a₁ c₁ at₁ ct₁ R
  have cdhu := continuous_headField_deriv a₀ b₀ a₁ c₁ at₁ ct₁ R
  have chv := continuous_headField_val A₀ B₀ A₁ C₁ At₁ Ct₁ R
  have cdhv := continuous_headField_deriv A₀ B₀ A₁ C₁ At₁ Ct₁ R
  have cTu := continuous_decayMode_val k1 α1 β1 R
  have cdTu := continuous_decayMode_deriv k1 α1 β1 R
  have cTv := continuous_decayMode_val k2 α2 β2 R
  have cdTv := continuous_decayMode_deriv k2 α2 β2 R
  have cVsum : Continuous
      (fun θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ R θ + decayMode k2 α2 β2 R θ) := chv.add cTv
  have cdVsum := cdhv.add cdTv
  -- split the first field, then each resulting second field
  rw [catenoidCutFlux_add_left (headField a₀ b₀ a₁ c₁ at₁ ct₁) (decayMode k1 α1 β1)
        (fun σ θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + decayMode k2 α2 β2 σ θ) R
        (fun θ => differentiableAt_headField_σ a₀ b₀ a₁ c₁ at₁ ct₁ θ R)
        (fun θ => differentiableAt_decayMode_σ k1 α1 β1 θ R)
        (fluxIntegrable (headField a₀ b₀ a₁ c₁ at₁ ct₁)
          (fun σ θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + decayMode k2 α2 β2 σ θ) R _ _
          hdU1 hdVsum chu cVsum cdhu cdVsum)
        (fluxIntegrable (decayMode k1 α1 β1)
          (fun σ θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + decayMode k2 α2 β2 σ θ) R _ _
          hdU2 hdVsum cTu cVsum cdTu cdVsum),
      catenoidCutFlux_add_right (headField a₀ b₀ a₁ c₁ at₁ ct₁) (headField A₀ B₀ A₁ C₁ At₁ Ct₁)
        (decayMode k2 α2 β2) R
        (fun θ => differentiableAt_headField_σ A₀ B₀ A₁ C₁ At₁ Ct₁ θ R)
        (fun θ => differentiableAt_decayMode_σ k2 α2 β2 θ R)
        (fluxIntegrable (headField A₀ B₀ A₁ C₁ At₁ Ct₁) (headField a₀ b₀ a₁ c₁ at₁ ct₁) R _ _
          hdV1 hdU1 chv chu cdhv cdhu)
        (fluxIntegrable (decayMode k2 α2 β2) (headField a₀ b₀ a₁ c₁ at₁ ct₁) R _ _
          hdV2 hdU1 cTv chu cdTv cdhu),
      catenoidCutFlux_add_right (decayMode k1 α1 β1) (headField A₀ B₀ A₁ C₁ At₁ Ct₁)
        (decayMode k2 α2 β2) R
        (fun θ => differentiableAt_headField_σ A₀ B₀ A₁ C₁ At₁ Ct₁ θ R)
        (fun θ => differentiableAt_decayMode_σ k2 α2 β2 θ R)
        (fluxIntegrable (headField A₀ B₀ A₁ C₁ At₁ Ct₁) (decayMode k1 α1 β1) R _ _
          hdV1 hdU2 chv cTu cdhv cdTu)
        (fluxIntegrable (decayMode k2 α2 β2) (decayMode k1 α1 β1) R _ _
          hdV2 hdU2 cTv cTu cdTv cdTu)]
  -- three of the four sub-fluxes vanish
  have z1 : catenoidCutFlux (headField a₀ b₀ a₁ c₁ at₁ ct₁) (decayMode k2 α2 β2) R = 0 :=
    catenoidCutFlux_headField_decayMode a₀ b₀ a₁ c₁ at₁ ct₁ hk2 α2 β2 R
  have z2 : catenoidCutFlux (decayMode k1 α1 β1) (headField A₀ B₀ A₁ C₁ At₁ Ct₁) R = 0 := by
    rw [catenoidCutFlux_swap (headField A₀ B₀ A₁ C₁ At₁ Ct₁) (decayMode k1 α1 β1) R,
        catenoidCutFlux_headField_decayMode A₀ B₀ A₁ C₁ At₁ Ct₁ hk1 α1 β1 R, neg_zero]
  have z3 : catenoidCutFlux (decayMode k1 α1 β1) (decayMode k2 α2 β2) R = 0 :=
    catenoidCutFlux_decayMode_decayMode hk1 hk2 α1 β1 α2 β2 R
  rw [z1, z2, z3]; ring

/-! ## Part 7 — the strengthened cut-limit and non-vacuity -/

/-- **`paper1_cut_flux_limit_eq_endAsymptoticData_omega`, strengthened to arbitrary same-data
fields.**  The `R → ∞` cut-limit of the geometric flux integral `catenoidCutFlux` over
`{σ = R} × S¹`, evaluated on two **arbitrary same-data** catenoid fields (head representatives
perturbed by admissible decaying higher modes of frequency `≥ 2`), equals the transported asymptotic
symplectic form `catenoidAdataOmega` on the shared data classes.  Compared with
`paper1_cut_flux_limit_eq_endAsymptoticData_omega`, the field is no longer required to be the head
representative: the higher separated modes drop out at every `R` by
`catenoidCutFlux_representative_independence`, so the limit is unchanged.

LIMITATION: the admissible tail is a single decaying higher mode per representative (equivalently a
finite superposition); the infinite-Fourier-tail interchange is not carried out, so row 6 stays
`reduction`. -/
theorem paper1_cut_flux_limit_eq_endAsymptoticData_omega_repIndep
    (a₀ b₀ a₁ c₁ at₁ ct₁ A₀ B₀ A₁ C₁ At₁ Ct₁ : ℝ)
    {k1 k2 : ℤ} (hk1 : 2 ≤ k1) (hk2 : 2 ≤ k2) (α1 β1 α2 β2 : ℝ) :
    Tendsto (fun R =>
        catenoidCutFlux
          (fun σ θ => headField a₀ b₀ a₁ c₁ at₁ ct₁ σ θ + decayMode k1 α1 β1 σ θ)
          (fun σ θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + decayMode k2 α2 β2 σ θ) R)
      atTop
      (𝓝 (catenoidAdataOmega
          (Submodule.Quotient.mk (catenoidToFullCircle.symm (headCoeffs a₀ b₀ a₁ c₁ at₁ ct₁)))
          (Submodule.Quotient.mk (catenoidToFullCircle.symm (headCoeffs A₀ B₀ A₁ C₁ At₁ Ct₁))))) := by
  have hconst : (fun R =>
      catenoidCutFlux
        (fun σ θ => headField a₀ b₀ a₁ c₁ at₁ ct₁ σ θ + decayMode k1 α1 β1 σ θ)
        (fun σ θ => headField A₀ B₀ A₁ C₁ At₁ Ct₁ σ θ + decayMode k2 α2 β2 σ θ) R)
      = fun R => catenoidCutFlux (headField a₀ b₀ a₁ c₁ at₁ ct₁) (headField A₀ B₀ A₁ C₁ At₁ Ct₁) R :=
    funext fun R => catenoidCutFlux_representative_independence
      a₀ b₀ a₁ c₁ at₁ ct₁ A₀ B₀ A₁ C₁ At₁ Ct₁ hk1 hk2 α1 β1 α2 β2 R
  rw [hconst, catenoidAdataOmega_headRep]
  exact catenoidCutFlux_tendsto _ _ _ _ _ _ _ _ _ _ _ _

/-- **Non-vacuity of the representative-independence class.**  Adjoining a genuinely nonzero decaying
higher mode to a representative changes the field but not the cut-flux: the assembled field carries
the same six coefficients, and the flux is unchanged from the head–head value (here the nonzero
zero-mode pairing `2π`), so the class of same-data fields the theorem ranges over is non-degenerate. -/
theorem catenoidCutFlux_representative_independence_nonvacuous
    {k1 k2 : ℤ} (hk1 : 2 ≤ k1) (hk2 : 2 ≤ k2) (α1 β1 α2 β2 R : ℝ) :
    catenoidCutFlux
        (fun σ θ => headField 0 1 0 0 0 0 σ θ + decayMode k1 α1 β1 σ θ)
        (fun σ θ => headField 1 0 0 0 0 0 σ θ + decayMode k2 α2 β2 σ θ) R = 2 * Real.pi := by
  rw [catenoidCutFlux_representative_independence 0 1 0 0 0 0 1 0 0 0 0 0 hk1 hk2 α1 β1 α2 β2 R,
      catenoidCutFlux_zero_mode_pair]

end SteklovLean.CatenoidCutFluxRepIndependence


section AxiomCheck

open SteklovLean.CatenoidCutFluxRepIndependence

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.integral_cos_intMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.integral_cos_intMul

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.integral_sin_intMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.integral_sin_intMul

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.integral_cosk_cosl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.integral_cosk_cosl

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.integral_sink_sinl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.integral_sink_sinl

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.integral_sink_cosl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.integral_sink_cosl

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.integral_cosk_sinl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.integral_cosk_sinl

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.orth_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.orth_prod

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.orth_twoFreq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.orth_twoFreq

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.decayMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.decayMode

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.hasDerivAt_decayMode_σ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.hasDerivAt_decayMode_σ

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.deriv_decayMode_σ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.deriv_decayMode_σ

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.differentiableAt_decayMode_σ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.differentiableAt_decayMode_σ

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.differentiableAt_headField_σ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.differentiableAt_headField_σ

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.deriv2_decayMode_σ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.deriv2_decayMode_σ

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.deriv2_decayMode_θ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.deriv2_decayMode_θ

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.catLap2_decayMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.catLap2_decayMode

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_headField_decayMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_headField_decayMode

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_decayMode_decayMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_decayMode_decayMode

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_swap

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_add_left

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_add_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_add_right

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.fluxIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.fluxIntegrable

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.continuous_headField_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.continuous_headField_val

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.continuous_decayMode_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.continuous_decayMode_val

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.continuous_headField_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.continuous_headField_deriv

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.continuous_decayMode_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.continuous_decayMode_deriv

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.deriv_headAddDecay_σ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.deriv_headAddDecay_σ

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_representative_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_representative_independence

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.paper1_cut_flux_limit_eq_endAsymptoticData_omega_repIndep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.paper1_cut_flux_limit_eq_endAsymptoticData_omega_repIndep

/-- info: 'SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_representative_independence_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidCutFluxRepIndependence.catenoidCutFlux_representative_independence_nonvacuous

end AxiomCheck
