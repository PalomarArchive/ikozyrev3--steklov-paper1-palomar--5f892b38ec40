module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidHarmonicEndData
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Intrinsic 2-D weighted `W^{2,2}_δ(Σ)` gradient/Hessian densities on the derived isothermal catenoid end (field 5, `q`)

**Scope, stated before any declaration.**  `SteklovLean.CatenoidHarmonicEndData` derived, from the
literal minimal-catenoid isothermal immersion `X(σ,θ) = (cosh σ cos θ, cosh σ sin θ, σ)`, the exact
first fundamental form `E = G = cosh²σ`, `F = 0` (`catFFF_EE`, `catFFF_GG`, `catFFF_FF`); hence the
induced metric is `g = cosh²σ·(dσ² + dθ²)` with the derived conformal factor
`catConformalFactor σ = cosh²σ` and volume form `dV_g = cosh²σ dσ dθ`.  This file carries out the
**2-D differential-geometric bookkeeping** of the paper's weighted norm
`‖f‖²_{W^{2,2}_δ(Σ)} = Σ_{j≤2} ∫_Σ |∇^j f|² ρ^{2δ+2j} dV_g` (paper lines 254, 281–291) *at the
integrand/density level* in this genuine chart, using only the derived conformal factor — no
`arccosh` large-argument asymptotic is introduced anywhere.

**The genuine intrinsic radius and weight.**  On the catenoid the Lockhart–McOwen weight is `ρ = r`,
and the horizontal radius of `catImmersion` is `r = ‖(x₁,x₂)‖ = cosh σ` (`catImmersion_baseNormSq`).
So the *genuine* isothermal weight is `ρ = cosh σ` (`rho`), and `ρ² = cosh²σ = catConformalFactor`
(`rho_sq`).  The frequently-used cylindrical form `ρ = e^{σ}` is `cosh σ` only up to the `arccosh`
correction, and is *not* used here.

**The uniform-threshold collapse (the exact bookkeeping).**  The three key density identities
`order0Integrand_eq`, `gradIntegrand_eq`, `hessIntegrand_eq` show that in this chart every one of the
order-0, order-1, order-2 integrands of the intrinsic norm collapses to the **same** weight
`uniWeight δ σ = (cosh σ)^{2δ+2} = ρ^{2δ+2} = λ^{δ+1}` times a real bookkeeping factor:
* order 0: `|F|² ρ^{2δ} dV_g = |F|² (cosh σ)^{2δ+2} dσ dθ`;
* order 1: `|∇F|²_g ρ^{2δ+2} dV_g = (F_σ² + F_θ²) (cosh σ)^{2δ+2} dσ dθ`  — the metric contraction
  `|∇F|²_g = cosh⁻²σ (F_σ² + F_θ²)` cancels the `cosh²σ` of the volume form exactly (`catGradNormSq`,
  from the derived `E = G = cosh²σ`, `F = 0`);
* order 2: `|∇²F|²_g ρ^{2δ+4} dV_g = (H_σσ² + 2 H_σθ² + H_θθ²) (cosh σ)^{2δ+2} dσ dθ`, where the
  covariant Hessian components carry the derived Christoffel correction `tanh σ = ∂_σ log cosh σ`
  (`hasDerivAt_logCosh`): `H_σσ = F_σσ − tanh σ F_σ`, `H_θθ = F_θθ + tanh σ F_σ`,
  `H_σθ = F_σθ − tanh σ F_θ`.
This is the paper's uniform-threshold design made *exact* (not asymptotic): the exponent identity is
`ρ^{2δ+2j} λ^{1-j} = λ^{δ+1}` for `j = 0,1,2`, holding because `ρ = λ^{1/2}` genuinely.

**Separated modes.**  For a separated field `F(σ,θ) = R(σ)·A(θ)` with angular eigenmode
`A'' = −n²A`, the Hessian components reduce to the tanh-corrected radial expressions
(`hessσσOf_mode`, `hessθθOf_mode`, `hessσθOf_mode`), and the covariant Laplacian trace collapses to
the flat one `H_σσ + H_θθ = F_σσ + F_θθ = (R'' − n²R)A` (`hessTrace_eq`, `hessTrace_mode`), so the
mode is `g`-harmonic exactly when `R'' = n²R` — recovering `catModeRadial`.

**LIMITATION (before the results, no overclaim).**  This is the intrinsic identification *at the
density level*, in the genuine `ρ = cosh σ` isothermal chart.  It reveals that the landed radial end
norm `weightedEndNormSq` / field norm `fieldWeightedEndNormSq`
(`SteklovLean.CatenoidWeightedEndNorm`, `…CatenoidW22FieldSynthesis`) are the **cylindrical
Lockhart–McOwen reduction** and are *not equal* to the intrinsic norm assembled from these densities:
(i) their weight is `e^{(2δ+2)σ}`, whereas the genuine intrinsic weight is `(cosh σ)^{2δ+2}` — the two
differ by exactly the `arccosh` coordinate change deliberately avoided here; (ii) the intrinsic
order-1/2 densities carry the angular `n²` terms (`F_θ`, `F_σθ`, `F_θθ`) and the covariant Christoffel
`tanh σ` corrections, which the purely-radial `R², R'², R''²` end norm omits.  A *global* norm
identity, and the transfer of the extraction continuity (whose Gram bound lives on the elementary
`∫ e^{aσ}` integrals) to the `(cosh σ)^{2δ+2}`-weighted intrinsic norm, therefore remain open, so
row 5 stays `reduction`.  Nothing here is vacuous: every identity is an exact equality of real
densities built from the derived conformal factor, with no `.toReal`, no `tsum`, no integrability
hypothesis.
-/

open Real

open SteklovLean.CatenoidHarmonicEndData (catConformalFactor catConformalFactor_pos
  catConformalFactor_ne_zero catImmersion_baseNormSq)

noncomputable section

namespace SteklovLean.CatenoidIntrinsicGradHess

/-! ## The genuine intrinsic radius `ρ = cosh σ` and the uniform weight `(cosh σ)^{2δ+2}` -/

/-- The genuine intrinsic Lockhart–McOwen radius on the derived isothermal catenoid end:
`ρ = ‖(x₁,x₂)‖ = cosh σ`, the literal horizontal radius of `catImmersion` (`catImmersion_baseNormSq`).
NOT the cylindrical asymptotic `e^{σ}` (that would require the `arccosh` correction). -/
def rho (σ : ℝ) : ℝ := Real.cosh σ

theorem rho_pos (σ : ℝ) : 0 < rho σ := Real.cosh_pos σ

/-- `ρ² = cosh²σ = catConformalFactor`: the intrinsic radius squared is the derived conformal factor,
so `ρ = λ^{1/2}` genuinely (this is what makes the uniform-threshold collapse exact). -/
theorem rho_sq (σ : ℝ) : rho σ ^ 2 = catConformalFactor σ := rfl

theorem catConformalFactor_rpow (σ : ℝ) : catConformalFactor σ = (rho σ) ^ (2 : ℝ) := by
  rw [rho, Real.rpow_two, catConformalFactor, pow_two]

/-- The uniform intrinsic weight `(cosh σ)^{2δ+2} = ρ^{2δ+2} = λ^{δ+1}` shared by all three
derivative-order terms of `W^{2,2}_δ` in the isothermal chart. -/
def uniWeight (δ σ : ℝ) : ℝ := (rho σ) ^ (2 * δ + 2)

theorem uniWeight_pos (δ σ : ℝ) : 0 < uniWeight δ σ := Real.rpow_pos_of_pos (rho_pos σ) _

/-- `ρ^{2δ} · λ = ρ^{2δ+2}`: the order-0 weight-times-volume collapse. -/
theorem rho_rpow0 (δ σ : ℝ) : (rho σ) ^ (2 * δ) * catConformalFactor σ = uniWeight δ σ := by
  rw [catConformalFactor_rpow, ← Real.rpow_add (rho_pos σ), uniWeight]

/-- `ρ^{2δ+4} = ρ^{2δ+2} · λ`: the order-2 weight decomposition (the extra `ρ^{2·2}` from the two
covariant derivatives against the volume `λ`). -/
theorem rho_rpow4 (δ σ : ℝ) : (rho σ) ^ (2 * δ + 4) = uniWeight δ σ * catConformalFactor σ := by
  rw [uniWeight, catConformalFactor_rpow, ← Real.rpow_add (rho_pos σ),
    show 2 * δ + 2 + 2 = 2 * δ + 4 from by ring]

/-! ## Order 0 — the `L²_δ` density -/

/-- The intrinsic order-0 integrand `|F|² ρ^{2δ} dV_g / (dσ dθ) = |F|² (cosh σ)^{2δ} · cosh²σ`. -/
def order0Integrand (δ σ Fval : ℝ) : ℝ := Fval ^ 2 * (rho σ) ^ (2 * δ) * catConformalFactor σ

/-- **Order-0 collapse.**  The intrinsic `L²_δ` integrand is `|F|²` times the uniform weight. -/
theorem order0Integrand_eq (δ σ Fval : ℝ) :
    order0Integrand δ σ Fval = Fval ^ 2 * uniWeight δ σ := by
  rw [order0Integrand, mul_assoc, rho_rpow0]

/-! ## Order 1 — the gradient density -/

/-- The intrinsic squared gradient in the isothermal metric `g = cosh²σ (dσ²+dθ²)`:
`|∇F|²_g = g^{σσ} F_σ² + g^{θθ} F_θ² = cosh⁻²σ (F_σ² + F_θ²)`, using the inverse of the derived
`E = G = cosh²σ`, `F = 0`.  The arguments `Fs, Ft` are the partial-derivative values `F_σ, F_θ`. -/
def catGradNormSq (σ Fs Ft : ℝ) : ℝ := (catConformalFactor σ)⁻¹ * (Fs ^ 2 + Ft ^ 2)

/-- The metric contraction is exactly the derived conformal factor: `λ · |∇F|²_g = F_σ² + F_θ²`. -/
theorem catConformalFactor_mul_catGradNormSq (σ Fs Ft : ℝ) :
    catConformalFactor σ * catGradNormSq σ Fs Ft = Fs ^ 2 + Ft ^ 2 := by
  rw [catGradNormSq, ← mul_assoc, mul_inv_cancel₀ (catConformalFactor_ne_zero σ), one_mul]

/-- The intrinsic order-1 integrand `|∇F|²_g ρ^{2δ+2} dV_g / (dσ dθ)`. -/
def gradIntegrand (δ σ Fs Ft : ℝ) : ℝ :=
  catGradNormSq σ Fs Ft * (rho σ) ^ (2 * δ + 2) * catConformalFactor σ

/-- **Order-1 collapse (gradient).**  `|∇F|²_g ρ^{2δ+2} dV_g = (F_σ² + F_θ²) (cosh σ)^{2δ+2} dσ dθ`:
the gradient's `cosh⁻²σ` and the volume's `cosh²σ` cancel exactly, leaving the uniform weight. -/
theorem gradIntegrand_eq (δ σ Fs Ft : ℝ) :
    gradIntegrand δ σ Fs Ft = (Fs ^ 2 + Ft ^ 2) * uniWeight δ σ := by
  rw [gradIntegrand, uniWeight,
    show catGradNormSq σ Fs Ft * (rho σ) ^ (2 * δ + 2) * catConformalFactor σ
      = catConformalFactor σ * catGradNormSq σ Fs Ft * (rho σ) ^ (2 * δ + 2) from by ring,
    catConformalFactor_mul_catGradNormSq]

/-! ## Order 2 — the covariant Hessian density -/

/-- The Christoffel coefficient of the isothermal metric is `tanh σ = ∂_σ log cosh σ`, the
half-log-derivative of the derived conformal factor `λ = cosh²σ`. -/
theorem hasDerivAt_logCosh (σ : ℝ) :
    HasDerivAt (fun σ => Real.log (Real.cosh σ)) (Real.tanh σ) σ := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (Real.hasDerivAt_cosh σ).log (Real.cosh_pos σ).ne'

/-- Covariant Hessian component `H_σσ = F_σσ − Γ^σ_σσ F_σ = F_σσ − tanh σ · F_σ`. -/
def hessσσOf (σ Fs Fss : ℝ) : ℝ := Fss - Real.tanh σ * Fs

/-- Covariant Hessian component `H_θθ = F_θθ − Γ^σ_θθ F_σ = F_θθ + tanh σ · F_σ`. -/
def hessθθOf (σ Fs Ftt : ℝ) : ℝ := Ftt + Real.tanh σ * Fs

/-- Covariant Hessian component `H_σθ = F_σθ − Γ^θ_σθ F_θ = F_σθ − tanh σ · F_θ`. -/
def hessσθOf (σ Ft Fst : ℝ) : ℝ := Fst - Real.tanh σ * Ft

/-- **The covariant Laplacian trace collapses to the flat one.**  The Christoffel `tanh σ`
corrections of `H_σσ` and `H_θθ` cancel: `H_σσ + H_θθ = F_σσ + F_θθ`.  Hence the `g`-Laplacian
`Δ_g F = cosh⁻²σ (F_σσ + F_θθ)` is `cosh⁻²σ` times the flat Laplacian — the conformal-invariance
identity of `catModeRadial`. -/
theorem hessTrace_eq (σ Fs Fss Ftt : ℝ) :
    hessσσOf σ Fs Fss + hessθθOf σ Fs Ftt = Fss + Ftt := by
  rw [hessσσOf, hessθθOf]; ring

/-- The intrinsic squared covariant Hessian `|∇²F|²_g = cosh⁻⁴σ (H_σσ² + 2 H_σθ² + H_θθ²)`
(the metric contracts each of the two indices with `g^{--} = cosh⁻²σ`). -/
def catHessNormSq (σ Fs Ft Fss Fst Ftt : ℝ) : ℝ :=
  (catConformalFactor σ)⁻¹ ^ 2 *
    ((hessσσOf σ Fs Fss) ^ 2 + 2 * (hessσθOf σ Ft Fst) ^ 2 + (hessθθOf σ Fs Ftt) ^ 2)

/-- The double metric contraction is `λ²`: `λ² · |∇²F|²_g = H_σσ² + 2 H_σθ² + H_θθ²`. -/
theorem catConformalFactor_sq_mul_catHessNormSq (σ Fs Ft Fss Fst Ftt : ℝ) :
    catConformalFactor σ ^ 2 * catHessNormSq σ Fs Ft Fss Fst Ftt =
      (hessσσOf σ Fs Fss) ^ 2 + 2 * (hessσθOf σ Ft Fst) ^ 2 + (hessθθOf σ Fs Ftt) ^ 2 := by
  rw [catHessNormSq, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (catConformalFactor_ne_zero σ), one_pow, one_mul]

/-- The intrinsic order-2 integrand `|∇²F|²_g ρ^{2δ+4} dV_g / (dσ dθ)`. -/
def hessIntegrand (δ σ Fs Ft Fss Fst Ftt : ℝ) : ℝ :=
  catHessNormSq σ Fs Ft Fss Fst Ftt * (rho σ) ^ (2 * δ + 4) * catConformalFactor σ

/-- **Order-2 collapse (covariant Hessian).**
`|∇²F|²_g ρ^{2δ+4} dV_g = (H_σσ² + 2 H_σθ² + H_θθ²) (cosh σ)^{2δ+2} dσ dθ`: the Hessian's `cosh⁻⁴σ`,
the extra `ρ^{4} = cosh⁴σ` of the two covariant derivatives, and the volume's `cosh²σ` combine to the
same uniform weight `(cosh σ)^{2δ+2}` as the order-0 and order-1 terms. -/
theorem hessIntegrand_eq (δ σ Fs Ft Fss Fst Ftt : ℝ) :
    hessIntegrand δ σ Fs Ft Fss Fst Ftt =
      ((hessσσOf σ Fs Fss) ^ 2 + 2 * (hessσθOf σ Ft Fst) ^ 2 + (hessθθOf σ Fs Ftt) ^ 2)
        * uniWeight δ σ := by
  rw [hessIntegrand, rho_rpow4,
    show catHessNormSq σ Fs Ft Fss Fst Ftt * (uniWeight δ σ * catConformalFactor σ)
        * catConformalFactor σ
      = (catConformalFactor σ ^ 2 * catHessNormSq σ Fs Ft Fss Fst Ftt) * uniWeight δ σ from by ring,
    catConformalFactor_sq_mul_catHessNormSq]

/-! ## Separated modes `F(σ,θ) = R(σ)·A(θ)`: the genuine partial derivatives and the tanh-corrected
Hessian components -/

/-- `∂_σ (R·A) = R'·A` at `(σ,θ)`. -/
theorem partσ_mode (R A : ℝ → ℝ) (σ θ : ℝ) (hR : DifferentiableAt ℝ R σ) :
    deriv (fun s => R s * A θ) σ = deriv R σ * A θ := deriv_mul_const hR (A θ)

/-- `∂_θ (R·A) = R·A'` at `(σ,θ)`. -/
theorem partθ_mode (R A : ℝ → ℝ) (σ θ : ℝ) (hA : DifferentiableAt ℝ A θ) :
    deriv (fun t => R σ * A t) θ = R σ * deriv A θ := deriv_const_mul (R σ) hA

/-- On a separated mode, `H_σσ = (R'' − tanh σ · R')·A`. -/
theorem hessσσOf_mode (σ Rp Rpp A : ℝ) :
    hessσσOf σ (Rp * A) (Rpp * A) = (Rpp - Real.tanh σ * Rp) * A := by
  rw [hessσσOf]; ring

/-- On a separated mode with angular eigenmode `A'' = −n²A` (so `Ftt = R·A'' = −n²·R·A`),
`H_θθ = (tanh σ · R' − n²·R)·A`. -/
theorem hessθθOf_mode (σ n Rv Rp A : ℝ) :
    hessθθOf σ (Rp * A) ((-n ^ 2 * A) * Rv) = (Real.tanh σ * Rp - n ^ 2 * Rv) * A := by
  rw [hessθθOf]; ring

/-- On a separated mode, `H_σθ = (R' − tanh σ · R)·A'`. -/
theorem hessσθOf_mode (σ Rv Rp Ap : ℝ) :
    hessσθOf σ (Rv * Ap) (Rp * Ap) = (Rp - Real.tanh σ * Rv) * Ap := by
  rw [hessσθOf]; ring

/-- **Order-1 density of a separated mode.**  `|∇(R·A)|²_g ρ^{2δ+2} dV_g =
((R'·A)² + (R·A')²)(cosh σ)^{2δ+2} dσ dθ`. -/
theorem gradIntegrand_mode (δ σ Rv Rp A Ap : ℝ) :
    gradIntegrand δ σ (Rp * A) (Rv * Ap) = ((Rp * A) ^ 2 + (Rv * Ap) ^ 2) * uniWeight δ σ :=
  gradIntegrand_eq δ σ (Rp * A) (Rv * Ap)

/-- **Order-2 density of a separated mode.**  With `A'' = −n²A`,
`|∇²(R·A)|²_g ρ^{2δ+4} dV_g =
(((R'' − tanh σ R')·A)² + 2((R' − tanh σ R)·A')² + ((tanh σ R' − n²R)·A)²)(cosh σ)^{2δ+2} dσ dθ`.
This is the genuine intrinsic order-2 density on a separated harmonic mode, exhibiting the covariant
Christoffel `tanh σ` corrections and the angular `n²` terms absent from the radial `R''²` end norm. -/
theorem hessIntegrand_mode (δ σ n Rv Rp Rpp A Ap : ℝ) :
    hessIntegrand δ σ (Rp * A) (Rv * Ap) (Rpp * A) (Rp * Ap) ((-n ^ 2 * A) * Rv) =
      (((Rpp - Real.tanh σ * Rp) * A) ^ 2 + 2 * ((Rp - Real.tanh σ * Rv) * Ap) ^ 2
        + ((Real.tanh σ * Rp - n ^ 2 * Rv) * A) ^ 2) * uniWeight δ σ := by
  rw [hessIntegrand_eq, hessσσOf_mode, hessσθOf_mode, hessθθOf_mode]

/-- **Harmonic trace of a separated mode.**  `H_σσ + H_θθ = (R'' − n²R)·A`: the covariant Laplacian
of `R·A` (times `cosh²σ`) is the radial residual `R'' − n²R` times the angular factor, so the mode is
`g`-harmonic iff `R'' = n²R` — the exact statement of `catModeRadial`, recovered intrinsically. -/
theorem hessTrace_mode (σ n Rv Rp Rpp A : ℝ) :
    hessσσOf σ (Rp * A) (Rpp * A) + hessθθOf σ (Rp * A) ((-n ^ 2 * A) * Rv) =
      (Rpp - n ^ 2 * Rv) * A := by
  rw [hessTrace_eq]; ring

end SteklovLean.CatenoidIntrinsicGradHess

end

section AxiomCheck

open SteklovLean.CatenoidIntrinsicGradHess

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.rho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.rho

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.rho_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.rho_pos

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.rho_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.rho_sq

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.catConformalFactor_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.catConformalFactor_rpow

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.uniWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.uniWeight

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.uniWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.uniWeight_pos

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.rho_rpow0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.rho_rpow0

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.rho_rpow4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.rho_rpow4

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.order0Integrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.order0Integrand

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.order0Integrand_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.order0Integrand_eq

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.catGradNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.catGradNormSq

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.catConformalFactor_mul_catGradNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.catConformalFactor_mul_catGradNormSq

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.gradIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.gradIntegrand

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.gradIntegrand_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.gradIntegrand_eq

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.hasDerivAt_logCosh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.hasDerivAt_logCosh

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.hessσσOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.hessσσOf

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.hessθθOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.hessθθOf

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.hessσθOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.hessσθOf

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.hessTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.hessTrace_eq

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.catHessNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.catHessNormSq

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.catConformalFactor_sq_mul_catHessNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.catConformalFactor_sq_mul_catHessNormSq

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.hessIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.hessIntegrand

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.hessIntegrand_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.hessIntegrand_eq

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.partσ_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.partσ_mode

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.partθ_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.partθ_mode

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.hessσσOf_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.hessσσOf_mode

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.hessθθOf_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.hessθθOf_mode

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.hessσθOf_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.hessσθOf_mode

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.gradIntegrand_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.gradIntegrand_mode

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.hessIntegrand_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.hessIntegrand_mode

/-- info: 'SteklovLean.CatenoidIntrinsicGradHess.hessTrace_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidIntrinsicGradHess.hessTrace_mode

end AxiomCheck
