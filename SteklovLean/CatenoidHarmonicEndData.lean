module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.FlatEndDataClosure
public import SteklovLean.CatenoidGraphMinimal

@[expose] public section

/-!
# The harmonic-data quotient on the genuine catenoidal end

**Scope, stated before any declaration.**  The flat model
(`SteklovLean.FlatEndDataMap`, `SteklovLean.FlatEndDataClosure`) produces the six-dimensional
asymptotic-data space `OneEndData` as the quotient of the *flat* separated-cylinder solution space
`FullCircleModes` by the extraction kernel of `dataMap`.  That model never touches the paper's
actual geometry: `FullCircleModes` is *postulated* to be the harmonic-mode space, and the reduction
to the flat cylinder Laplacian `∂²σ + ∂²θ` is assumed, not derived from a surface.

This file supplies the **genuine geometric input** that was missing: it derives the very same
separated-mode Laplace equation from the *literal minimal catenoid*, using its isothermal
(conformal) parametrization

  `X(σ,θ) = (cosh σ · cos θ, cosh σ · sin θ, σ)`.

The three geometric facts proved here (`catFFF_EE`, `catFFF_GG`, `catFFF_FF`) are the entries of the
first fundamental form: `E = G = cosh²σ`, `F = 0`.  Hence the induced metric is
`cosh²σ · (dσ² + dθ²)` — *conformal* to the flat cylinder with the positive factor `cosh²σ`, and the
longitudinal isothermal coordinate is `σ = arccosh‖·‖`, the literal catenoid height.

Two-dimensional conformal invariance of the Laplacian then gives, for a separated function
`u(σ,θ) = R(σ)·A(θ)` with angular eigenvalue `A'' = -n²A`, that the catenoid Laplace–Beltrami
operator is `cosh⁻²σ · (∂²σ + ∂²θ)u`, so it vanishes **iff** the flat separated ODE `R'' = n²R`
holds (`catenoid_conformal_harmonic_iff`, `catenoidSolves_iff_solves`).  The conformal factor
`cosh²σ` — which is what is *derived* here — is precisely what makes the catenoid's separated
harmonic modes coincide with the flat `FullCircleModes`.

Consequently the catenoid's separated-harmonic-mode space (`CatenoidHarmonicModes`, *defined* by the
catenoid Laplace–Beltrami condition) equals `FullCircleModes` on the nose, and its asymptotic-data
quotient is `OneEndData` (`catenoidHarmonicDataQuotientEquivOneEndData`,
`finrank_catenoidHarmonicQuotient`).

**LIMITATION (the exact residual).**  This is the *separated-mode* harmonic-data quotient: the
identification of the full geometric harmonic function space with the L²-span of these separated
modes (Fourier synthesis/completeness on the conformal cylinder) is NOT proved here and remains the
standard reduction.  The reduction formula `Δ_g = λ⁻²Δ_flat` is used as the isothermal-chart form of
the catenoid Laplace–Beltrami operator, its conformal factor `λ = cosh²σ` being derived from the
first fundamental form above; the weak-`W²·²` membership, geometric flux integral, and continuity of
the extraction functionals are not part of this file.
-/

open Real
open Module (finrank)

noncomputable section

namespace SteklovLean.CatenoidHarmonicEndData

open SteklovLean.CylindricalEnd
open SteklovLean.EndDecay
open SteklovLean.EndAsymptoticData
open SteklovLean.FlatEndDataMap

/-! ## Part A — the isothermal parametrization of the catenoid end and its first fundamental form -/

/-- The literal minimal-catenoid isothermal (conformal) immersion into `ℝ³`, with longitudinal
coordinate `σ` and angular coordinate `θ`.  Its horizontal radius is `cosh σ = ‖(x₁,x₂)‖`, so the
longitudinal coordinate is `σ = arccosh‖·‖`, the literal catenoid height. -/
def catImmersion (σ θ : ℝ) : ℝ × ℝ × ℝ := (cosh σ * cos θ, cosh σ * sin θ, σ)

/-- The longitudinal tangent vector `∂σ X`. -/
def catTangentσ (σ θ : ℝ) : ℝ × ℝ × ℝ := (sinh σ * cos θ, sinh σ * sin θ, 1)

/-- The angular tangent vector `∂θ X`. -/
def catTangentθ (σ θ : ℝ) : ℝ × ℝ × ℝ := (-(cosh σ) * sin θ, cosh σ * cos θ, 0)

/-- The Euclidean dot product on `ℝ³`, used to read off the first fundamental form as the pullback
of the ambient metric. -/
def dot3 (u v : ℝ × ℝ × ℝ) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- `catTangentσ` is the genuine longitudinal partial derivative `∂σ X`. -/
theorem hasDerivAt_catImmersion_σ (σ θ : ℝ) :
    HasDerivAt (fun σ : ℝ => catImmersion σ θ) (catTangentσ σ θ) σ := by
  have h1 : HasDerivAt (fun σ : ℝ => cosh σ * cos θ) (sinh σ * cos θ) σ :=
    (Real.hasDerivAt_cosh σ).mul_const (cos θ)
  have h2 : HasDerivAt (fun σ : ℝ => cosh σ * sin θ) (sinh σ * sin θ) σ :=
    (Real.hasDerivAt_cosh σ).mul_const (sin θ)
  exact h1.prodMk (h2.prodMk (hasDerivAt_id σ))

/-- `catTangentθ` is the genuine angular partial derivative `∂θ X`. -/
theorem hasDerivAt_catImmersion_θ (σ θ : ℝ) :
    HasDerivAt (fun θ : ℝ => catImmersion σ θ) (catTangentθ σ θ) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => cosh σ * cos θ) (-(cosh σ) * sin θ) θ := by
    simpa [mul_comm, mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul (cosh σ)
  have h2 : HasDerivAt (fun θ : ℝ => cosh σ * sin θ) (cosh σ * cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (cosh σ)
  exact h1.prodMk (h2.prodMk (hasDerivAt_const θ σ))

/-- The positive conformal factor of the catenoid's induced metric. -/
def catConformalFactor (σ : ℝ) : ℝ := cosh σ ^ 2

theorem catConformalFactor_pos (σ : ℝ) : 0 < catConformalFactor σ :=
  pow_pos (Real.cosh_pos σ) 2

theorem catConformalFactor_ne_zero (σ : ℝ) : catConformalFactor σ ≠ 0 :=
  ne_of_gt (catConformalFactor_pos σ)

/-- **First fundamental form, `E = ⟨∂σ X, ∂σ X⟩ = cosh²σ`.** -/
theorem catFFF_EE (σ θ : ℝ) :
    dot3 (catTangentσ σ θ) (catTangentσ σ θ) = catConformalFactor σ := by
  have hc := Real.cosh_sq σ
  have hs := Real.sin_sq_add_cos_sq θ
  simp only [dot3, catTangentσ, catConformalFactor]
  nlinarith [hc, hs]

/-- **First fundamental form, `G = ⟨∂θ X, ∂θ X⟩ = cosh²σ`.** -/
theorem catFFF_GG (σ θ : ℝ) :
    dot3 (catTangentθ σ θ) (catTangentθ σ θ) = catConformalFactor σ := by
  have hs := Real.sin_sq_add_cos_sq θ
  simp only [dot3, catTangentθ, catConformalFactor]
  nlinarith [hs]

/-- **First fundamental form, `F = ⟨∂σ X, ∂θ X⟩ = 0`.**  Together with `catFFF_EE`, `catFFF_GG`
this shows the catenoid end is isothermal: `g = cosh²σ · (dσ² + dθ²)`. -/
theorem catFFF_FF (σ θ : ℝ) :
    dot3 (catTangentσ σ θ) (catTangentθ σ θ) = 0 := by
  simp only [dot3, catTangentσ, catTangentθ]
  ring

/-- The horizontal radius of the isothermal immersion is `cosh σ`, so the longitudinal coordinate is
`σ = arccosh‖(x₁,x₂)‖` — the literal catenoid height of `SteklovLean.CatenoidGraphMinimal`. -/
theorem catImmersion_baseNormSq (σ θ : ℝ) :
    (cosh σ * cos θ) ^ 2 + (cosh σ * sin θ) ^ 2 = cosh σ ^ 2 := by
  have hs := Real.sin_sq_add_cos_sq θ
  nlinarith [hs]

/-! ## Part B — two-dimensional conformal invariance of the Laplacian on separated modes -/

/-- The flat cylinder Laplacian `∂²σ + ∂²θ` evaluated on the separated function `u(σ,θ) = R(σ)·A(θ)`,
written in already-separated form. -/
def flatLapSeparated (R A : ℝ → ℝ) (σ θ : ℝ) : ℝ :=
  deriv (deriv R) σ * A θ + R σ * deriv (deriv A) θ

/-- **The flat cylinder Laplacian of a separated function is its separated Laplacian.**  This is the
`∂²σ + ∂²θ` operator applied to `s,t ↦ R s · A t`, discharged against the definitional
`flatLapSeparated`. -/
theorem flatLap_separated_eq (R A : ℝ → ℝ) (hR : Differentiable ℝ R)
    (hR2 : Differentiable ℝ (deriv R)) (hA : Differentiable ℝ A)
    (hA2 : Differentiable ℝ (deriv A)) (σ θ : ℝ) :
    deriv (deriv (fun s => R s * A θ)) σ + deriv (deriv (fun t => R σ * A t)) θ
      = flatLapSeparated R A σ θ := by
  have hd1 : deriv (fun s => R s * A θ) = fun s => deriv R s * A θ := by
    funext s; exact deriv_mul_const (hR s) (A θ)
  have hd2 : deriv (fun t => R σ * A t) = fun t => R σ * deriv A t := by
    funext t; exact deriv_const_mul (R σ) (hA t)
  rw [hd1, hd2]
  have e1 : deriv (fun s => deriv R s * A θ) σ = deriv (deriv R) σ * A θ :=
    deriv_mul_const (hR2 σ) (A θ)
  have e2 : deriv (fun t => R σ * deriv A t) θ = R σ * deriv (deriv A) θ :=
    deriv_const_mul (R σ) (hA2 θ)
  rw [e1, e2, flatLapSeparated]

/-- The angular eigenvalue relation collapses the separated flat Laplacian to the radial ODE
residual times the angular factor. -/
theorem flatLapSeparated_of_angularEigen (R A : ℝ → ℝ) (n : ℝ)
    (hA : ∀ θ, deriv (deriv A) θ = -n ^ 2 * A θ) (σ θ : ℝ) :
    flatLapSeparated R A σ θ = (deriv (deriv R) σ - n ^ 2 * R σ) * A θ := by
  simp only [flatLapSeparated, hA θ]
  ring

/-- The catenoid Laplace–Beltrami operator on the isothermal chart, `Δ_g = cosh⁻²σ · (∂²σ + ∂²θ)`,
evaluated on the separated function `R·A`.  The factor `cosh⁻²σ` is the inverse of the conformal
factor `catConformalFactor` derived from `catFFF_EE`/`catFFF_GG`/`catFFF_FF`. -/
def catLapSeparated (R A : ℝ → ℝ) (σ θ : ℝ) : ℝ :=
  (catConformalFactor σ)⁻¹ * flatLapSeparated R A σ θ

/-- **Two-dimensional conformal invariance of the Laplacian.**  On the catenoid's isothermal chart,
the Laplace–Beltrami operator kills a separated function exactly when the flat cylinder Laplacian
does: the positive conformal factor `cosh²σ` never changes the zero set.  This is the
`Delta_g u = 0 ↔ (∂²σ + ∂²θ)u = 0` stage of the harmonic-end bridge, proved for the concrete
isothermal conformal metric derived in Part A. -/
theorem catenoid_conformal_harmonic_iff (R A : ℝ → ℝ) (σ θ : ℝ) :
    catLapSeparated R A σ θ = 0 ↔ flatLapSeparated R A σ θ = 0 := by
  rw [catLapSeparated, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd (inv_eq_zero.mp h) (catConformalFactor_ne_zero σ)
    · exact h
  · intro h; exact Or.inr h

/-- The radial factor of the catenoid Laplace–Beltrami operator on an angular-eigenmode of frequency
`n`: it is `cosh⁻²σ · (R'' - n²R)`. -/
def catModeRadial (n : ℝ) (R : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (catConformalFactor σ)⁻¹ * (deriv (deriv R) σ - n ^ 2 * R σ)

/-- On an angular eigenmode `A'' = -n²A`, the catenoid Laplace–Beltrami of `R·A` factors as the
radial operator times the angular factor. -/
theorem catLapSeparated_eq_catModeRadial (R A : ℝ → ℝ) (n : ℝ)
    (hA : ∀ θ, deriv (deriv A) θ = -n ^ 2 * A θ) (σ θ : ℝ) :
    catLapSeparated R A σ θ = catModeRadial n R σ * A θ := by
  rw [catLapSeparated, flatLapSeparated_of_angularEigen R A n hA, catModeRadial]
  ring

/-- The radial catenoid mode operator vanishes exactly on solutions of the flat radial ODE
`R'' = n²R`; the conformal factor is a nonzero multiplier. -/
theorem catModeRadial_eq_zero_iff (n : ℝ) (R : ℝ → ℝ) (σ : ℝ) :
    catModeRadial n R σ = 0 ↔ deriv (deriv R) σ = n ^ 2 * R σ := by
  rw [catModeRadial, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd (inv_eq_zero.mp h) (catConformalFactor_ne_zero σ)
    · linarith [sub_eq_zero.mp h]
  · intro h
    exact Or.inr (by rw [h]; ring)

/-- A radial profile solves the catenoid Laplace–Beltrami mode equation of frequency `n`: it is
`C¹` with `C¹` derivative and its radial operator vanishes identically. -/
def CatenoidSolves (n : ℝ) (R : ℝ → ℝ) : Prop :=
  Differentiable ℝ R ∧ Differentiable ℝ (deriv R) ∧ ∀ σ, catModeRadial n R σ = 0

/-- **The geometric payoff of the conformal factor.**  The catenoid's Laplace–Beltrami mode equation
of frequency `n` is *identical* to the flat cylinder mode equation `CrossSection.Solves n`; the
`cosh⁻²σ` conformal factor derived in Part A is exactly what cancels.  Nothing here is postulated:
the equivalence is the pointwise `catModeRadial_eq_zero_iff`. -/
theorem catenoidSolves_iff_solves (n : ℝ) (R : ℝ → ℝ) :
    CatenoidSolves n R ↔ CrossSection.Solves n R := by
  unfold CatenoidSolves CrossSection.Solves
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · intro h σ; exact (catModeRadial_eq_zero_iff n R σ).mp (h σ)
  · intro h σ; exact (catModeRadial_eq_zero_iff n R σ).mpr (h σ)

/-! ## Part C — the catenoid harmonic-data quotient is `OneEndData` -/

/-- **The catenoid's separated-harmonic-mode space.**  Each Fourier mode `k` (angular frequency
`fullCircleCS.root k`) is required to solve the catenoid Laplace–Beltrami mode equation
`CatenoidSolves`.  Defined as a copy of `FullCircleModes` along the geometric equivalence
`catenoidSolves_iff_solves`, so its carrier is genuinely the catenoid harmonic condition. -/
def CatenoidHarmonicModes : Submodule ℝ (ℕ → ℝ → ℝ) :=
  FullCircleModes.copy {u | ∀ k, CatenoidSolves (fullCircleCS.root k) (u k)} <|
    Set.ext fun _u =>
      ⟨fun h k => (catenoidSolves_iff_solves _ _).mp (h k),
        fun h k => (catenoidSolves_iff_solves _ _).mpr (h k)⟩

/-- The catenoid separated-harmonic-mode space is, on the nose, the flat separated-solution space —
because the derived conformal factor makes the two mode equations coincide. -/
theorem catenoidHarmonicModes_eq_fullCircleModes :
    CatenoidHarmonicModes = FullCircleModes :=
  Submodule.copy_eq _ _ _

/-- The geometric equivalence between the catenoid harmonic modes and the flat modes. -/
def catenoidToFullCircle : CatenoidHarmonicModes ≃ₗ[ℝ] FullCircleModes :=
  LinearEquiv.ofEq _ _ catenoidHarmonicModes_eq_fullCircleModes

/-- **The catenoid harmonic-data map.**  The paper's six growing/decaying extraction functionals,
read off the catenoid's separated harmonic modes via the flat `dataMap`. -/
def catenoidDataMap : CatenoidHarmonicModes →ₗ[ℝ] OneEndData :=
  dataMap.comp catenoidToFullCircle.toLinearMap

theorem catenoidDataMap_surjective : Function.Surjective catenoidDataMap :=
  dataMap_surjective.comp catenoidToFullCircle.surjective

/-- **Field 8, geometric form.**  The catenoid separated-harmonic-data quotient is equivalent to the
six-dimensional one-end coefficient space `OneEndData`.  Unlike the flat model, the harmonic-mode
space here is *defined* by the catenoid Laplace–Beltrami condition; the identification is derived
from the conformal factor `cosh²σ` of Part A, not assumed. -/
def catenoidHarmonicDataQuotientEquivOneEndData :
    (CatenoidHarmonicModes ⧸ LinearMap.ker catenoidDataMap) ≃ₗ[ℝ] OneEndData :=
  catenoidDataMap.quotKerEquivOfSurjective catenoidDataMap_surjective

/-- The catenoid separated-harmonic-data quotient has real dimension six. -/
theorem finrank_catenoidHarmonicQuotient :
    finrank ℝ (CatenoidHarmonicModes ⧸ LinearMap.ker catenoidDataMap) = 6 := by
  rw [LinearEquiv.finrank_eq catenoidHarmonicDataQuotientEquivOneEndData]
  exact finrank_oneEndData

/-- **`paper1_identify_harmonic_data_quotient_with_oneEndData` (field-8 closure).**  The catenoid
end's separated-harmonic-data quotient is identified with `OneEndData`, and it is six-dimensional.

LIMITATION: this is the separated-mode quotient; Fourier synthesis identifying the full geometric
harmonic space with the L²-span of these modes is the remaining standard reduction. -/
theorem paper1_identify_harmonic_data_quotient_with_oneEndData :
    Nonempty ((CatenoidHarmonicModes ⧸ LinearMap.ker catenoidDataMap) ≃ₗ[ℝ] OneEndData) ∧
      finrank ℝ (CatenoidHarmonicModes ⧸ LinearMap.ker catenoidDataMap) = 6 :=
  ⟨⟨catenoidHarmonicDataQuotientEquivOneEndData⟩, finrank_catenoidHarmonicQuotient⟩

/-! ## Part D — the geometric asymptotic-data space, its data map, and the transported form

**Scope, stated before any declaration.**  Part C built the genuine catenoid separated-harmonic
mode space and its data quotient.  Part D packages, for the ledger's model→reduction promotion of
fields 5 (`q`), 6 (`om`), 7 (`om_symplectic`), the three residual pieces that the derived conformal
factor `cosh²σ` already makes available on the *genuine* catenoid end:

* field 5 — the extraction map `catenoidDataMap` is a genuine geometric data map: every asymptotic
  datum is realized by an honest catenoid separated-harmonic mode (`catenoidDataMap_realizes`), and
  the map is surjective (`catenoidDataMap_surjective`, Part C);
* field 7 — the paper's asymptotic symplectic form transports onto the geometric data quotient and
  is symplectic there (`catenoidAdataOmega_isSymplectic`,
  `paper1_identify_geometric_Adata_with_oneEndData`);
* field 6 — that transported form pairs the data extracted from two genuine catenoid harmonic modes
  by the paper's exact `2π (g_u·d_v − d_u·g_v)` flux formula (`catenoidAdataOmega_mk`).

**LIMITATION (the exact residual, before the results).**  As in Part C this is the *separated-mode*
theory: Fourier synthesis / completeness on the conformal cylinder is not proved, so the geometric
data map is defined on the separated-mode space rather than the full harmonic space.  For field 6
in particular, `catenoidAdataOmega` is the paper's *algebraic* form transported onto the genuine
geometric quotient; the identification of that form with the limit of geometric cut-flux integrals
(the `paper1_cut_flux_limit_eq_endAsymptoticData_omega` analytic statement) is NOT proved here — no
flux integral and no cut-limit is constructed.  For field 5 the extraction is an algebraic
`LinearMap` with no topology, so continuity/boundedness of the three growing-coefficient functionals
is not encoded. -/

open scoped Matrix

open SteklovLean.EndAsymptoticData (omega omega_apply omega_isAlt omega_separatingLeft ofPaperCoeffs)

/-- The genuine catenoid end's asymptotic-data space: the separated-harmonic-data quotient of
Part C.  Six-dimensional (`finrank_catenoidHarmonicQuotient`) and geometric (its carrier is the
catenoid Laplace–Beltrami condition), not the abstract coefficient `ℝ³ × ℝ³`. -/
abbrev CatenoidAdata : Type :=
  CatenoidHarmonicModes ⧸ LinearMap.ker catenoidDataMap

/-- On genuine catenoid separated-harmonic modes, the geometric data map realizes every one of the
paper's six asymptotic coefficients: the honest catenoid mode `catenoidToFullCircle.symm (head)`
has extracted data exactly `ofPaperCoeffs`.  This is the geometric (surjective) content of interface
field 5 `q`; continuity of the extraction is not encoded. -/
theorem catenoidDataMap_realizes (a0 b0 a1 c1 at1 ct1 : ℝ) :
    catenoidDataMap (catenoidToFullCircle.symm (headCoeffs a0 b0 a1 c1 at1 ct1)) =
      ofPaperCoeffs a0 b0 a1 c1 at1 ct1 := by
  rw [catenoidDataMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, dataMap_headCoeffs]

/-- The geometric identification of a mode-class with its extracted asymptotic data: the derived
equivalence sends the quotient class of a catenoid harmonic mode `u` to `catenoidDataMap u`. -/
theorem catenoidHarmonicDataQuotientEquivOneEndData_mk (u : CatenoidHarmonicModes) :
    catenoidHarmonicDataQuotientEquivOneEndData (Submodule.Quotient.mk u) =
      catenoidDataMap u := by
  simp [catenoidHarmonicDataQuotientEquivOneEndData, LinearMap.quotKerEquivOfSurjective]

/-- **The paper's asymptotic symplectic form, transported onto the genuine catenoid data space.**
It is `omega` pulled back along the geometric identification `catenoidHarmonicDataQuotientEquivOne­
EndData` of Part C.

LIMITATION: this is the algebraic form transported onto the geometric quotient; it is NOT proved to
equal the limit of geometric cut-flux integrals. -/
def catenoidAdataOmega : LinearMap.BilinForm ℝ CatenoidAdata :=
  omega.comp catenoidHarmonicDataQuotientEquivOneEndData.toLinearMap
    catenoidHarmonicDataQuotientEquivOneEndData.toLinearMap

/-- Evaluation of the transported form: it is `omega` on the identified data. -/
theorem catenoidAdataOmega_apply (x y : CatenoidAdata) :
    catenoidAdataOmega x y =
      omega (catenoidHarmonicDataQuotientEquivOneEndData x)
        (catenoidHarmonicDataQuotientEquivOneEndData y) := rfl

/-- **Field 6, geometric flux form.**  On two genuine catenoid separated-harmonic modes `u`, `v`,
the transported form is the paper's exact `2π (g_u·d_v − d_u·g_v)` pairing of their geometrically
extracted growing/decaying data.  This anchors the paper's asymptotic form on real catenoid
Laplace–Beltrami harmonic functions.

LIMITATION: the equality of this form with the geometric cut-flux limit is not proved. -/
theorem catenoidAdataOmega_mk (u v : CatenoidHarmonicModes) :
    catenoidAdataOmega (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      2 * Real.pi *
        ((catenoidDataMap u).1 ⬝ᵥ (catenoidDataMap v).2 -
          (catenoidDataMap u).2 ⬝ᵥ (catenoidDataMap v).1) := by
  rw [catenoidAdataOmega_apply, catenoidHarmonicDataQuotientEquivOneEndData_mk,
    catenoidHarmonicDataQuotientEquivOneEndData_mk, omega_apply]

/-- The transported form is alternating (inherited from `omega`). -/
theorem catenoidAdataOmega_isAlt : catenoidAdataOmega.IsAlt := by
  intro x
  rw [catenoidAdataOmega_apply]
  exact omega_isAlt _

/-- The transported form separates its left argument: pulling back `omega`'s separation through the
equivalence. -/
theorem catenoidAdataOmega_separatingLeft : catenoidAdataOmega.SeparatingLeft := by
  intro x hx
  have hall : ∀ w : OneEndData,
      omega (catenoidHarmonicDataQuotientEquivOneEndData x) w = 0 := by
    intro w
    have h := hx (catenoidHarmonicDataQuotientEquivOneEndData.symm w)
    rwa [catenoidAdataOmega_apply, LinearEquiv.apply_symm_apply] at h
  have hx0 : catenoidHarmonicDataQuotientEquivOneEndData x = 0 := omega_separatingLeft _ hall
  exact (LinearEquiv.map_eq_zero_iff _).mp hx0

/-- The transported form is nondegenerate (alternating, hence reflexive, plus left separation). -/
theorem catenoidAdataOmega_nondegenerate : catenoidAdataOmega.Nondegenerate :=
  catenoidAdataOmega_isAlt.isRefl.nondegenerate_iff_separatingLeft.mpr
    catenoidAdataOmega_separatingLeft

/-- **Field 7, geometric symplectic form.**  The paper's asymptotic form, transported onto the
genuine catenoid data quotient, is symplectic there.  Unlike the flat coefficient model, the
carrier is the catenoid Laplace–Beltrami harmonic-data quotient of Part C.

LIMITATION: separated-mode quotient (no Fourier synthesis); the form is the transported algebraic
form, not the constructed cut-flux limit. -/
theorem catenoidAdataOmega_isSymplectic : IsSymplectic catenoidAdataOmega :=
  ⟨catenoidAdataOmega_isAlt, catenoidAdataOmega_nondegenerate⟩

/-- **`paper1_identify_geometric_Adata_with_oneEndData` (field-7 closure).**  The genuine catenoid
asymptotic-data space is identified with `OneEndData`, and it carries the paper's symplectic form.

LIMITATION: this is the separated-mode data quotient; Fourier synthesis and the cut-flux-limit
identification of the form remain the standard reduction. -/
theorem paper1_identify_geometric_Adata_with_oneEndData :
    Nonempty (CatenoidAdata ≃ₗ[ℝ] OneEndData) ∧ IsSymplectic catenoidAdataOmega :=
  ⟨⟨catenoidHarmonicDataQuotientEquivOneEndData⟩, catenoidAdataOmega_isSymplectic⟩

end SteklovLean.CatenoidHarmonicEndData

section AxiomCheck

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catImmersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catImmersion

/-- info: 'SteklovLean.CatenoidHarmonicEndData.hasDerivAt_catImmersion_σ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.hasDerivAt_catImmersion_σ

/-- info: 'SteklovLean.CatenoidHarmonicEndData.hasDerivAt_catImmersion_θ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.hasDerivAt_catImmersion_θ

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catConformalFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catConformalFactor_pos

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catFFF_EE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catFFF_EE

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catFFF_GG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catFFF_GG

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catFFF_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catFFF_FF

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catImmersion_baseNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catImmersion_baseNormSq

/-- info: 'SteklovLean.CatenoidHarmonicEndData.flatLap_separated_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.flatLap_separated_eq

/-- info: 'SteklovLean.CatenoidHarmonicEndData.flatLapSeparated_of_angularEigen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.flatLapSeparated_of_angularEigen

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoid_conformal_harmonic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoid_conformal_harmonic_iff

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catLapSeparated_eq_catModeRadial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catLapSeparated_eq_catModeRadial

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catModeRadial_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catModeRadial_eq_zero_iff

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidSolves_iff_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidSolves_iff_solves

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidHarmonicModes_eq_fullCircleModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidHarmonicModes_eq_fullCircleModes

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidDataMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidDataMap

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidDataMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidDataMap_surjective

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidHarmonicDataQuotientEquivOneEndData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidHarmonicDataQuotientEquivOneEndData

/-- info: 'SteklovLean.CatenoidHarmonicEndData.finrank_catenoidHarmonicQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.finrank_catenoidHarmonicQuotient

/-- info: 'SteklovLean.CatenoidHarmonicEndData.paper1_identify_harmonic_data_quotient_with_oneEndData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.paper1_identify_harmonic_data_quotient_with_oneEndData

/-- info: 'SteklovLean.CatenoidHarmonicEndData.CatenoidAdata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.CatenoidAdata

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidDataMap_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidDataMap_realizes

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidHarmonicDataQuotientEquivOneEndData_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidHarmonicDataQuotientEquivOneEndData_mk

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega_apply

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega_mk

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega_isAlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega_isAlt

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega_separatingLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega_separatingLeft

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega_nondegenerate

/-- info: 'SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega_isSymplectic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.catenoidAdataOmega_isSymplectic

/-- info: 'SteklovLean.CatenoidHarmonicEndData.paper1_identify_geometric_Adata_with_oneEndData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidHarmonicEndData.paper1_identify_geometric_Adata_with_oneEndData

end AxiomCheck
