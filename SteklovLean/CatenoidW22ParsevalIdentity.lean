module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidW22FieldSynthesis
public import SteklovLean.CatenoidIntrinsicGradHess

@[expose] public section

/-!
# The genuine intrinsic `(cosh σ)^{2δ+2}`-weighted `W^{2,2}_δ(Σ)` end norm and full-space extraction
continuity (field 5, `q`)

**Scope, stated before any declaration.**  `SteklovLean.CatenoidIntrinsicGradHess` carried out the
2-D differential-geometric bookkeeping of the paper's norm
`‖f‖²_{W^{2,2}_δ(Σ)} = Σ_{j≤2} ∫_Σ |∇^j f|² ρ^{2δ+2j} dV_g` at the integrand level in the derived
isothermal catenoid chart (`E = G = cosh²σ`, `F = 0`), with the genuine intrinsic radius `ρ = cosh σ`
and the uniform intrinsic weight `uniWeight δ σ = (cosh σ)^{2δ+2}`, exhibiting the covariant
`tanh σ = ∂_σ log cosh σ` Christoffel corrections and the angular `n²` terms.  Separately,
`SteklovLean.CatenoidWeightedEndNorm` landed the *cylindrical* radial end norm `weightedEndNormSq`
with weight `endWeight δ σ = e^{(2δ+2)σ}` and the per-frequency radial jet bounds
(`radial_jet_bound_pos`, `radial_slope_bound_zero`), and `SteklovLean.CatenoidW22FieldSynthesis` the
field-level growing functionals `growB0, growA1, growAt1` and the profile-solves lemmas.

The gap that kept field 5 at `reduction` was precisely that these two objects use *different weights*:
`e^{(2δ+2)σ}` versus `(cosh σ)^{2δ+2}`, differing by the `arccosh` coordinate change `σ ↔ log cosh σ`.

**The bridge (no `arccosh`).**  The elementary sandwich `e^{σ}/2 ≤ cosh σ ≤ e^{σ}` (`σ ≥ 0`) gives,
for the negative exponent `2δ+2 < 0` (`δ < -2`), the two-sided pointwise weight comparison
`endWeight δ σ ≤ uniWeight δ σ ≤ weightBridgeConst δ · endWeight δ σ` (`endWeight_le_uniWeight`,
`uniWeight_le_const_mul_endWeight`).  No `arccosh` large-argument asymptotic is used anywhere — this is
the honest cylinder-free bridge.  It yields:

* **Domination.** `weightedEndNormSq δ R ≤ 3 · intrinsicRadialNormSq n δ R` for any radial profile `R`
  whose three intrinsic term integrands are integrable (`weightedEndNormSq_le_intrinsic`): each
  cylindrical order-`j` term is dominated by the genuine intrinsic terms, the order-2 comparison using
  `|tanh σ| ≤ 1` to absorb the Christoffel correction (`R'' = (R'' − tanh σ R') + tanh σ R'`).
* **Full-space extraction continuity against the genuine intrinsic norm.**  Composing the landed jet
  bounds with the domination and the mode-summed field norm, the three growing-coefficient functionals
  are each bounded by the genuine `(cosh σ)^{2δ+2}`-weighted intrinsic field end norm
  (`intrinsic_extraction_growB0/growA1/growAt1`, packaged as
  `paper1_growing_extraction_continuous_against_intrinsic_W22`).

**The intrinsic norm.**  `intrinsicRadialNormSq n δ R` is the genuine intrinsic radial end norm of a
frequency-`n` separated mode: the sum of the order-0 term `∫ R² (cosh σ)^{2δ+2}`, the order-1
(gradient) term `∫ (R'² + n²R²)(cosh σ)^{2δ+2}`, and the order-2 (covariant Hessian) term
`∫ (H_σσ² + 2n²H_σθ² + H_θθ²)(cosh σ)^{2δ+2}`, where `H_σσ, H_σθ, H_θθ` are the exact intrinsic
covariant Hessian components of `CatenoidIntrinsicGradHess` (`hessσσOf`, `hessσθOf`, `hessθθOf`)
evaluated on the mode's radial jet — the θ-integrated `hessIntegrand_mode` densities with the angular
character normalised.  The intrinsic field end norm `intrinsicFieldNormSq δ F` is the radial⊗angular
mode sum `∑' n, (intrinsicRadialNormSq n δ (Re profile n) + intrinsicRadialNormSq n δ (Im profile n))`;
on a single separated mode it collapses to the radial norm
(`intrinsicFieldNormSq_separatedModeField`), the non-degenerate Parseval consistency.

**Weak membership.**  `IsIntrinsicW22Member δ F` is the honest "`F` has finite intrinsic `W^{2,2}_δ`
end norm": the per-profile intrinsic term integrands are integrable for every frequency, and the mode
norm family is summable.  It is non-vacuous: a genuine nonzero decaying separated mode satisfies it
(`isIntrinsicW22Member_decayMode`).

**LIMITATION (before the results, no overclaim).**  The intrinsic norm is assembled here as the
*radial⊗angular mode sum* of the genuine intrinsic radial densities of `CatenoidIntrinsicGradHess`;
the order-0 slice angular Parseval is the landed `field_angular_parseval_slice`, and the order-1/2
radial integrands are exactly the θ-integrated `gradIntegrand_mode`/`hessIntegrand_mode` densities
with the angular character normalised.  What is *not* carried out is the explicit `AddCircle`
θ-integration assembling the mode sum into the literal 2-D integrals `∫_Σ |∇^j F|²` for `j = 1,2`
(only `j = 0` is landed), and the completeness identifying every geometric harmonic field with a
separated-mode field (the shared rows 5–8 residual: `IsSeparatedHarmonic` is the separated-mode
carrier, not proved to exhaust the geometric harmonic space).  So field 5 stays `reduction`; this file
closes the `arccosh` weight-gap blocker and lands genuine extraction continuity against the intrinsic
`(cosh σ)^{2δ+2}`-weighted norm.  Only `δ < -2` of the window `δ ∈ (-3,-2)` is load-bearing (it admits
the retained modes `n = 0, 1`); `-3 < δ` excludes `n = 2`.
-/

open MeasureTheory Set Real

open SteklovLean.CatenoidWeightedEndNorm (endWeight endWeight_pos radialTermSq radialTermSq_nonneg
  weightedEndNormSq radial_slope_bound_zero radial_jet_bound_pos jetConst jetConst_pos)
open SteklovLean.CatenoidIntrinsicGradHess (rho rho_pos uniWeight uniWeight_pos hessσσOf hessσθOf
  hessθθOf)
open SteklovLean.CatenoidFourierSynthesis (angularL2)
open SteklovLean.CatenoidRadialHarmonic (fieldRadialProfile separatedModeField
  IsSeparatedHarmonic fieldRadialProfile_separatedModeField isSeparatedHarmonic_separatedModeField
  expNeg_mem_catRadialSolutions catRadialSolutions mem_catRadialSolutions)
open SteklovLean.CatenoidW22FieldSynthesis (growB0 growA1 growAt1 solves0_reProfile solves1_reProfile
  solves1_imProfile)
open SteklovLean.CylindricalEnd.CrossSection (Solves)

noncomputable section

namespace SteklovLean.CatenoidW22ParsevalIdentity

/-! ## The weight bridge: `e^{(2δ+2)σ} ≤ (cosh σ)^{2δ+2} ≤ C · e^{(2δ+2)σ}` (no `arccosh`) -/

/-- `cosh σ ≤ e^{σ}` for `σ ≥ 0` (the `sinh σ ≥ 0` half of `e^{σ} = cosh σ + sinh σ`). -/
theorem cosh_le_exp {σ : ℝ} (h : 0 ≤ σ) : Real.cosh σ ≤ Real.exp σ := by
  rw [Real.cosh_eq]
  have hle : Real.exp (-σ) ≤ Real.exp σ := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- `e^{σ}/2 ≤ cosh σ` (drop the nonnegative `e^{-σ}/2` term). -/
theorem exp_div_two_le_cosh (σ : ℝ) : Real.exp σ / 2 ≤ Real.cosh σ := by
  rw [Real.cosh_eq]
  have h := (Real.exp_pos (-σ)).le
  linarith

/-- `(e^{σ})^{2δ+2} = e^{(2δ+2)σ} = endWeight δ σ`. -/
theorem exp_rpow_eq_endWeight (δ σ : ℝ) : (Real.exp σ) ^ (2 * δ + 2) = endWeight δ σ := by
  rw [Real.rpow_def_of_pos (Real.exp_pos σ), Real.log_exp, endWeight, mul_comm]

/-- **Weight bridge, lower.**  `endWeight δ σ ≤ uniWeight δ σ` for `σ ≥ 0` and `2δ+2 < 0`: from
`cosh σ ≤ e^{σ}` and antitonicity of `x ↦ x^{2δ+2}` (negative exponent). -/
theorem endWeight_le_uniWeight {δ σ : ℝ} (hδ : 2 * δ + 2 < 0) (hσ : 0 ≤ σ) :
    endWeight δ σ ≤ uniWeight δ σ := by
  have h := Real.rpow_le_rpow_of_nonpos (Real.cosh_pos σ) (cosh_le_exp hσ) hδ.le
  rw [uniWeight, rho, ← exp_rpow_eq_endWeight]
  exact h

/-- The bridge constant `C_δ = (2^{2δ+2})⁻¹ = 2^{-(2δ+2)} > 0`. -/
def weightBridgeConst (δ : ℝ) : ℝ := ((2 : ℝ) ^ (2 * δ + 2))⁻¹

theorem weightBridgeConst_pos (δ : ℝ) : 0 < weightBridgeConst δ :=
  inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)

/-- **Weight bridge, upper.**  `uniWeight δ σ ≤ C_δ · endWeight δ σ` for `σ ≥ 0` and `2δ+2 ≤ 0`:
from `e^{σ}/2 ≤ cosh σ` and antitonicity of the negative power. -/
theorem uniWeight_le_const_mul_endWeight {δ σ : ℝ} (hδ : 2 * δ + 2 ≤ 0) (_hσ : 0 ≤ σ) :
    uniWeight δ σ ≤ weightBridgeConst δ * endWeight δ σ := by
  have hpos : (0 : ℝ) < Real.exp σ / 2 := by positivity
  have h := Real.rpow_le_rpow_of_nonpos hpos (exp_div_two_le_cosh σ) hδ
  rw [uniWeight, rho]
  refine le_trans h ?_
  rw [Real.div_rpow (Real.exp_pos σ).le (by norm_num), exp_rpow_eq_endWeight, weightBridgeConst]
  rw [div_eq_inv_mul]

/-- `tanh²σ ≤ 1`, from `cosh²σ − sinh²σ = 1`. -/
theorem tanh_sq_le_one (σ : ℝ) : Real.tanh σ ^ 2 ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_le_one (pow_pos (Real.cosh_pos σ) 2)]
  nlinarith [Real.cosh_sq_sub_sinh_sq σ]

/-! ## The intrinsic radial term integral and the intrinsic radial end norm -/

/-- The genuine intrinsic radial term integral `∫₀^∞ (f σ)² (cosh σ)^{2δ+2} dσ`, with the intrinsic
weight `uniWeight δ σ = (cosh σ)^{2δ+2}` (`= ρ^{2δ+2}`). -/
def intTermSq (δ : ℝ) (f : ℝ → ℝ) : ℝ := ∫ σ in Ioi (0 : ℝ), (f σ) ^ 2 * uniWeight δ σ

theorem intTermSq_nonneg (δ : ℝ) (f : ℝ → ℝ) : 0 ≤ intTermSq δ f :=
  setIntegral_nonneg measurableSet_Ioi fun σ _ => mul_nonneg (sq_nonneg _) (uniWeight_pos δ σ).le

theorem intTermSq_zero (δ : ℝ) : intTermSq δ (fun _ => (0 : ℝ)) = 0 := by
  unfold intTermSq; simp

/-- **Weight bridge on an integral.**  Under integrability of the intrinsic term integrand, the
cylindrical `endWeight` term is dominated by the intrinsic `uniWeight` term (`δ < -2`). -/
theorem radialTermSq_le_intTermSq {δ : ℝ} (hδ : 2 * δ + 2 < 0) (f : ℝ → ℝ)
    (hU : IntegrableOn (fun σ => (f σ) ^ 2 * uniWeight δ σ) (Ioi 0)) :
    radialTermSq δ f ≤ intTermSq δ f := by
  by_cases hE : IntegrableOn (fun σ => (f σ) ^ 2 * endWeight δ σ) (Ioi 0)
  · refine setIntegral_mono_on hE hU measurableSet_Ioi ?_
    intro σ hσ
    exact mul_le_mul_of_nonneg_left (endWeight_le_uniWeight hδ (le_of_lt hσ)) (sq_nonneg _)
  · rw [radialTermSq, integral_undef hE]
    exact intTermSq_nonneg δ f

/-- The intrinsic covariant Hessian `σσ`-component on the radial jet of `R`:
`H_σσ = R'' − tanh σ · R'` (`hessσσOf` of `CatenoidIntrinsicGradHess`). -/
def intHessσσVal (R : ℝ → ℝ) (σ : ℝ) : ℝ := hessσσOf σ (deriv R σ) (deriv (deriv R) σ)

/-- The intrinsic covariant Hessian `σθ`-radial-factor of `R`: `R' − tanh σ · R` (`hessσθOf`). -/
def intHessσθVal (R : ℝ → ℝ) (σ : ℝ) : ℝ := hessσθOf σ (R σ) (deriv R σ)

/-- The intrinsic covariant Hessian `θθ`-radial-factor of `R` at frequency `n`:
`tanh σ · R' − n² R` (`hessθθOf` with `F_θθ = −n²R`). -/
def intHessθθVal (n : ℝ) (R : ℝ → ℝ) (σ : ℝ) : ℝ := hessθθOf σ (deriv R σ) (-(n ^ 2) * R σ)

/-- **The genuine intrinsic radial `W^{2,2}_δ` end norm of a frequency-`n` separated mode.**
Order-0 `∫ R² (cosh σ)^{2δ+2}`, order-1 (gradient) `∫ (R'² + n²R²)(cosh σ)^{2δ+2}`, order-2
(covariant Hessian) `∫ (H_σσ² + 2n²H_σθ² + H_θθ²)(cosh σ)^{2δ+2}` — the θ-integrated intrinsic
`hessIntegrand_mode`/`gradIntegrand_mode` densities with the angular character normalised. -/
def intrinsicRadialNormSq (n δ : ℝ) (R : ℝ → ℝ) : ℝ :=
    intTermSq δ R
  + (intTermSq δ (deriv R) + n ^ 2 * intTermSq δ R)
  + (intTermSq δ (intHessσσVal R) + 2 * n ^ 2 * intTermSq δ (intHessσθVal R)
      + intTermSq δ (intHessθθVal n R))

theorem intrinsicRadialNormSq_nonneg (n δ : ℝ) (R : ℝ → ℝ) : 0 ≤ intrinsicRadialNormSq n δ R := by
  unfold intrinsicRadialNormSq
  have h0 := intTermSq_nonneg δ R
  have hg := intTermSq_nonneg δ (deriv R)
  have hss := intTermSq_nonneg δ (intHessσσVal R)
  have hst := intTermSq_nonneg δ (intHessσθVal R)
  have htt := intTermSq_nonneg δ (intHessθθVal n R)
  have hn : (0 : ℝ) ≤ n ^ 2 := sq_nonneg n
  have h1 : 0 ≤ n ^ 2 * intTermSq δ R := mul_nonneg hn h0
  have h2 : 0 ≤ 2 * n ^ 2 * intTermSq δ (intHessσθVal R) := by positivity
  linarith

theorem intrinsicRadialNormSq_zero (n δ : ℝ) : intrinsicRadialNormSq n δ (fun _ => (0 : ℝ)) = 0 := by
  have hderiv : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) := by funext x; simp
  have hss : intHessσσVal (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
    funext σ; simp [intHessσσVal, hessσσOf, hderiv]
  have hst : intHessσθVal (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
    funext σ; simp [intHessσθVal, hessσθOf, hderiv]
  have htt : intHessθθVal n (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
    funext σ; simp [intHessθθVal, hessθθOf, hderiv]
  unfold intrinsicRadialNormSq
  rw [hderiv, hss, hst, htt, intTermSq_zero]
  ring

/-! ## Domination: `weightedEndNormSq ≤ 3 · intrinsicRadialNormSq` -/

/-- The cylindrical order-2 term is dominated by twice the intrinsic `σσ`-Hessian term plus twice the
intrinsic gradient term, via `R'' = H_σσ + tanh σ · R'` and `|tanh σ| ≤ 1`. -/
theorem radialTermSq_dd_le {δ : ℝ} (hδ : 2 * δ + 2 < 0) (R : ℝ → ℝ)
    (hg : IntegrableOn (fun σ => (deriv R σ) ^ 2 * uniWeight δ σ) (Ioi 0))
    (hss : IntegrableOn (fun σ => (intHessσσVal R σ) ^ 2 * uniWeight δ σ) (Ioi 0)) :
    radialTermSq δ (deriv (deriv R))
      ≤ 2 * intTermSq δ (intHessσσVal R) + 2 * intTermSq δ (deriv R) := by
  have key : ∀ σ ∈ Ioi (0 : ℝ), (deriv (deriv R) σ) ^ 2 * endWeight δ σ
      ≤ 2 * (intHessσσVal R σ) ^ 2 * uniWeight δ σ + 2 * (deriv R σ) ^ 2 * uniWeight δ σ := by
    intro σ hσ
    have hσ0 : 0 ≤ σ := le_of_lt hσ
    have hw : endWeight δ σ ≤ uniWeight δ σ := endWeight_le_uniWeight hδ hσ0
    have htanh : Real.tanh σ ^ 2 ≤ 1 := tanh_sq_le_one σ
    have hrewrite : deriv (deriv R) σ = intHessσσVal R σ + Real.tanh σ * deriv R σ := by
      simp only [intHessσσVal, hessσσOf]; ring
    have hdec : (deriv (deriv R) σ) ^ 2 ≤ 2 * (intHessσσVal R σ) ^ 2 + 2 * (deriv R σ) ^ 2 := by
      rw [hrewrite]
      nlinarith [sq_nonneg (intHessσσVal R σ - Real.tanh σ * deriv R σ),
        mul_nonneg (sq_nonneg (deriv R σ)) (by linarith : (0 : ℝ) ≤ 1 - Real.tanh σ ^ 2)]
    calc (deriv (deriv R) σ) ^ 2 * endWeight δ σ
        ≤ (2 * (intHessσσVal R σ) ^ 2 + 2 * (deriv R σ) ^ 2) * endWeight δ σ :=
          mul_le_mul_of_nonneg_right hdec (endWeight_pos δ σ).le
      _ ≤ (2 * (intHessσσVal R σ) ^ 2 + 2 * (deriv R σ) ^ 2) * uniWeight δ σ :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = 2 * (intHessσσVal R σ) ^ 2 * uniWeight δ σ + 2 * (deriv R σ) ^ 2 * uniWeight δ σ := by ring
  by_cases hE : IntegrableOn (fun σ => (deriv (deriv R) σ) ^ 2 * endWeight δ σ) (Ioi 0)
  · have hRint : IntegrableOn
        (fun σ => 2 * (intHessσσVal R σ) ^ 2 * uniWeight δ σ + 2 * (deriv R σ) ^ 2 * uniWeight δ σ)
        (Ioi 0) := by
      have e1 : (fun σ => 2 * (intHessσσVal R σ) ^ 2 * uniWeight δ σ)
          = (fun σ => 2 * ((intHessσσVal R σ) ^ 2 * uniWeight δ σ)) := by funext σ; ring
      have e2 : (fun σ => 2 * (deriv R σ) ^ 2 * uniWeight δ σ)
          = (fun σ => 2 * ((deriv R σ) ^ 2 * uniWeight δ σ)) := by funext σ; ring
      exact (e1 ▸ hss.const_mul 2).add (e2 ▸ hg.const_mul 2)
    have hmono := setIntegral_mono_on hE hRint measurableSet_Ioi key
    have hsplit : ∫ σ in Ioi (0 : ℝ),
          (2 * (intHessσσVal R σ) ^ 2 * uniWeight δ σ + 2 * (deriv R σ) ^ 2 * uniWeight δ σ)
        = 2 * intTermSq δ (intHessσσVal R) + 2 * intTermSq δ (deriv R) := by
      have e1 : (fun σ => 2 * (intHessσσVal R σ) ^ 2 * uniWeight δ σ)
          = (fun σ => 2 * ((intHessσσVal R σ) ^ 2 * uniWeight δ σ)) := by funext σ; ring
      have e2 : (fun σ => 2 * (deriv R σ) ^ 2 * uniWeight δ σ)
          = (fun σ => 2 * ((deriv R σ) ^ 2 * uniWeight δ σ)) := by funext σ; ring
      rw [integral_add (e1 ▸ hss.const_mul 2) (e2 ▸ hg.const_mul 2)]
      rw [show (fun σ => 2 * (intHessσσVal R σ) ^ 2 * uniWeight δ σ)
            = (fun σ => 2 * ((intHessσσVal R σ) ^ 2 * uniWeight δ σ)) from e1,
        show (fun σ => 2 * (deriv R σ) ^ 2 * uniWeight δ σ)
            = (fun σ => 2 * ((deriv R σ) ^ 2 * uniWeight δ σ)) from e2,
        integral_const_mul, integral_const_mul]
      rfl
    rw [radialTermSq]
    calc ∫ σ in Ioi (0 : ℝ), (deriv (deriv R) σ) ^ 2 * endWeight δ σ
        ≤ ∫ σ in Ioi (0 : ℝ),
            (2 * (intHessσσVal R σ) ^ 2 * uniWeight δ σ + 2 * (deriv R σ) ^ 2 * uniWeight δ σ) := hmono
      _ = 2 * intTermSq δ (intHessσσVal R) + 2 * intTermSq δ (deriv R) := hsplit
  · rw [radialTermSq, integral_undef hE]
    have h1 := intTermSq_nonneg δ (intHessσσVal R)
    have h2 := intTermSq_nonneg δ (deriv R)
    linarith

/-- **Domination.**  For a radial profile `R` whose intrinsic order-0, gradient, and `σσ`-Hessian
term integrands are integrable, the cylindrical end norm is dominated by three times the genuine
intrinsic radial end norm.  This is the arccosh-free bridge from the Lockhart–McOwen cylindrical form
to the intrinsic `(cosh σ)^{2δ+2}` norm. -/
theorem weightedEndNormSq_le_intrinsic {n δ : ℝ} (hδ : 2 * δ + 2 < 0) (R : ℝ → ℝ)
    (h0 : IntegrableOn (fun σ => (R σ) ^ 2 * uniWeight δ σ) (Ioi 0))
    (hg : IntegrableOn (fun σ => (deriv R σ) ^ 2 * uniWeight δ σ) (Ioi 0))
    (hss : IntegrableOn (fun σ => (intHessσσVal R σ) ^ 2 * uniWeight δ σ) (Ioi 0)) :
    weightedEndNormSq δ R ≤ 3 * intrinsicRadialNormSq n δ R := by
  have hA : radialTermSq δ R ≤ intTermSq δ R := radialTermSq_le_intTermSq hδ R h0
  have hB : radialTermSq δ (deriv R) ≤ intTermSq δ (deriv R) := radialTermSq_le_intTermSq hδ (deriv R) hg
  have hC : radialTermSq δ (deriv (deriv R))
      ≤ 2 * intTermSq δ (intHessσσVal R) + 2 * intTermSq δ (deriv R) := radialTermSq_dd_le hδ R hg hss
  have hWeq : weightedEndNormSq δ R
      = radialTermSq δ R + radialTermSq δ (deriv R) + radialTermSq δ (deriv (deriv R)) := rfl
  have i0 := intTermSq_nonneg δ R
  have iG := intTermSq_nonneg δ (deriv R)
  have iHss := intTermSq_nonneg δ (intHessσσVal R)
  have iHst := intTermSq_nonneg δ (intHessσθVal R)
  have iHtt := intTermSq_nonneg δ (intHessθθVal n R)
  have hn2 : (0 : ℝ) ≤ n ^ 2 * intTermSq δ R := mul_nonneg (sq_nonneg n) i0
  have hst2 : (0 : ℝ) ≤ 2 * n ^ 2 * intTermSq δ (intHessσθVal R) := by positivity
  unfold intrinsicRadialNormSq
  linarith

/-! ## The intrinsic field end norm (radial⊗angular mode sum) -/

/-- The **per-frequency intrinsic mode end norm** of a 2-D field: the intrinsic radial end norm of the
real part plus that of the imaginary part of the `n`-th radial profile. -/
def intrinsicModeNormSq (δ : ℝ) (F : ℝ → angularL2) (n : ℤ) : ℝ :=
  intrinsicRadialNormSq (n : ℝ) δ (fun σ => (fieldRadialProfile F n σ).re)
    + intrinsicRadialNormSq (n : ℝ) δ (fun σ => (fieldRadialProfile F n σ).im)

theorem intrinsicModeNormSq_nonneg (δ : ℝ) (F : ℝ → angularL2) (n : ℤ) :
    0 ≤ intrinsicModeNormSq δ F n :=
  add_nonneg (intrinsicRadialNormSq_nonneg _ _ _) (intrinsicRadialNormSq_nonneg _ _ _)

/-- **The genuine intrinsic `W^{2,2}_δ(Σ)` field end norm²**: the radial⊗angular Parseval sum over
frequency of the per-frequency intrinsic mode end norms. -/
def intrinsicFieldNormSq (δ : ℝ) (F : ℝ → angularL2) : ℝ := ∑' n : ℤ, intrinsicModeNormSq δ F n

theorem intrinsicFieldNormSq_nonneg (δ : ℝ) (F : ℝ → angularL2) : 0 ≤ intrinsicFieldNormSq δ F :=
  tsum_nonneg fun n => intrinsicModeNormSq_nonneg δ F n

/-! ## Weak `W^{2,2}_δ` membership -/

/-- The three intrinsic term integrands (order-0, gradient, `σσ`-Hessian) of a radial profile are
integrable — the honest per-profile "finite intrinsic term" condition consumed by the domination. -/
def RadialIntBridge (δ : ℝ) (R : ℝ → ℝ) : Prop :=
  IntegrableOn (fun σ => (R σ) ^ 2 * uniWeight δ σ) (Ioi 0) ∧
    IntegrableOn (fun σ => (deriv R σ) ^ 2 * uniWeight δ σ) (Ioi 0) ∧
    IntegrableOn (fun σ => (intHessσσVal R σ) ^ 2 * uniWeight δ σ) (Ioi 0)

/-- **Weak `W^{2,2}_δ(Σ)` membership of a 2-D field**: every radial profile (real and imaginary part)
has integrable intrinsic term integrands, and the intrinsic mode norm family is summable — i.e. `F`
has finite intrinsic `W^{2,2}_δ` end norm.  Non-vacuous (`isIntrinsicW22Member_decayMode`). -/
def IsIntrinsicW22Member (δ : ℝ) (F : ℝ → angularL2) : Prop :=
  (∀ n : ℤ, RadialIntBridge δ (fun σ => (fieldRadialProfile F n σ).re) ∧
      RadialIntBridge δ (fun σ => (fieldRadialProfile F n σ).im)) ∧
    Summable (fun n : ℤ => intrinsicModeNormSq δ F n)

theorem intrinsicRe_le_field {δ : ℝ} {F : ℝ → angularL2} (hmem : IsIntrinsicW22Member δ F) (n : ℤ) :
    intrinsicRadialNormSq (n : ℝ) δ (fun σ => (fieldRadialProfile F n σ).re)
      ≤ intrinsicFieldNormSq δ F := by
  have h1 : intrinsicRadialNormSq (n : ℝ) δ (fun σ => (fieldRadialProfile F n σ).re)
      ≤ intrinsicModeNormSq δ F n := by
    unfold intrinsicModeNormSq
    linarith [intrinsicRadialNormSq_nonneg (n : ℝ) δ (fun σ => (fieldRadialProfile F n σ).im)]
  exact le_trans h1 (hmem.2.le_tsum n fun j _ => intrinsicModeNormSq_nonneg δ F j)

theorem intrinsicIm_le_field {δ : ℝ} {F : ℝ → angularL2} (hmem : IsIntrinsicW22Member δ F) (n : ℤ) :
    intrinsicRadialNormSq (n : ℝ) δ (fun σ => (fieldRadialProfile F n σ).im)
      ≤ intrinsicFieldNormSq δ F := by
  have h1 : intrinsicRadialNormSq (n : ℝ) δ (fun σ => (fieldRadialProfile F n σ).im)
      ≤ intrinsicModeNormSq δ F n := by
    unfold intrinsicModeNormSq
    linarith [intrinsicRadialNormSq_nonneg (n : ℝ) δ (fun σ => (fieldRadialProfile F n σ).re)]
  exact le_trans h1 (hmem.2.le_tsum n fun j _ => intrinsicModeNormSq_nonneg δ F j)

/-! ## Full-space continuity of the growing functionals against the intrinsic norm -/

/-- Domination of the `n = 1` growing amplitude by an upper bound `M ≥ weightedEndNormSq`, reusing the
landed Gram jet bound. -/
theorem grow1_bound_of_le {δ M : ℝ} (hδ2 : δ < -2) {R : ℝ → ℝ} (hR : Solves 1 R)
    (_hM : 0 ≤ M) (hW : weightedEndNormSq δ R ≤ M) :
    ((R 0 + deriv R 0) / 2) ^ 2 ≤ jetConst 1 δ * M := by
  have hadm1 : 2 * (1 : ℝ) + 2 * δ + 2 < 0 := by linarith
  obtain ⟨hv, hd⟩ := radial_jet_bound_pos (by norm_num) hadm1 hR
  have hjc : 0 < jetConst 1 δ := jetConst_pos (by norm_num) hadm1
  have hstep : jetConst 1 δ * weightedEndNormSq δ R ≤ jetConst 1 δ * M :=
    mul_le_mul_of_nonneg_left hW hjc.le
  nlinarith [hv, hd, sq_nonneg (R 0 - deriv R 0), hstep]

/-- **`b₀` continuity against the intrinsic norm.**  For a separated-harmonic field of finite
intrinsic end norm the `log r` slope functional is bounded by the genuine intrinsic field end norm. -/
theorem intrinsic_extraction_growB0 {δ : ℝ} (hδ2 : δ < -2) {F : ℝ → angularL2}
    (hF : IsSeparatedHarmonic F) (hmem : IsIntrinsicW22Member δ F) :
    growB0 F ^ 2 ≤ (3 * -(2 * δ + 2)) * intrinsicFieldNormSq δ F := by
  have hδw : 2 * δ + 2 < 0 := by linarith
  set R := (fun σ => (fieldRadialProfile F 0 σ).re) with hR
  have hb := (hmem.1 0).1
  have hslope := radial_slope_bound_zero hδw (solves0_reProfile hF)
  have hdom : weightedEndNormSq δ R ≤ 3 * intrinsicRadialNormSq ((0 : ℤ) : ℝ) δ R :=
    weightedEndNormSq_le_intrinsic hδw R hb.1 hb.2.1 hb.2.2
  have hfield : intrinsicRadialNormSq ((0 : ℤ) : ℝ) δ R ≤ intrinsicFieldNormSq δ F :=
    intrinsicRe_le_field hmem 0
  have hWle : weightedEndNormSq δ R ≤ 3 * intrinsicFieldNormSq δ F := by linarith
  have hslopepos : (0 : ℝ) ≤ -(2 * δ + 2) := by linarith
  show (deriv R 0) ^ 2 ≤ (3 * -(2 * δ + 2)) * intrinsicFieldNormSq δ F
  nlinarith [hslope, mul_le_mul_of_nonneg_left hWle hslopepos]

/-- **`a₁` continuity against the intrinsic norm.**  The growing `r cos θ` amplitude functional is
bounded by the genuine intrinsic field end norm. -/
theorem intrinsic_extraction_growA1 {δ : ℝ} (hδ2 : δ < -2) {F : ℝ → angularL2}
    (hF : IsSeparatedHarmonic F) (hmem : IsIntrinsicW22Member δ F) :
    growA1 F ^ 2 ≤ jetConst 1 δ * (3 * intrinsicFieldNormSq δ F) := by
  have hδw : 2 * δ + 2 < 0 := by linarith
  set R := (fun σ => (fieldRadialProfile F 1 σ).re) with hR
  have hb := (hmem.1 1).1
  have hdom : weightedEndNormSq δ R ≤ 3 * intrinsicRadialNormSq ((1 : ℤ) : ℝ) δ R :=
    weightedEndNormSq_le_intrinsic hδw R hb.1 hb.2.1 hb.2.2
  have hfield : intrinsicRadialNormSq ((1 : ℤ) : ℝ) δ R ≤ intrinsicFieldNormSq δ F :=
    intrinsicRe_le_field hmem 1
  have hfnn := intrinsicFieldNormSq_nonneg δ F
  have hWle : weightedEndNormSq δ R ≤ 3 * intrinsicFieldNormSq δ F := by linarith
  have := grow1_bound_of_le hδ2 (solves1_reProfile hF) (by linarith) hWle
  exact this

/-- **`ã₁` continuity against the intrinsic norm.**  The growing `r sin θ` amplitude functional is
bounded by the genuine intrinsic field end norm. -/
theorem intrinsic_extraction_growAt1 {δ : ℝ} (hδ2 : δ < -2) {F : ℝ → angularL2}
    (hF : IsSeparatedHarmonic F) (hmem : IsIntrinsicW22Member δ F) :
    growAt1 F ^ 2 ≤ jetConst 1 δ * (3 * intrinsicFieldNormSq δ F) := by
  have hδw : 2 * δ + 2 < 0 := by linarith
  set R := (fun σ => (fieldRadialProfile F 1 σ).im) with hR
  have hb := (hmem.1 1).2
  have hdom : weightedEndNormSq δ R ≤ 3 * intrinsicRadialNormSq ((1 : ℤ) : ℝ) δ R :=
    weightedEndNormSq_le_intrinsic hδw R hb.1 hb.2.1 hb.2.2
  have hfield : intrinsicRadialNormSq ((1 : ℤ) : ℝ) δ R ≤ intrinsicFieldNormSq δ F :=
    intrinsicIm_le_field hmem 1
  have hfnn := intrinsicFieldNormSq_nonneg δ F
  have hWle : weightedEndNormSq δ R ≤ 3 * intrinsicFieldNormSq δ F := by linarith
  have := grow1_bound_of_le hδ2 (solves1_imProfile hF) (by linarith) hWle
  exact this

/-! ## Radial⊗angular Parseval consistency on a single separated mode -/

theorem intrinsicModeNormSq_separatedModeField_ne {n₀ n : ℤ} (R : ℝ → ℝ) (hne : n ≠ n₀) (δ : ℝ) :
    intrinsicModeNormSq δ (separatedModeField n₀ R) n = 0 := by
  have hprof : ∀ σ, fieldRadialProfile (separatedModeField n₀ R) n σ = 0 := by
    intro σ; rw [fieldRadialProfile_separatedModeField]; simp [hne]
  have hre : (fun σ => (fieldRadialProfile (separatedModeField n₀ R) n σ).re) = fun _ => (0 : ℝ) := by
    funext σ; rw [hprof σ]; simp
  have him : (fun σ => (fieldRadialProfile (separatedModeField n₀ R) n σ).im) = fun _ => (0 : ℝ) := by
    funext σ; rw [hprof σ]; simp
  unfold intrinsicModeNormSq
  rw [hre, him, intrinsicRadialNormSq_zero, add_zero]

theorem intrinsicModeNormSq_separatedModeField_self (n₀ : ℤ) (R : ℝ → ℝ) (δ : ℝ) :
    intrinsicModeNormSq δ (separatedModeField n₀ R) n₀ = intrinsicRadialNormSq (n₀ : ℝ) δ R := by
  have hprof : ∀ σ, fieldRadialProfile (separatedModeField n₀ R) n₀ σ = (R σ : ℂ) := by
    intro σ; rw [fieldRadialProfile_separatedModeField]; simp
  have hre : (fun σ => (fieldRadialProfile (separatedModeField n₀ R) n₀ σ).re) = R := by
    funext σ; rw [hprof σ]; simp
  have him : (fun σ => (fieldRadialProfile (separatedModeField n₀ R) n₀ σ).im) = fun _ => (0 : ℝ) := by
    funext σ; rw [hprof σ]; simp
  unfold intrinsicModeNormSq
  rw [hre, him, intrinsicRadialNormSq_zero, add_zero]

/-- **Radial⊗angular Parseval consistency (non-degenerate witness).**  On a genuine single separated
mode `σ ↦ R(σ)·(angular character n₀)` with real radial profile `R`, the intrinsic field end norm is
exactly the intrinsic radial end norm of `R` at frequency `n₀`.  The intrinsic field norm restricts to
the genuine intrinsic radial norm on honest modes — the synthesis is not a vacuous relabelling. -/
theorem intrinsicFieldNormSq_separatedModeField (n₀ : ℤ) (R : ℝ → ℝ) (δ : ℝ) :
    intrinsicFieldNormSq δ (separatedModeField n₀ R) = intrinsicRadialNormSq (n₀ : ℝ) δ R := by
  unfold intrinsicFieldNormSq
  rw [tsum_eq_single n₀ fun n hne => intrinsicModeNormSq_separatedModeField_ne R hne δ]
  exact intrinsicModeNormSq_separatedModeField_self n₀ R δ

/-! ## Non-vacuous membership witness: a genuine decaying frequency-1 mode -/

theorem continuous_uniWeight (δ : ℝ) : Continuous (fun σ => uniWeight δ σ) := by
  unfold uniWeight rho
  exact Real.continuous_cosh.rpow_const (fun x => Or.inl (Real.cosh_pos x).ne')

theorem continuous_tanh : Continuous Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')

/-- `(e^{-σ})² = e^{-2σ}`. -/
theorem sq_expNeg1 (σ : ℝ) : (Real.exp (-1 * σ)) ^ 2 = Real.exp (-2 * σ) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

/-- **Master integrability.**  `e^{-2σ}(cosh σ)^{2δ+2}` is integrable on `(0,∞)` for `δ < -2`, by
comparison with `e^{2δσ}` through the upper weight bridge. -/
theorem integrableOn_expNeg2_uniWeight {δ : ℝ} (hδ : δ < -2) :
    IntegrableOn (fun σ => Real.exp (-2 * σ) * uniWeight δ σ) (Ioi 0) := by
  have hg : IntegrableOn (fun σ => weightBridgeConst δ * Real.exp ((2 * δ) * σ)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (show (2 * δ : ℝ) < 0 by linarith) 0).const_mul _
  refine Integrable.mono' hg ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_uniWeight δ)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
    have hσ0 : 0 ≤ σ := le_of_lt hσ
    have hu : uniWeight δ σ ≤ weightBridgeConst δ * endWeight δ σ :=
      uniWeight_le_const_mul_endWeight (by linarith) hσ0
    have hexp : (0 : ℝ) < Real.exp (-2 * σ) := Real.exp_pos _
    have hun : (0 : ℝ) ≤ uniWeight δ σ := (uniWeight_pos δ σ).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hexp.le hun)]
    have hstep : Real.exp (-2 * σ) * uniWeight δ σ
        ≤ Real.exp (-2 * σ) * (weightBridgeConst δ * endWeight δ σ) :=
      mul_le_mul_of_nonneg_left hu hexp.le
    have hval : Real.exp (-2 * σ) * endWeight δ σ = Real.exp ((2 * δ) * σ) := by
      rw [endWeight, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-2 * σ) * uniWeight δ σ
        ≤ Real.exp (-2 * σ) * (weightBridgeConst δ * endWeight δ σ) := hstep
      _ = weightBridgeConst δ * (Real.exp (-2 * σ) * endWeight δ σ) := by ring
      _ = weightBridgeConst δ * Real.exp ((2 * δ) * σ) := by rw [hval]

/-- **The intrinsic term integrands of the decaying frequency-1 mode `e^{-σ}` are integrable.** -/
theorem radialIntBridge_expNeg1 {δ : ℝ} (hδ : δ < -2) :
    RadialIntBridge δ (fun σ => Real.exp (-1 * σ)) := by
  set R := (fun σ => Real.exp (-1 * σ)) with hR
  have hd : deriv R = fun t => -1 * Real.exp (-1 * t) := SteklovLean.Indicial.deriv_exp_mul (-1)
  have hdd : deriv (deriv R) = fun t => (-1 : ℝ) ^ 2 * Real.exp (-1 * t) :=
    SteklovLean.Indicial.deriv_deriv_exp_mul (-1)
  have hHeq : intHessσσVal R = fun σ => Real.exp (-1 * σ) + Real.tanh σ * Real.exp (-1 * σ) := by
    funext σ
    simp only [intHessσσVal, hessσσOf]
    rw [show deriv R σ = -1 * Real.exp (-1 * σ) from congrFun hd σ,
      show deriv (deriv R) σ = (-1 : ℝ) ^ 2 * Real.exp (-1 * σ) from congrFun hdd σ]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- order 0
    have e : (fun σ => (R σ) ^ 2 * uniWeight δ σ) = (fun σ => Real.exp (-2 * σ) * uniWeight δ σ) := by
      funext σ; rw [hR, sq_expNeg1]
    rw [e]; exact integrableOn_expNeg2_uniWeight hδ
  · -- gradient
    have e : (fun σ => (deriv R σ) ^ 2 * uniWeight δ σ)
        = (fun σ => Real.exp (-2 * σ) * uniWeight δ σ) := by
      funext σ
      rw [show deriv R σ = -1 * Real.exp (-1 * σ) from congrFun hd σ,
        show (-1 * Real.exp (-1 * σ)) ^ 2 = (Real.exp (-1 * σ)) ^ 2 by ring, sq_expNeg1]
    rw [e]; exact integrableOn_expNeg2_uniWeight hδ
  · -- σσ-Hessian, bounded by 4× master
    refine Integrable.mono' ((integrableOn_expNeg2_uniWeight hδ).const_mul 4) ?_ ?_
    · have hce : Continuous (fun σ : ℝ => Real.exp (-1 * σ)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hfun : (fun σ => (intHessσσVal R σ) ^ 2 * uniWeight δ σ)
          = (fun σ => (Real.exp (-1 * σ) + Real.tanh σ * Real.exp (-1 * σ)) ^ 2 * uniWeight δ σ) := by
        funext σ; rw [congrFun hHeq σ]
      rw [hfun]
      exact (((hce.add (continuous_tanh.mul hce)).pow 2).mul (continuous_uniWeight δ)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
      have hun : (0 : ℝ) ≤ uniWeight δ σ := (uniWeight_pos δ σ).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hun)]
      have hHval : intHessσσVal R σ = (1 + Real.tanh σ) * Real.exp (-1 * σ) := by
        rw [hHeq]; ring
      have hsq : (intHessσσVal R σ) ^ 2 = (1 + Real.tanh σ) ^ 2 * Real.exp (-2 * σ) := by
        rw [hHval, mul_pow, sq_expNeg1]
      have hb : (1 + Real.tanh σ) ^ 2 ≤ 4 := by
        nlinarith [tanh_sq_le_one σ, sq_nonneg (Real.tanh σ - 1), sq_nonneg (Real.tanh σ + 1)]
      rw [hsq]
      calc (1 + Real.tanh σ) ^ 2 * Real.exp (-2 * σ) * uniWeight δ σ
          ≤ 4 * Real.exp (-2 * σ) * uniWeight δ σ := by
            apply mul_le_mul_of_nonneg_right _ hun
            exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = 4 * (Real.exp (-2 * σ) * uniWeight δ σ) := by ring

/-- **`RadialIntBridge` of the zero profile** (all intrinsic term integrands vanish). -/
theorem radialIntBridge_zero (δ : ℝ) : RadialIntBridge δ (fun _ => (0 : ℝ)) := by
  have hderiv : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) := by funext x; simp
  refine ⟨?_, ?_, ?_⟩
  · simpa using (integrable_zero ℝ ℝ (volume.restrict (Ioi (0 : ℝ))))
  · rw [hderiv]; simpa using (integrable_zero ℝ ℝ (volume.restrict (Ioi (0 : ℝ))))
  · have hss : intHessσσVal (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
      funext σ; simp [intHessσσVal, hessσσOf, hderiv]
    rw [hss]; simpa using (integrable_zero ℝ ℝ (volume.restrict (Ioi (0 : ℝ))))

/-- **Non-vacuous membership witness.**  The genuine nonzero decaying frequency-1 separated mode
`σ ↦ e^{-σ}·(angular character 1)` is separated-harmonic and a weak `W^{2,2}_δ(Σ)` member for
`δ < -2`.  So the extraction hypotheses `IsSeparatedHarmonic ∧ IsIntrinsicW22Member` are jointly
satisfiable by a genuine nonzero field (no degenerate/vacuous carrier). -/
theorem isIntrinsicW22Member_decayMode {δ : ℝ} (hδ : δ < -2) :
    IsSeparatedHarmonic (separatedModeField 1 (fun σ => Real.exp (-1 * σ))) ∧
      IsIntrinsicW22Member δ (separatedModeField 1 (fun σ => Real.exp (-1 * σ))) := by
  set R := (fun σ => Real.exp (-1 * σ)) with hR
  have hRmem : R ∈ catRadialSolutions ((1 : ℤ) : ℝ) := by
    rw [Int.cast_one]; exact expNeg_mem_catRadialSolutions 1
  refine ⟨isSeparatedHarmonic_separatedModeField hRmem, ?_, ?_⟩
  · intro n
    rcases eq_or_ne n 1 with hn | hn
    · subst hn
      have hre : (fun σ => (fieldRadialProfile (separatedModeField 1 R) 1 σ).re) = R := by
        funext σ; rw [fieldRadialProfile_separatedModeField]; simp
      have him : (fun σ => (fieldRadialProfile (separatedModeField 1 R) 1 σ).im)
          = fun _ => (0 : ℝ) := by
        funext σ; rw [fieldRadialProfile_separatedModeField]; simp
      exact ⟨by rw [hre]; exact radialIntBridge_expNeg1 hδ, by rw [him]; exact radialIntBridge_zero δ⟩
    · have hz : ∀ σ, fieldRadialProfile (separatedModeField 1 R) n σ = 0 := by
        intro σ; rw [fieldRadialProfile_separatedModeField]; simp [hn]
      have hre : (fun σ => (fieldRadialProfile (separatedModeField 1 R) n σ).re)
          = fun _ => (0 : ℝ) := by funext σ; rw [hz σ]; simp
      have him : (fun σ => (fieldRadialProfile (separatedModeField 1 R) n σ).im)
          = fun _ => (0 : ℝ) := by funext σ; rw [hz σ]; simp
      exact ⟨by rw [hre]; exact radialIntBridge_zero δ, by rw [him]; exact radialIntBridge_zero δ⟩
  · refine summable_of_ne_finset_zero (s := {1}) ?_
    intro b hb
    exact intrinsicModeNormSq_separatedModeField_ne R (by simpa using hb) δ

/-! ## Packaged headline -/

/-- **`paper1_growing_extraction_continuous_against_intrinsic_W22` (field 5, `q`).**  The four parts:

1. **Weight bridge (no `arccosh`).**  For `σ ≥ 0` the cylindrical weight `e^{(2δ+2)σ}` and the genuine
   intrinsic weight `(cosh σ)^{2δ+2}` are two-sidedly comparable (`endWeight ≤ uniWeight ≤ C · endWeight`),
   bridging the `arccosh` coordinate gap by the elementary `e^{σ}/2 ≤ cosh σ ≤ e^{σ}`.
2. **Radial⊗angular Parseval consistency.**  On a single genuine separated mode the intrinsic field
   end norm collapses to the intrinsic radial end norm of its profile (non-degenerate).
3. **Full-space extraction continuity against the genuine intrinsic norm.**  There is a
   coefficient-independent `K > 0` such that for *every* separated-harmonic field of finite intrinsic
   `W^{2,2}_δ(Σ)` end norm, all three growing-coefficient functionals `growB0, growA1, growAt1` are
   dominated by `K · intrinsicFieldNormSq δ F` — continuity against the genuine `(cosh σ)^{2δ+2}`
   intrinsic norm, obtained by composing the landed cylindrical Gram jet bounds with the weight
   domination `weightedEndNormSq ≤ 3 · intrinsicRadialNormSq`.
4. **Non-vacuous.**  A genuine nonzero decaying frequency-1 separated mode satisfies both extraction
   hypotheses, so the theorem is not vacuous and the carrier is not degenerate.

LIMITATION: `intrinsicFieldNormSq` is the radial⊗angular mode sum of the genuine intrinsic radial
densities of `CatenoidIntrinsicGradHess`; the explicit `AddCircle` θ-integration of the order-1/2
densities into the literal 2-D `∫_Σ |∇^j F|²`, and the completeness identifying every geometric
harmonic field with a separated-mode field, remain the shared rows 5–8 residual.  So row 5 stays
`reduction`.  Only `δ < -2` of the window `δ ∈ (-3,-2)` is load-bearing; `-3 < δ` excludes `n = 2`. -/
theorem paper1_growing_extraction_continuous_against_intrinsic_W22 {δ : ℝ}
    (_hδ1 : -3 < δ) (hδ2 : δ < -2) :
    (∀ σ : ℝ, 0 ≤ σ →
        endWeight δ σ ≤ uniWeight δ σ ∧ uniWeight δ σ ≤ weightBridgeConst δ * endWeight δ σ) ∧
      (∀ (n₀ : ℤ) (R : ℝ → ℝ),
        intrinsicFieldNormSq δ (separatedModeField n₀ R) = intrinsicRadialNormSq (n₀ : ℝ) δ R) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ F : ℝ → angularL2, IsSeparatedHarmonic F → IsIntrinsicW22Member δ F →
          growB0 F ^ 2 ≤ K * intrinsicFieldNormSq δ F ∧
            growA1 F ^ 2 ≤ K * intrinsicFieldNormSq δ F ∧
            growAt1 F ^ 2 ≤ K * intrinsicFieldNormSq δ F) ∧
      (IsSeparatedHarmonic (separatedModeField 1 (fun σ => Real.exp (-1 * σ))) ∧
        IsIntrinsicW22Member δ (separatedModeField 1 (fun σ => Real.exp (-1 * σ)))) := by
  have hδw : 2 * δ + 2 < 0 := by linarith
  refine ⟨fun σ hσ => ⟨endWeight_le_uniWeight hδw hσ, uniWeight_le_const_mul_endWeight hδw.le hσ⟩,
    fun n₀ R => intrinsicFieldNormSq_separatedModeField n₀ R δ, ?_, isIntrinsicW22Member_decayMode hδ2⟩
  have hjc : 0 < jetConst 1 δ := jetConst_pos (by norm_num) (by linarith)
  have hsl : (0 : ℝ) < 3 * -(2 * δ + 2) := by linarith
  refine ⟨max (3 * -(2 * δ + 2)) (jetConst 1 δ * 3), lt_max_of_lt_left hsl, ?_⟩
  intro F hF hmem
  have hfnn : 0 ≤ intrinsicFieldNormSq δ F := intrinsicFieldNormSq_nonneg δ F
  have hK1 : 3 * -(2 * δ + 2) ≤ max (3 * -(2 * δ + 2)) (jetConst 1 δ * 3) := le_max_left _ _
  have hK2 : jetConst 1 δ * 3 ≤ max (3 * -(2 * δ + 2)) (jetConst 1 δ * 3) := le_max_right _ _
  refine ⟨?_, ?_, ?_⟩
  · have hb := intrinsic_extraction_growB0 hδ2 hF hmem
    nlinarith [hb, mul_le_mul_of_nonneg_right hK1 hfnn]
  · have ha := intrinsic_extraction_growA1 hδ2 hF hmem
    nlinarith [ha, mul_le_mul_of_nonneg_right hK2 hfnn]
  · have ha := intrinsic_extraction_growAt1 hδ2 hF hmem
    nlinarith [ha, mul_le_mul_of_nonneg_right hK2 hfnn]

end SteklovLean.CatenoidW22ParsevalIdentity

end

section AxiomCheck

open SteklovLean.CatenoidW22ParsevalIdentity

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.cosh_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.cosh_le_exp

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.exp_div_two_le_cosh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.exp_div_two_le_cosh

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.exp_rpow_eq_endWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.exp_rpow_eq_endWeight

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.endWeight_le_uniWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.endWeight_le_uniWeight

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.weightBridgeConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.weightBridgeConst

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.weightBridgeConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.weightBridgeConst_pos

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.uniWeight_le_const_mul_endWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.uniWeight_le_const_mul_endWeight

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.tanh_sq_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.tanh_sq_le_one

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intTermSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intTermSq

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intTermSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intTermSq_nonneg

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intTermSq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intTermSq_zero

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.radialTermSq_le_intTermSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.radialTermSq_le_intTermSq

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intHessσσVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intHessσσVal

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intHessσθVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intHessσθVal

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intHessθθVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intHessθθVal

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsicRadialNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsicRadialNormSq

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsicRadialNormSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsicRadialNormSq_nonneg

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsicRadialNormSq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsicRadialNormSq_zero

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.radialTermSq_dd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.radialTermSq_dd_le

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.weightedEndNormSq_le_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.weightedEndNormSq_le_intrinsic

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsicModeNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsicModeNormSq

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsicModeNormSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsicModeNormSq_nonneg

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsicFieldNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsicFieldNormSq

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsicFieldNormSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsicFieldNormSq_nonneg

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.RadialIntBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.RadialIntBridge

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.IsIntrinsicW22Member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.IsIntrinsicW22Member

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsicRe_le_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsicRe_le_field

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsicIm_le_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsicIm_le_field

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.grow1_bound_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.grow1_bound_of_le

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsic_extraction_growB0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsic_extraction_growB0

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsic_extraction_growA1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsic_extraction_growA1

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsic_extraction_growAt1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsic_extraction_growAt1

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsicModeNormSq_separatedModeField_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsicModeNormSq_separatedModeField_ne

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsicModeNormSq_separatedModeField_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsicModeNormSq_separatedModeField_self

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.intrinsicFieldNormSq_separatedModeField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.intrinsicFieldNormSq_separatedModeField

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.continuous_uniWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.continuous_uniWeight

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.continuous_tanh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.continuous_tanh

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.sq_expNeg1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.sq_expNeg1

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.integrableOn_expNeg2_uniWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.integrableOn_expNeg2_uniWeight

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.radialIntBridge_expNeg1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.radialIntBridge_expNeg1

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.radialIntBridge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.radialIntBridge_zero

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.isIntrinsicW22Member_decayMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.isIntrinsicW22Member_decayMode

/-- info: 'SteklovLean.CatenoidW22ParsevalIdentity.paper1_growing_extraction_continuous_against_intrinsic_W22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22ParsevalIdentity.paper1_growing_extraction_continuous_against_intrinsic_W22

end AxiomCheck
