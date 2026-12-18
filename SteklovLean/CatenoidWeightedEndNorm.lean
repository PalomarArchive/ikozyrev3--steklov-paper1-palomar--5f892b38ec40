module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidExtractionTopology
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# Continuity of the growing-coefficient extraction against the weighted `W^{2,2}_δ(Σ)` end norm

**Scope, stated before any declaration.**  `SteklovLean.CatenoidExtractionTopology` proved that the
three growing-coefficient extraction functionals `b₀, a₁, ã₁` are continuous against the *boundary
Cauchy-data mode-energy* (`ℓ²`) norm at the base circle `σ = 0`, and flagged the exact remaining
blocker (`CatenoidExtractionTopology.lean:49-58`): that boundary norm is **not** proved equal to the
paper's genuine weighted `W^{2,2}_δ(Σ)` end norm with `δ ∈ (-3,-2)`; the identification needs the
*weighted radial `L²` growth bound* of the paper's appendix, tying the boundary jet `(u(0), u'(0))`
of a frequency-`n` radial solution to the `σ`-weighted end norm.  This file lands exactly that bound
and composes it, closing the named field-5 residual against the true end norm.

**The weighted end norm.**  Following the paper (eq. `W_delta_def`, §weighted_sobolev), the norm is
`‖f‖²_{W^{2,2}_δ} = Σ_{j≤2} ∫_Σ |∇^j f|² ρ^{2δ+2j} dV_g` with `ρ = r` on the end.  For a separated
radial mode `R(σ)` (angular frequency fixed) in the conformal cylindrical coordinate `σ = log r`,
using `ρ = e^{σ}` and `dV_g = e^{2σ} dσ dθ` (the derived conformal factor; area form `≈ r dr dθ`),
each order-`j` term reduces to the **same** uniform weight `e^{(2δ+2)σ}` — the paper's
uniform-threshold design ("every term imposes the same admissibility threshold on a mode `r^α`").
So the Lockhart–McOwen cylindrical form of the `W^{2,2}_δ(Σ)` end norm of a radial mode is
`weightedEndNormSq δ R = ∫₀^∞ (R² + R'² + R''²) e^{(2δ+2)σ} dσ`.  It is defined as a *sum of three
nonnegative integrals*, so it dominates each derivative-order term unconditionally (no integrability
bookkeeping, and — the integrand being nonnegative — no `∫`-of-nonintegrable degeneracy can turn the
bound vacuous).  With `δ ∈ (-3,-2)` the weight `e^{(2δ+2)σ}` (exponent `2δ+2 ∈ (-4,-2) < 0`) admits
the growing head modes `log r` (`n = 0`) and `r{cos,sin}θ` (`n = 1`) — exactly the modes whose
coefficients are extracted — while excluding `r²` (`n = 2`); this is why the window is `(-3,-2)`.

**The radial jet bound (the named missing lemma).**
* `radial_jet_bound_pos`: for `n > 0` and the admissibility `2n + 2δ + 2 < 0` (i.e. `δ + 1 < -n`,
  the growing mode `e^{nσ}` is weighted-`L²`), a genuine frequency-`n` radial solution `R` has both
  jet components dominated by the weighted end norm with the *coefficient-independent* constant
  `jetConst n δ`: `(R 0)² ≤ jetConst n δ · ‖R‖²` and `(deriv R 0)² ≤ jetConst n δ · ‖R‖²`.  Proved by
  the exact Gram computation: `R = α e^{nσ} + β e^{-nσ}`, the weighted-`L²` integral of `R²` is the
  explicit positive-definite quadratic form in `(α,β)` (three `∫₀^∞ e^{aσ}`, `a < 0`), whose Gram
  determinant is positive, so point evaluation of the jet is bounded.
* `radial_slope_bound_zero`: for `n = 0` (the affine `log r` mode) the slope `deriv R 0` is bounded
  using only the `R'²` term of the norm (`R'` is constant, so `∫ R'² e^{(2δ+2)σ}` is its square times
  a positive constant).

**Continuity against the end norm.**  `paper1_extraction_continuous_against_weighted_W22_end_norm`
composes the two bounds over the head mode's three constituent radial modes (`n = 0` for `b₀`,
`n = 1` for `a₁, ã₁`): there is `K > 0` with `b₀², a₁², ã₁² ≤ K · S`, where `S` is the weighted
`W^{2,2}_δ` end norm of the head field (sum of its radial-mode end norms) — genuine boundedness of the
extraction against the *full weighted end norm*, not the boundary mode-energy norm.  The tie to the
geometry is kept: the extracted triple `(b₀, a₁, ã₁)` is exactly the growing part of the geometric
`catenoidDataMap` on the honest catenoid head-mode (via `catenoidDataMap_realizes`).

**LIMITATION (before the results).**  The end norm here is the Lockhart–McOwen cylindrical reduction
of the paper's `W^{2,2}_δ(Σ)` norm restricted to a separated radial mode (the honest transcription for
the separated modes carrying the extracted coefficients); the full 2-D synthesis identifying the
geometric harmonic space with the `L²`-span of the separated modes is the standing rows-5–8 residual
(`CatenoidRadialHarmonic`), untouched here.  The extraction bound is against the genuine weighted end
norm, which is what field 5 required.
-/

open MeasureTheory Set

noncomputable section

namespace SteklovLean.CatenoidWeightedEndNorm

open SteklovLean.CylindricalEnd.CrossSection (Solves two_mul_eq_comb)

/-! ## The weighted `W^{2,2}_δ` end norm of a radial mode -/

/-- The uniform cylindrical weight `e^{(2δ+2)σ}` of the `W^{2,2}_δ(Σ)` end norm reduced to a radial
mode (`ρ = e^{σ}`, `dV_g = e^{2σ}dσdθ`; every derivative order shares this weight by the paper's
uniform-threshold design). -/
def endWeight (δ σ : ℝ) : ℝ := Real.exp ((2 * δ + 2) * σ)

theorem endWeight_pos (δ σ : ℝ) : 0 < endWeight δ σ := Real.exp_pos _

/-- The order-`j` term of the weighted end norm: `∫₀^∞ (f σ)² e^{(2δ+2)σ} dσ`. -/
def radialTermSq (δ : ℝ) (f : ℝ → ℝ) : ℝ := ∫ σ in Ioi (0 : ℝ), (f σ) ^ 2 * endWeight δ σ

/-- **The weighted `W^{2,2}_δ(Σ)` end norm² of a radial mode**, Lockhart–McOwen cylindrical form:
the sum of the order-0, order-1 and order-2 terms, each with the uniform weight `e^{(2δ+2)σ}`.
Defined as a sum of three nonnegative integrals, so it dominates each term unconditionally. -/
def weightedEndNormSq (δ : ℝ) (R : ℝ → ℝ) : ℝ :=
  radialTermSq δ R + radialTermSq δ (deriv R) + radialTermSq δ (deriv (deriv R))

theorem radialTermSq_nonneg (δ : ℝ) (f : ℝ → ℝ) : 0 ≤ radialTermSq δ f :=
  setIntegral_nonneg measurableSet_Ioi fun σ _ =>
    mul_nonneg (sq_nonneg _) (endWeight_pos δ σ).le

theorem weightedEndNormSq_nonneg (δ : ℝ) (R : ℝ → ℝ) : 0 ≤ weightedEndNormSq δ R := by
  unfold weightedEndNormSq
  have h1 := radialTermSq_nonneg δ R
  have h2 := radialTermSq_nonneg δ (deriv R)
  have h3 := radialTermSq_nonneg δ (deriv (deriv R))
  linarith

theorem radialTermSq_le_weightedEndNormSq (δ : ℝ) (R : ℝ → ℝ) :
    radialTermSq δ R ≤ weightedEndNormSq δ R := by
  unfold weightedEndNormSq
  have h2 := radialTermSq_nonneg δ (deriv R)
  have h3 := radialTermSq_nonneg δ (deriv (deriv R))
  linarith

theorem radialTermSq_deriv_le_weightedEndNormSq (δ : ℝ) (R : ℝ → ℝ) :
    radialTermSq δ (deriv R) ≤ weightedEndNormSq δ R := by
  unfold weightedEndNormSq
  have h1 := radialTermSq_nonneg δ R
  have h3 := radialTermSq_nonneg δ (deriv (deriv R))
  linarith

/-! ## The Gram entries and the positive Gram determinant -/

/-- The order-0 weighted-`L²` integral of the growing mode `e^{nσ}`: `∫₀^∞ e^{(2n+2δ+2)σ} = -1/(2n+2δ+2)`. -/
def gJp (n δ : ℝ) : ℝ := (-1) / (2 * n + 2 * δ + 2)
/-- The cross weighted-`L²` integral: `∫₀^∞ e^{(2δ+2)σ} = -1/(2δ+2)`. -/
def gJ0 (δ : ℝ) : ℝ := (-1) / (2 * δ + 2)
/-- The order-0 weighted-`L²` integral of the decaying mode `e^{-nσ}`: `∫₀^∞ e^{(-2n+2δ+2)σ}`. -/
def gJm (n δ : ℝ) : ℝ := (-1) / (-(2 * n) + 2 * δ + 2)

theorem gJp_pos {n δ : ℝ} (h : 2 * n + 2 * δ + 2 < 0) : 0 < gJp n δ := by
  unfold gJp; rw [div_pos_iff]; right; exact ⟨by norm_num, h⟩

theorem gJ0_pos {δ : ℝ} (h : 2 * δ + 2 < 0) : 0 < gJ0 δ := by
  unfold gJ0; rw [div_pos_iff]; right; exact ⟨by norm_num, h⟩

theorem gJm_pos {n δ : ℝ} (h : -(2 * n) + 2 * δ + 2 < 0) : 0 < gJm n δ := by
  unfold gJm; rw [div_pos_iff]; right; exact ⟨by norm_num, h⟩

theorem gdet_pos {n δ : ℝ} (hn : 0 < n) (hadm : 2 * n + 2 * δ + 2 < 0) :
    0 < gJp n δ * gJm n δ - gJ0 δ ^ 2 := by
  have he0 : (2 * δ + 2) < 0 := by linarith
  have heM : (-(2 * n) + 2 * δ + 2) < 0 := by linarith
  have heP : (2 * n + 2 * δ + 2) < 0 := hadm
  have hePne : (2 * n + 2 * δ + 2) ≠ 0 := ne_of_lt heP
  have heMne : (-(2 * n) + 2 * δ + 2) ≠ 0 := ne_of_lt heM
  have he0ne : (2 * δ + 2) ≠ 0 := ne_of_lt he0
  have hprod : (2 * n + 2 * δ + 2) * (-(2 * n) + 2 * δ + 2) < (2 * δ + 2) ^ 2 := by
    nlinarith [pow_pos hn 2]
  have hpP : 0 < (2 * n + 2 * δ + 2) * (-(2 * n) + 2 * δ + 2) := mul_pos_of_neg_of_neg heP heM
  have e1 : gJp n δ * gJm n δ = 1 / ((2 * n + 2 * δ + 2) * (-(2 * n) + 2 * δ + 2)) := by
    unfold gJp gJm; rw [div_mul_div_comm]; norm_num
  have e2 : gJ0 δ ^ 2 = 1 / (2 * δ + 2) ^ 2 := by
    unfold gJ0; rw [div_pow]; norm_num
  rw [e1, e2, sub_pos]
  exact one_div_lt_one_div_of_lt hpP hprod

/-! ## The Gram core: a positive-definite `2×2` quadratic form dominates the jet -/

/-- **Gram core.**  For a positive-definite `2×2` form with entries `Jp, J0, Jm` (`Jp, Jm > 0` and
positive Gram determinant `Jp·Jm - J0² > 0`), the two linear jet combinations `P ± Q` are dominated
by the form.  Pure algebra: `Jp·(form) - det·Q² = (Jp·P - J0·Q)²` and symmetrically, then
`(P±Q)² ≤ 2P² + 2Q²`. -/
theorem gram_core {P Q Jp J0 Jm : ℝ} (_hJp : 0 < Jp) (_hJm : 0 < Jm)
    (hdet : 0 < Jp * Jm - J0 ^ 2) :
    (Jp * Jm - J0 ^ 2) * (P - Q) ^ 2 ≤ 2 * (Jp + Jm) * (P ^ 2 * Jp - 2 * P * Q * J0 + Q ^ 2 * Jm) ∧
    (Jp * Jm - J0 ^ 2) * (P + Q) ^ 2 ≤
      2 * (Jp + Jm) * (P ^ 2 * Jp - 2 * P * Q * J0 + Q ^ 2 * Jm) := by
  have hA : (Jp * Jm - J0 ^ 2) * Q ^ 2 ≤ Jp * (P ^ 2 * Jp - 2 * P * Q * J0 + Q ^ 2 * Jm) := by
    nlinarith [sq_nonneg (Jp * P - J0 * Q)]
  have hB : (Jp * Jm - J0 ^ 2) * P ^ 2 ≤ Jm * (P ^ 2 * Jp - 2 * P * Q * J0 + Q ^ 2 * Jm) := by
    nlinarith [sq_nonneg (Jm * Q - J0 * P)]
  refine ⟨?_, ?_⟩
  · nlinarith [hA, hB, mul_nonneg hdet.le (sq_nonneg (P + Q))]
  · nlinarith [hA, hB, mul_nonneg hdet.le (sq_nonneg (P - Q))]

/-! ## The per-frequency radial jet bound -/

/-- The coefficient-independent constant of the frequency-`n` radial jet bound. -/
def jetConst (n δ : ℝ) : ℝ :=
  2 * (gJp n δ + gJm n δ) * (1 + n ^ 2) / (gJp n δ * gJm n δ - gJ0 δ ^ 2)

theorem jetConst_pos {n δ : ℝ} (hn : 0 < n) (hadm : 2 * n + 2 * δ + 2 < 0) : 0 < jetConst n δ := by
  unfold jetConst
  apply div_pos _ (gdet_pos hn hadm)
  have h1 := gJp_pos hadm
  have h2 := gJm_pos (by linarith : -(2 * n) + 2 * δ + 2 < 0)
  have h3 : (0 : ℝ) < 1 + n ^ 2 := by positivity
  have : 0 < gJp n δ + gJm n δ := by linarith
  positivity

/-- **Radial jet bound, `n > 0`.**  For a genuine frequency-`n` radial solution `R` (`R'' = n²R`)
with the growing-mode admissibility `2n + 2δ + 2 < 0` (i.e. `δ + 1 < -n`), both components of the
boundary jet `(R 0, deriv R 0)` are dominated by the weighted `W^{2,2}_δ` end norm with the
coefficient-independent constant `jetConst n δ`.  This is the weighted radial `L²` growth bound the
field-5 residual named. -/
theorem radial_jet_bound_pos {n δ : ℝ} (hn : 0 < n) (hadm : 2 * n + 2 * δ + 2 < 0)
    {R : ℝ → ℝ} (hR : Solves n R) :
    (R 0) ^ 2 ≤ jetConst n δ * weightedEndNormSq δ R ∧
      (deriv R 0) ^ 2 ≤ jetConst n δ * weightedEndNormSq δ R := by
  have heP_neg : (2 * n + 2 * δ + 2) < 0 := hadm
  have he0_neg : (2 * δ + 2) < 0 := by linarith
  have heM_neg : (-(2 * n) + 2 * δ + 2) < 0 := by linarith
  set P := deriv R 0 + n * R 0 with hP
  set Q := deriv R 0 - n * R 0 with hQ
  have hn0 : n ≠ 0 := hn.ne'
  have h2n : (2 * n) ≠ 0 := by positivity
  -- explicit solution form
  have hRσ : ∀ t, R t = (P * Real.exp (n * t) - Q * Real.exp (-n * t)) / (2 * n) := by
    intro t
    rw [eq_div_iff h2n]
    have h := two_mul_eq_comb hR t
    rw [← hP, ← hQ] at h
    linear_combination h
  -- pointwise expansion of the weighted integrand
  have hpt : ∀ σ, (R σ) ^ 2 * endWeight δ σ =
      (P ^ 2 / (4 * n ^ 2)) * Real.exp ((2 * n + 2 * δ + 2) * σ)
      + (-(2 * P * Q) / (4 * n ^ 2)) * Real.exp ((2 * δ + 2) * σ)
      + (Q ^ 2 / (4 * n ^ 2)) * Real.exp ((-(2 * n) + 2 * δ + 2) * σ) := by
    intro σ
    have hx : Real.exp (n * σ) ≠ 0 := Real.exp_ne_zero _
    have hxn : Real.exp (-n * σ) = (Real.exp (n * σ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have e1 : Real.exp ((2 * n + 2 * δ + 2) * σ)
        = Real.exp (n * σ) ^ 2 * Real.exp ((2 * δ + 2) * σ) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp ((-(2 * n) + 2 * δ + 2) * σ)
        = (Real.exp (n * σ))⁻¹ ^ 2 * Real.exp ((2 * δ + 2) * σ) := by
      rw [← hxn, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [endWeight, hRσ σ, hxn, e1, e2]
    field_simp
    ring
  -- integrability of each exponential piece
  have intP : Integrable
      (fun σ => (P ^ 2 / (4 * n ^ 2)) * Real.exp ((2 * n + 2 * δ + 2) * σ))
      (volume.restrict (Ioi 0)) := (integrableOn_exp_mul_Ioi heP_neg 0).const_mul _
  have intZ : Integrable
      (fun σ => (-(2 * P * Q) / (4 * n ^ 2)) * Real.exp ((2 * δ + 2) * σ))
      (volume.restrict (Ioi 0)) := (integrableOn_exp_mul_Ioi he0_neg 0).const_mul _
  have intM : Integrable
      (fun σ => (Q ^ 2 / (4 * n ^ 2)) * Real.exp ((-(2 * n) + 2 * δ + 2) * σ))
      (volume.restrict (Ioi 0)) := (integrableOn_exp_mul_Ioi heM_neg 0).const_mul _
  -- the closed-form weighted-L² integral
  have hInt : radialTermSq δ R =
      (P ^ 2 / (4 * n ^ 2)) * gJp n δ
      + (-(2 * P * Q) / (4 * n ^ 2)) * gJ0 δ
      + (Q ^ 2 / (4 * n ^ 2)) * gJm n δ := by
    unfold radialTermSq
    have hfg : Integrable
        (fun σ => (P ^ 2 / (4 * n ^ 2)) * Real.exp ((2 * n + 2 * δ + 2) * σ)
          + (-(2 * P * Q) / (4 * n ^ 2)) * Real.exp ((2 * δ + 2) * σ))
        (volume.restrict (Ioi 0)) := intP.add intZ
    rw [setIntegral_congr_fun measurableSet_Ioi (fun σ _ => hpt σ),
      integral_add hfg intM, integral_add intP intZ,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_exp_mul_Ioi heP_neg, integral_exp_mul_Ioi he0_neg, integral_exp_mul_Ioi heM_neg]
    simp only [mul_zero, Real.exp_zero]
    unfold gJp gJ0 gJm
    ring
  -- the L² integral is the Gram form / (4n²)
  have hQform : 4 * n ^ 2 * radialTermSq δ R
      = P ^ 2 * gJp n δ - 2 * P * Q * gJ0 δ + Q ^ 2 * gJm n δ := by
    rw [hInt]; field_simp; ring
  -- jet identities
  have hR0 : 4 * n ^ 2 * (R 0) ^ 2 = (P - Q) ^ 2 := by
    have h0 := hRσ 0
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    rw [h0]; field_simp; ring
  have hD0 : 4 * (deriv R 0) ^ 2 = (P + Q) ^ 2 := by
    rw [hP, hQ]; ring
  -- positivity facts
  have hgJp := gJp_pos hadm
  have hgJm := gJm_pos heM_neg
  have hdet := gdet_pos hn hadm
  obtain ⟨g1, g2⟩ := gram_core (P := P) (Q := Q) hgJp hgJm hdet
  have hW := radialTermSq_le_weightedEndNormSq δ R
  have hWnn := weightedEndNormSq_nonneg δ R
  have hJpm : 0 < gJp n δ + gJm n δ := by linarith
  have hn4 : (0 : ℝ) < 4 * n ^ 2 := by nlinarith [pow_pos hn 2]
  refine ⟨?_, ?_⟩
  · -- (R 0)^2 bound
    have step1 : (gJp n δ * gJm n δ - gJ0 δ ^ 2) * (4 * n ^ 2 * (R 0) ^ 2)
        ≤ 2 * (gJp n δ + gJm n δ) * (4 * n ^ 2 * radialTermSq δ R) := by
      rw [hR0, hQform]; exact g1
    have step2 : (gJp n δ * gJm n δ - gJ0 δ ^ 2) * (R 0) ^ 2
        ≤ 2 * (gJp n δ + gJm n δ) * radialTermSq δ R := by
      rw [show (gJp n δ * gJm n δ - gJ0 δ ^ 2) * (4 * n ^ 2 * (R 0) ^ 2)
            = 4 * n ^ 2 * ((gJp n δ * gJm n δ - gJ0 δ ^ 2) * (R 0) ^ 2) by ring,
          show 2 * (gJp n δ + gJm n δ) * (4 * n ^ 2 * radialTermSq δ R)
            = 4 * n ^ 2 * (2 * (gJp n δ + gJm n δ) * radialTermSq δ R) by ring] at step1
      exact le_of_mul_le_mul_left step1 hn4
    unfold jetConst
    rw [div_mul_eq_mul_div, le_div_iff₀ hdet]
    nlinarith [step2, mul_nonneg hJpm.le (sub_nonneg.mpr hW),
      mul_nonneg (mul_nonneg hJpm.le (pow_pos hn 2).le) hWnn]
  · -- (deriv R 0)^2 bound
    have step1 : (gJp n δ * gJm n δ - gJ0 δ ^ 2) * (4 * (deriv R 0) ^ 2)
        ≤ 2 * (gJp n δ + gJm n δ) * (4 * n ^ 2 * radialTermSq δ R) := by
      rw [hD0, hQform]; exact g2
    have step2 : (gJp n δ * gJm n δ - gJ0 δ ^ 2) * (deriv R 0) ^ 2
        ≤ 2 * (gJp n δ + gJm n δ) * (n ^ 2 * radialTermSq δ R) := by
      rw [show (gJp n δ * gJm n δ - gJ0 δ ^ 2) * (4 * (deriv R 0) ^ 2)
            = 4 * ((gJp n δ * gJm n δ - gJ0 δ ^ 2) * (deriv R 0) ^ 2) by ring,
          show 2 * (gJp n δ + gJm n δ) * (4 * n ^ 2 * radialTermSq δ R)
            = 4 * (2 * (gJp n δ + gJm n δ) * (n ^ 2 * radialTermSq δ R)) by ring] at step1
      exact le_of_mul_le_mul_left step1 (by norm_num)
    unfold jetConst
    rw [div_mul_eq_mul_div, le_div_iff₀ hdet]
    nlinarith [step2, mul_nonneg (mul_nonneg hJpm.le (pow_pos hn 2).le) (sub_nonneg.mpr hW),
      mul_nonneg hJpm.le hWnn]

/-- **Radial slope bound, `n = 0`.**  For the affine `log r` mode (`R'' = 0`, so `R'` is constant)
the slope `deriv R 0` — the extracted `b₀` coefficient — is dominated by the weighted end norm,
using only its order-1 term: `∫ (deriv R)² e^{(2δ+2)σ} = (deriv R 0)² · (-1/(2δ+2))`. -/
theorem radial_slope_bound_zero {δ : ℝ} (hδ : 2 * δ + 2 < 0)
    {R : ℝ → ℝ} (hR : Solves 0 R) :
    (deriv R 0) ^ 2 ≤ (-(2 * δ + 2)) * weightedEndNormSq δ R := by
  have hconst : ∀ σ, deriv R σ = deriv R 0 := by
    intro σ
    exact is_const_of_deriv_eq_zero (fun x => hR.2.1 x) (fun x => by rw [hR.2.2 x]; ring) σ 0
  have hTerm : radialTermSq δ (deriv R) = (deriv R 0) ^ 2 * gJ0 δ := by
    unfold radialTermSq
    have hEq : ∀ σ, (deriv R σ) ^ 2 * endWeight δ σ
        = (deriv R 0) ^ 2 * Real.exp ((2 * δ + 2) * σ) := by
      intro σ; rw [hconst σ, endWeight]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun σ _ => hEq σ),
      integral_const_mul, integral_exp_mul_Ioi hδ]
    simp only [mul_zero, Real.exp_zero]
    unfold gJ0; ring
  have hpos : 0 < gJ0 δ := gJ0_pos hδ
  have hle : radialTermSq δ (deriv R) ≤ weightedEndNormSq δ R :=
    radialTermSq_deriv_le_weightedEndNormSq δ R
  rw [hTerm] at hle
  have hc : gJ0 δ * (-(2 * δ + 2)) = 1 := by
    unfold gJ0
    rw [div_mul_eq_mul_div, show (-1 : ℝ) * (-(2 * δ + 2)) = 2 * δ + 2 from by ring,
      div_self (ne_of_lt hδ)]
  have hs : (0 : ℝ) < -(2 * δ + 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hle hs.le
  rw [mul_assoc, hc, mul_one] at hmul
  nlinarith [hmul]

/-! ## Continuity of the growing-coefficient extraction against the weighted end norm -/

open SteklovLean.CatenoidHarmonicEndData (catenoidDataMap catenoidToFullCircle
  catenoidDataMap_realizes)
open SteklovLean.EndAsymptoticData (ofPaperCoeffs)
open SteklovLean.FlatEndDataMap (solves_affine solves_comb_one deriv_affine headCoeffs)
open SteklovLean.EndDecay (hasDerivAt_comb)

/-- The `n = 0` head radial profile `σ ↦ a₀ + b₀σ` (`log r` mode). -/
def headMode0 (a0 b0 : ℝ) : ℝ → ℝ := fun σ => a0 + b0 * σ
/-- The `n = 1` head radial profile `σ ↦ a₁e^{σ} + c₁e^{-σ}` (`r cos/sin θ` mode). -/
def headMode1 (a1 c1 : ℝ) : ℝ → ℝ := fun σ => a1 * Real.exp σ + c1 * Real.exp (-σ)

/-- The weighted `W^{2,2}_δ(Σ)` end norm² of the catenoid head mode `headCoeffs a0 b0 a1 c1 at1 ct1`:
the sum of the weighted end norms of its three separated radial modes (`n = 0` carrying `b₀`, the two
`n = 1` modes carrying `a₁, ã₁`). -/
def headEndNormSq (δ a0 b0 a1 c1 at1 ct1 : ℝ) : ℝ :=
  weightedEndNormSq δ (headMode0 a0 b0)
    + weightedEndNormSq δ (headMode1 a1 c1)
    + weightedEndNormSq δ (headMode1 at1 ct1)

theorem headEndNormSq_nonneg (δ a0 b0 a1 c1 at1 ct1 : ℝ) :
    0 ≤ headEndNormSq δ a0 b0 a1 c1 at1 ct1 := by
  unfold headEndNormSq
  have h1 := weightedEndNormSq_nonneg δ (headMode0 a0 b0)
  have h2 := weightedEndNormSq_nonneg δ (headMode1 a1 c1)
  have h3 := weightedEndNormSq_nonneg δ (headMode1 at1 ct1)
  linarith

theorem headMode0_solves (a0 b0 : ℝ) : Solves 0 (headMode0 a0 b0) := solves_affine a0 b0

theorem headMode0_deriv0 (a0 b0 : ℝ) : deriv (headMode0 a0 b0) 0 = b0 := deriv_affine a0 b0 0

theorem headMode1_solves (a1 c1 : ℝ) : Solves 1 (headMode1 a1 c1) := solves_comb_one a1 c1

theorem headMode1_deriv0 (a1 c1 : ℝ) : deriv (headMode1 a1 c1) 0 = a1 - c1 := by
  unfold headMode1
  convert (hasDerivAt_comb a1 c1 1 0).deriv using 1 <;> norm_num

theorem headMode1_apply0 (a1 c1 : ℝ) : headMode1 a1 c1 0 = a1 + c1 := by
  unfold headMode1; simp

/-- Bound the `n = 1` growing coefficient `a₁ = (R(0) + R'(0))/2` by the weighted end norm. -/
theorem headMode1_growCoeff_bound {δ : ℝ} (hadm : 2 * (1 : ℝ) + 2 * δ + 2 < 0) (a1 c1 : ℝ) :
    a1 ^ 2 ≤ jetConst 1 δ * weightedEndNormSq δ (headMode1 a1 c1) := by
  obtain ⟨hv, hd⟩ := radial_jet_bound_pos (by norm_num) hadm (headMode1_solves a1 c1)
  have h4 : 4 * a1 ^ 2 = (headMode1 a1 c1 0 + deriv (headMode1 a1 c1) 0) ^ 2 := by
    rw [headMode1_apply0, headMode1_deriv0]; ring
  nlinarith [hv, hd, h4, sq_nonneg (headMode1 a1 c1 0 - deriv (headMode1 a1 c1) 0)]

/-- **`paper1_extraction_continuous_against_weighted_W22_end_norm` (field 5, `q`).**  The three
growing-coefficient extraction functionals `b₀, a₁, ã₁` are bounded — hence continuous — against the
genuine weighted `W^{2,2}_δ(Σ)` end norm (`δ ∈ (-3,-2)`), not merely the boundary Cauchy-data
mode-energy norm: there is `K > 0` with `b₀², a₁², ã₁² ≤ K · S`, where `S = headEndNormSq …` is the
weighted end norm² of the catenoid head field.  The tie to the geometry is kept: the extracted triple
is exactly the growing part `(catenoidDataMap …).1` of the geometric data map on the honest catenoid
separated-harmonic head-mode (`catenoidDataMap_realizes`).

LIMITATION: `S` is the Lockhart–McOwen cylindrical `W^{2,2}_δ` end norm of the head field summed over
its separated radial modes; the full 2-D Fourier synthesis (rows 5–8 shared residual) is untouched.
Only `δ < -2` of the window `δ ∈ (-3,-2)` is load-bearing (it admits the retained modes `n = 0, 1`);
`-3 < δ` is the paper's window bound excluding `n = 2`. -/
theorem paper1_extraction_continuous_against_weighted_W22_end_norm {δ : ℝ}
    (hδ1 : -3 < δ) (hδ2 : δ < -2) :
    ∃ K : ℝ, 0 < K ∧ ∀ a0 b0 a1 c1 at1 ct1 : ℝ,
      (b0 ^ 2 ≤ K * headEndNormSq δ a0 b0 a1 c1 at1 ct1 ∧
        a1 ^ 2 ≤ K * headEndNormSq δ a0 b0 a1 c1 at1 ct1 ∧
        at1 ^ 2 ≤ K * headEndNormSq δ a0 b0 a1 c1 at1 ct1) ∧
      catenoidDataMap (catenoidToFullCircle.symm (headCoeffs a0 b0 a1 c1 at1 ct1))
        = ofPaperCoeffs a0 b0 a1 c1 at1 ct1 := by
  have hadm1 : 2 * (1 : ℝ) + 2 * δ + 2 < 0 := by linarith
  have hadm0 : 2 * δ + 2 < 0 := by linarith
  have hjc : 0 < jetConst 1 δ := jetConst_pos (by norm_num) hadm1
  have hslope : 0 < -(2 * δ + 2) := by linarith
  refine ⟨max (jetConst 1 δ) (-(2 * δ + 2)), lt_max_of_lt_left hjc, ?_⟩
  intro a0 b0 a1 c1 at1 ct1
  set K := max (jetConst 1 δ) (-(2 * δ + 2)) with hK
  have hKjc : jetConst 1 δ ≤ K := le_max_left _ _
  have hKsl : -(2 * δ + 2) ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_max_of_lt_left hjc
  -- the three per-mode norms are nonnegative and dominated by S
  have hn0 := weightedEndNormSq_nonneg δ (headMode0 a0 b0)
  have hn1 := weightedEndNormSq_nonneg δ (headMode1 a1 c1)
  have hn2 := weightedEndNormSq_nonneg δ (headMode1 at1 ct1)
  have hS : headEndNormSq δ a0 b0 a1 c1 at1 ct1 =
      weightedEndNormSq δ (headMode0 a0 b0)
      + weightedEndNormSq δ (headMode1 a1 c1)
      + weightedEndNormSq δ (headMode1 at1 ct1) := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- b0² bound
    have hb : (deriv (headMode0 a0 b0) 0) ^ 2 ≤ (-(2 * δ + 2)) * weightedEndNormSq δ (headMode0 a0 b0) :=
      radial_slope_bound_zero hadm0 (headMode0_solves a0 b0)
    rw [headMode0_deriv0] at hb
    rw [hS]
    nlinarith [hb, hKsl, hn0, hn1, hn2, hKpos]
  · -- a1² bound
    have ha := headMode1_growCoeff_bound hadm1 a1 c1
    rw [hS]
    nlinarith [ha, hKjc, hn0, hn1, hn2, hKpos, hjc.le]
  · -- at1² bound
    have ha := headMode1_growCoeff_bound hadm1 at1 ct1
    rw [hS]
    nlinarith [ha, hKjc, hn0, hn1, hn2, hKpos, hjc.le]
  · -- geometric tie
    exact catenoidDataMap_realizes a0 b0 a1 c1 at1 ct1

end SteklovLean.CatenoidWeightedEndNorm

end

section AxiomCheck

open SteklovLean.CatenoidWeightedEndNorm

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.endWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.endWeight

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.endWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.endWeight_pos

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.radialTermSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.radialTermSq

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.weightedEndNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.weightedEndNormSq

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.radialTermSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.radialTermSq_nonneg

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.weightedEndNormSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.weightedEndNormSq_nonneg

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.radialTermSq_le_weightedEndNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.radialTermSq_le_weightedEndNormSq

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.radialTermSq_deriv_le_weightedEndNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.radialTermSq_deriv_le_weightedEndNormSq

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.gJp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.gJp

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.gJ0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.gJ0

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.gJm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.gJm

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.gJp_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.gJp_pos

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.gJ0_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.gJ0_pos

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.gJm_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.gJm_pos

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.gdet_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.gdet_pos

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.gram_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.gram_core

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.jetConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.jetConst

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.jetConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.jetConst_pos

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.radial_jet_bound_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.radial_jet_bound_pos

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.radial_slope_bound_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.radial_slope_bound_zero

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.headMode0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.headMode0

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.headMode1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.headMode1

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.headEndNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.headEndNormSq

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.headEndNormSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.headEndNormSq_nonneg

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.headMode0_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.headMode0_solves

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.headMode0_deriv0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.headMode0_deriv0

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.headMode1_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.headMode1_solves

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.headMode1_deriv0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.headMode1_deriv0

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.headMode1_apply0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.headMode1_apply0

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.headMode1_growCoeff_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.headMode1_growCoeff_bound

/-- info: 'SteklovLean.CatenoidWeightedEndNorm.paper1_extraction_continuous_against_weighted_W22_end_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeightedEndNorm.paper1_extraction_continuous_against_weighted_W22_end_norm

end AxiomCheck
