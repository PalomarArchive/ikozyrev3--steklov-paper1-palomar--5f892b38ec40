module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Paper1Input
public import SteklovLean.FlatTailSupremum

@[expose] public section

/-!
# Green's identity on an exhaustion, and the energy-transversality argument

## Scope, stated before the results

**Nothing geometric is proved here.**  Mathlib has no Sobolev space on a manifold, no
Laplace-Beltrami operator, no divergence theorem and no Green identity on a manifold, so the two
Green identities on the truncated surface `Σ_R = Σ ∩ {r ≤ R}` and the asymptotic decay of a
harmonic function with vanishing asymptotic data are **hypotheses**, carried by the structure
`ExhaustionSetup` below and documented field by field with the line of
`paper1_publication.tex` they come from.  Supplying an `ExhaustionSetup` for the paper's `Σ` is
exactly the work this file does not do.

What *is* proved, from those hypotheses:

* `ExhaustionSetup.cutFlux_tendsto_zero` — the **cut term vanishes**.  This is not assumed: the
  structure carries only the raw ingredients `sup_{r=R}|h| = O(R⁻²)`, `sup_{r=R}|∇h| = O(R⁻³)`,
  `length{r=R} = O(R)` and the crude bound
  `|∫_{r=R} h ∂_ν h| ≤ sup|h| · sup|∇h| · length{r=R}`, and the `O(R⁻⁴) → 0` estimate of
  `paper:1478` is derived.
* `ExhaustionSetup.green_omega` — the boundary formulation of the symplectic pairing,
  `ω(u,v) = ∫_{∂Σ} u ∂_ν v - ∫_{∂Σ} v ∂_ν u` (`paper:471`, `eq:boundary_pairing_general`).  This
  has exactly the sign and type of field 10 of `SteklovLean.Paper1Input.Paper1AnalyticInput`;
  here it is a **theorem**, deduced
  from Green's second identity on `Σ_R` together with the definition of `ω` as the limit of the
  cut integrals (`paper:383`).
* `ExhaustionSetup.green_limit` — Green's first identity in the limit, with **no cut term**.
* `ExhaustionSetup.energy_identity` / `ExhaustionSetup.energy_transversality` — the headline
  (`paper:1478-1486`): `∫_Σ |∇h|² = -‖ℓ_a‖²_{L²(∂Σ)}`, whence **both vanish** and
  `ℓ_a|_{∂Σ} = 0`.
* `ExhaustionSetup.transverse` — `q(K) ∩ V = {0}`, which is field 17 of
  `Paper1AnalyticInput`, the field its docstring calls "the deepest single input".
  `paper1_transverse` restates it for a `Paper1AnalyticInput`, so that field 17 can be demoted
  from a hypothesis to a theorem; `paper1_transverse_eq_field` is the machine check that the two
  statements are the *same* statement, and it is an `rfl`.
* `paper1_LVKEquiv`, `paper1_normExt_unique` — the two consequences the interface wants
  (`paper:1488-1493`, `paper:509`): `L_V|_{K_D} : K_D ≅ ℝ³`, and uniqueness of the normalised
  harmonic extension.  These are *not* new conditional content: they are corollaries of
  `Paper1AnalyticInput.LVK_bijective` and `aug_bij`, which already consume field 17 as a
  hypothesis of `P`.  What changes with `paper1_transverse` is that the hypothesis now has a
  proof.

## The honest count

`ExhaustionSetup` has **23 fields** (8 of them data — the functionals attached to the exhaustion
and the two constants — and 15 of them properties).  **All 23 are hypotheses; this file proves
none of them.**  They are Green's two identities on a compact piece of a Riemannian surface with
boundary, the asymptotic expansion of a harmonic function on a catenoidal end, and elementary
facts about suprema and lengths — and Mathlib has no Laplace-Beltrami operator, no divergence
theorem on a manifold and no asymptotic expansion, so none of them can be discharged here.  What
is formalised is the *deduction*.

## The one input that is carried, not proved

`transverse` needs, besides the exhaustion data, the **independence lemma** of `paper:1476`:
if `ℓ_a = a·x` vanishes on `∂Σ` then `a = 0`.  The paper proves it by extending `ℓ_a` by zero
across `∂Σ` (both Cauchy data vanish, by the free-boundary condition), applying Weyl's lemma and
harmonic unique continuation, and contradicting the classification of the ends — a component
carrying a catenoidal end cannot lie in a plane.  Weyl's lemma, unique continuation and the
classification of ends are all absent from Mathlib and the last is geometry, not analysis.  It is
therefore an **explicit hypothesis** of `transverse`, in the form `LinearIndependent ℝ` of the
coordinate boundary traces — which is field 38 of `Paper1AnalyticInput`.

## The canonical sign convention

`ExhaustionSetup.green_omega` and field 10 of `Paper1AnalyticInput` both use **the paper's** sign,
`ω(u,v) = -∫_{∂Σ}(v ∂_ν u - u ∂_ν v) dS`
`= ∫_{∂Σ}u ∂_νv - ∫_{∂Σ}v ∂_νu` (`paper:471-476`).  With
`∂_νx_i = -x_i`, this is the convention for which the paper's boundary functional
`L_V(u)_i = -∫x_i(∂_νu+u)` equals `ω(u,x_i)`.  Note that `ExhaustionSetup` does *not* assume
`om` is alternating;
`om(q u, q u) = 0` is derived from `green_second` and `om_def` (`ExhaustionSetup.om_self`), and
that is all the argument needs.

## What is deliberately absent

* `energy` is **defined** as `⨆ R, ∫_{Σ_R} |∇w|²`, not as an integral over `Σ`.  That this
  supremum *is* `∫_Σ |∇w|²` is the monotone convergence theorem for an increasing exhaustion; the
  identification is not formalised, because there is no integral over `Σ` here to identify it
  with.  Monotonicity of `R ↦ ∫_{Σ_R}|∇w|²` is a field (`gradSq_mono`); the *convergence* of the
  exhaustion integrals is a theorem, not a field.
* Only the **one-ended** case is modelled: three coordinate functions, `ℓ_a = a·x` with
  `a ∈ ℝ³`.  The multi-end statement of the paper's Theorem 8.2 is not covered.
* All quantities are real (`ℝ`), never `ℝ≥0∞`: they are signed, and `ENNReal.toReal ⊤ = 0` would
  make every bound below vacuously true for an infinite quantity.

`trivialExhaustion` is a degenerate witness that the 23 fields are consistent.  It is a
consistency check and nothing else: on it every space is trivial and every conclusion is `0 = 0`.
-/

open Filter Topology MeasureTheory
open LinearMap (BilinForm)

noncomputable section

namespace SteklovLean.GreenExhaustion

variable {W2 W0 B32 B12 Adata : Type*}
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [AddCommGroup Adata] [Module ℝ Adata]

/-! ## 1. Two abbreviations -/

/-- `‖f‖²_{L²(∂Σ)}`, written through the boundary pairing `(f,h) ↦ ∫_{∂Σ} f h dS` and the
inclusion `H^{3/2}(∂Σ) ↪ H^{1/2}(∂Σ)`.  It is *not* proved here that this is a norm; the two
properties used (`0 ≤ ·` and definiteness) are fields of `ExhaustionSetup`. -/
def bdryNormSq (bdry : B32 →L[ℝ] B12 →L[ℝ] ℝ) (j32 : B32 →L[ℝ] B12) (f : B32) : ℝ :=
  bdry f (j32 f)

/-- `ℓ_a = a·x = ∑ᵢ aᵢ xᵢ` (`paper:1476`), as an element of the harmonic functions: the
coordinate functions are harmonic by minimality, so any linear combination of them is. -/
def lcoord {lap : W2 →L[ℝ] W0}
    (xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) (a : Fin 3 → ℝ) :
    ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)) := ∑ i, a i • xco i

theorem coe_lcoord {lap : W2 →L[ℝ] W0}
    (xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) (a : Fin 3 → ℝ) :
    ((lcoord xco a : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) : W2)
      = ∑ i, a i • ((xco i : W2)) := by
  simp [lcoord]

theorem coe_lap_eq_zero {lap : W2 →L[ℝ] W0}
    (w : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) : lap (w : W2) = 0 :=
  LinearMap.mem_ker.mp w.2

/-! ## 2. The hypothesis carrier -/

/-- **The exhaustion package of `paper:1478-1486`, as a bundle of hypotheses.**

In the intended reading `W2 = W^{2,2}_δ(Σ)`, `W0 = W^{0,2}_{δ+2}(Σ)`, `B32 = H^{3/2}(∂Σ)`,
`B12 = H^{1/2}(∂Σ)`, `Adata = 𝒜 ≅ ℝ⁶`, and the parameters are the corresponding fields of
`SteklovLean.Paper1Input.Paper1AnalyticInput` — but nothing forces that reading and **no field is
proved here**.  Each field quotes the line of `paper1_publication.tex` it comes from.

The exhaustion itself is not a set-valued field: only the *numbers* attached to `Σ_R = Σ ∩ {r ≤ R}`
appear, because Mathlib cannot integrate over `Σ_R` anyway.  What ties them together is the pair
of Green identities `green_first`, `green_second`, which are the only place the exhaustion is
used. -/
structure ExhaustionSetup
    (lap : W2 →L[ℝ] W0) (tr : W2 →L[ℝ] B32) (cn : W2 →L[ℝ] B12) (j32 : B32 →L[ℝ] B12)
    (q : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)) →ₗ[ℝ] Adata)
    (om : BilinForm ℝ Adata)
    (bdry : B32 →L[ℝ] B12 →L[ℝ] ℝ)
    (xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) where
  /-- (1) `∫_{Σ_R} |∇w|² dV_g`, the Dirichlet energy on the truncated surface (`paper:1478`). -/
  gradSq : W2 → ℝ → ℝ
  /-- (2) the integrand is `≥ 0`, so the truncated energy is. -/
  gradSq_nonneg : ∀ w R, 0 ≤ gradSq w R
  /-- (3) `Σ_R` increases with `R` and the integrand is `≥ 0`, so `R ↦ ∫_{Σ_R}|∇w|²` is monotone.
  This is the *only* property of the exhaustion as a family of sets that is used. -/
  gradSq_mono : ∀ w, Monotone (gradSq w)
  /-- (4) `∫_{Σ_R} w Δ_g w dV_g`, the interior term of Green's first identity. -/
  lapPair : W2 → ℝ → ℝ
  /-- (5) the interior term vanishes on harmonic functions. -/
  lapPair_harmonic : ∀ w : W2, lap w = 0 → ∀ R, lapPair w R = 0
  /-- (6) `∫_{r=R} w ∂_ν̂ w dS_R`, the **cut term** of `paper:1478`. -/
  cutFlux : W2 → ℝ → ℝ
  /-- (7) **Green's first identity on `Σ_R`** (`paper:1478`):
  `∫_{Σ_R}|∇w|² + ∫_{Σ_R} w Δ_g w = ∫_{∂Σ} w ∂_ν w + ∫_{r=R} w ∂_ν̂ w`.
  The boundary of `Σ_R` is `∂Σ ⊔ {r = R}`, with the outward conormal of `Σ` on the first piece and
  the conormal pointing to infinity on the second — the orientation of `paper:383`. -/
  green_first : ∀ (w : W2) (R : ℝ),
    gradSq w R + lapPair w R = bdry (tr w) (cn w) + cutFlux w R
  /-- (8) `∫_{r=R}(v ∂_ν̂ u - u ∂_ν̂ v) dS_R`, the cut term of Green's *second* identity; its limit
  is the definition of `ω` (`paper:380-383`, `eq:symplectic_form`). -/
  cutPair : W2 → W2 → ℝ → ℝ
  /-- (9) **Green's second identity on `Σ_R` for two harmonic functions** (`paper:487-491`):
  `∫_{∂Σ}(v ∂_ν u - u ∂_ν v) dS + ∫_{r=R}(v ∂_ν̂ u - u ∂_ν̂ v) dS_R = 0`. -/
  green_second : ∀ (u v : W2), lap u = 0 → lap v = 0 → ∀ R : ℝ,
    (bdry (tr v) (cn u) - bdry (tr u) (cn v)) + cutPair u v R = 0
  /-- (10) **Definition of the symplectic pairing** (`paper:380-383`, Definition `def:symplectic`,
  together with the existence of the limit, `paper:389`): `ω(u,v)` is the limit of the cut
  integrals, and depends on `u, v` only through their asymptotic data `q`. -/
  om_def : ∀ u v : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)),
    Tendsto (fun R ↦ cutPair (u : W2) (v : W2) R) atTop (𝓝 (om (q u) (q v)))
  /-- (11) `sup_{r=R} |w|`. -/
  supAbs : W2 → ℝ → ℝ
  /-- (12) a supremum of absolute values is `≥ 0`. -/
  supAbs_nonneg : ∀ w R, 0 ≤ supAbs w R
  /-- (13) `sup_{r=R} |∇w|_g`. -/
  supGrad : W2 → ℝ → ℝ
  /-- (14) a supremum of norms is `≥ 0`. -/
  supGrad_nonneg : ∀ w R, 0 ≤ supGrad w R
  /-- (15) `length({r = R})` in the metric `g`. -/
  cutLen : ℝ → ℝ
  /-- (16) a length is `≥ 0`. -/
  cutLen_nonneg : ∀ R, 0 ≤ cutLen R
  /-- (17) the crude bound on the cut term: estimate the integrand by its supremum and the domain
  by its length.  The paper asserts only that the cut term vanishes (`paper:1478`); this field,
  with (19) and (20), is the estimate that delivers it. -/
  cutFlux_le : ∀ (w : W2) (R : ℝ), |cutFlux w R| ≤ supAbs w R * supGrad w R * cutLen R
  /-- (18) the constant in the length bound. -/
  lenC : ℝ
  /-- (19) `length({r = R}) = O(R)`: the end is asymptotically catenoidal, so the cut is a curve of
  length `2πR(1 + o(1))` (`paper:397`, the line element `dS_R = R(1 + O(R⁻²))dφ`). -/
  cutLen_le : ∀ R : ℝ, 1 ≤ R → cutLen R ≤ lenC * R
  /-- (20) **the decay of a harmonic function with vanishing asymptotic data** (`paper:1478`):
  `q(h) = 0` forces the end expansion of Lemma 3.4 to start at order `r⁻²`, so `h = O(r⁻²)` and
  `|∇h| = O(r⁻³)`.  This is the analytic heart of the vanishing of the cut term, and it is a
  hypothesis: the asymptotic expansion is not formalised. -/
  decay : ∀ w : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)), q w = 0 →
    ∃ C R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      supAbs (w : W2) R ≤ C / R ^ 2 ∧ supGrad (w : W2) R ≤ C / R ^ 3
  /-- (21) **the free-boundary condition** `∂_ν x_i = -x_i` on `∂Σ` (`paper:446`, `paper:478`).
  This is the only place minimality enters, and it is what produces the minus sign in
  `energy_transversality`. -/
  fb : ∀ i, cn ((xco i : W2)) = -(j32 (tr ((xco i : W2))))
  /-- (22) `∫_{∂Σ} f² dS ≥ 0`. -/
  bdry_sq_nonneg : ∀ f : B32, 0 ≤ bdryNormSq bdry j32 f
  /-- (23) `∫_{∂Σ} f² dS = 0 ⟹ f = 0`: definiteness of the `L²(∂Σ)` norm on `H^{3/2}(∂Σ)`. -/
  bdry_sq_eq_zero : ∀ f : B32, bdryNormSq bdry j32 f = 0 → f = 0

/-- info: 'SteklovLean.GreenExhaustion.ExhaustionSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExhaustionSetup

namespace ExhaustionSetup

variable {lap : W2 →L[ℝ] W0} {tr : W2 →L[ℝ] B32} {cn : W2 →L[ℝ] B12} {j32 : B32 →L[ℝ] B12}
  {q : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)) →ₗ[ℝ] Adata} {om : BilinForm ℝ Adata}
  {bdry : B32 →L[ℝ] B12 →L[ℝ] ℝ}
  {xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))}
  (E : ExhaustionSetup lap tr cn j32 q om bdry xco)

/-- `∫_Σ |∇w|² dV_g`, **defined** as the supremum of the truncated energies.  For an increasing
exhaustion with union `Σ` the monotone convergence theorem identifies this supremum with the
integral over `Σ`; that identification is not formalised, because there is no integral over `Σ`
in this package. -/
def energy (w : W2) : ℝ := ⨆ R : ℝ, E.gradSq w R

theorem energy_eq (w : W2) : E.energy w = ⨆ R : ℝ, E.gradSq w R := rfl

/-! ## 3. The cut term vanishes -/

/-- The length constant is nonnegative: a length is, and it is bounded by `lenC · 1` at `R = 1`. -/
theorem lenC_nonneg : 0 ≤ E.lenC := by
  have h1 := E.cutLen_le 1 le_rfl
  have h2 := E.cutLen_nonneg 1
  linarith

/-- **The cut term of `paper:1478` tends to zero.**  Not assumed: derived from the raw bounds
`sup_{r=R}|h| ≤ C R⁻²`, `sup_{r=R}|∇h| ≤ C R⁻³`, `length{r=R} ≤ lenC · R` and the crude estimate
`|∫_{r=R} h ∂_ν h| ≤ sup|h| · sup|∇h| · length`, which multiply to `O(R⁻⁴)`. -/
theorem cutFlux_tendsto_zero (w : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) (hqw : q w = 0) :
    Tendsto (fun R ↦ E.cutFlux (w : W2) R) atTop (𝓝 0) := by
  obtain ⟨C, R₀, hR₀, hdec⟩ := E.decay w hqw
  have hR₀pos : (0 : ℝ) < R₀ := by linarith
  have hC0 : 0 ≤ C := by
    obtain ⟨hA, -⟩ := hdec R₀ le_rfl
    have h0 := E.supAbs_nonneg (w : W2) R₀
    have hsq : (0 : ℝ) < R₀ ^ 2 := by positivity
    have hd : (0 : ℝ) ≤ C / R₀ ^ 2 := le_trans h0 hA
    simpa using (le_div_iff₀ hsq).mp hd
  refine squeeze_zero_norm' (a := fun R ↦ (C ^ 2 * E.lenC) / R ^ 4) ?_ ?_
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    have hR1 : (1 : ℝ) ≤ R := le_trans hR₀ hR
    have hRpos : (0 : ℝ) < R := by linarith
    have hRne : R ≠ 0 := ne_of_gt hRpos
    obtain ⟨hA, hG⟩ := hdec R hR
    have hLen := E.cutLen_le R hR1
    have hGn := E.supGrad_nonneg (w : W2) R
    have hLn := E.cutLen_nonneg R
    have hb := E.cutFlux_le (w : W2) R
    have h1 : E.supAbs (w : W2) R * E.supGrad (w : W2) R ≤ (C / R ^ 2) * (C / R ^ 3) :=
      mul_le_mul hA hG hGn (by positivity)
    have h2 : E.supAbs (w : W2) R * E.supGrad (w : W2) R * E.cutLen R
        ≤ (C / R ^ 2) * (C / R ^ 3) * (E.lenC * R) := by
      refine mul_le_mul h1 hLen hLn ?_
      have := E.lenC_nonneg
      positivity
    have h3 : (C / R ^ 2) * (C / R ^ 3) * (E.lenC * R) = (C ^ 2 * E.lenC) / R ^ 4 := by
      field_simp
    rw [h3] at h2
    rw [Real.norm_eq_abs]
    linarith
  · exact Tendsto.div_atTop tendsto_const_nhds (tendsto_pow_atTop (by norm_num))

/-- An exact reduction of the field-20 decay statement to a supplied transfer from a harmonic
geometric field to the canonical flat Fourier tail.  The transfer must identify both geometric
suprema with the flat envelopes and provide the source-shaped conformal factor.  This theorem
does not construct any of those identifications, a regular end, or the asymptotic-data map. -/
theorem decay_of_flatTail_envelope_transfer
    (htransfer : ∀ w : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)), q w = 0 →
      ∃ (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance))
        (c μ : ℝ) (lam ε : ℝ → AddCircle (2 * Real.pi) → ℝ) (err : ℝ → ℝ),
          0 < c ∧ 0 < μ ∧
          (∀ t θ, lam t θ = c * Real.exp (2 * t) * (1 + ε t θ)) ∧
          Asymptotics.IsBigO atTop err (fun t ↦ Real.exp (-μ * t)) ∧
          (∀ t θ, |ε t θ| ≤ err t) ∧
          (∀ R, E.supAbs (w : W2) R =
            CircleFourierL2.flatTailSupAbs f (Real.log R)) ∧
          (∀ R, E.supGrad (w : W2) R =
            CircleFourierL2.flatTailConformalCoordinateGradSup f lam (Real.log R))) :
    ∀ w : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)), q w = 0 →
      ∃ C R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        E.supAbs (w : W2) R ≤ C / R ^ 2 ∧ E.supGrad (w : W2) R ≤ C / R ^ 3 := by
  intro w hqw
  obtain ⟨f, c, μ, lam, ε, err, hc, hμ, hlam, herr, hε, hsupAbs, hsupGrad⟩ :=
    htransfer w hqw
  obtain ⟨C, R₀, hR₀, hbounds⟩ :=
    CircleFourierL2.exists_flatTail_polar_envelope_bounds_of_conformal_asymptotic
      f hc hμ hlam herr hε
  refine ⟨C, R₀, hR₀, fun R hR ↦ ?_⟩
  obtain ⟨habs, hgrad⟩ := hbounds R hR
  exact ⟨by simpa [hsupAbs R] using habs, by simpa [hsupGrad R] using hgrad⟩

/-! ## 4. Green's identity in the limit -/

/-- Green's first identity for a **harmonic** `w`, with the interior term gone. -/
theorem gradSq_eq (w : W2) (hw : lap w = 0) (R : ℝ) :
    E.gradSq w R = bdry (tr w) (cn w) + E.cutFlux w R := by
  have h := E.green_first w R
  rw [E.lapPair_harmonic w hw R] at h
  linarith

/-- The truncated energies converge to the boundary flux `∫_{∂Σ} h ∂_ν h dS`. -/
theorem tendsto_gradSq (w : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) (hqw : q w = 0) :
    Tendsto (fun R ↦ E.gradSq (w : W2) R) atTop (𝓝 (bdry (tr (w : W2)) (cn (w : W2)))) := by
  have h2 : Tendsto (fun R ↦ bdry (tr (w : W2)) (cn (w : W2)) + E.cutFlux (w : W2) R) atTop
      (𝓝 (bdry (tr (w : W2)) (cn (w : W2)) + 0)) :=
    tendsto_const_nhds.add (E.cutFlux_tendsto_zero w hqw)
  rw [add_zero] at h2
  exact h2.congr fun R ↦ (E.gradSq_eq (w : W2) (coe_lap_eq_zero w) R).symm

/-- **Green's identity on the exhaustion, in the limit, with no cut term** (`paper:1478`):
for a harmonic `h` whose asymptotic data vanish, `∫_Σ |∇h|² = ∫_{∂Σ} h ∂_ν h dS`.  The left side
is the supremum of the truncated energies (see `energy`). -/
theorem green_limit (w : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) (hqw : q w = 0) :
    E.energy (w : W2) = bdry (tr (w : W2)) (cn (w : W2)) := by
  have hT := E.tendsto_gradSq w hqw
  have hub : ∀ R, E.gradSq (w : W2) R ≤ bdry (tr (w : W2)) (cn (w : W2)) := by
    intro R
    refine ge_of_tendsto hT ?_
    filter_upwards [eventually_ge_atTop R] with R' hR'
    exact E.gradSq_mono (w : W2) hR'
  have hbdd : BddAbove (Set.range (E.gradSq (w : W2))) :=
    ⟨bdry (tr (w : W2)) (cn (w : W2)), by rintro _ ⟨R, rfl⟩; exact hub R⟩
  rw [E.energy_eq]
  refine le_antisymm (ciSup_le hub) (le_of_tendsto hT ?_)
  filter_upwards with R
  exact le_ciSup hbdd R

/-- The energy is nonnegative, for the `h` to which `green_limit` applies. -/
theorem energy_nonneg (w : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) (hqw : q w = 0) :
    0 ≤ E.energy (w : W2) := by
  rw [E.green_limit w hqw]
  exact ge_of_tendsto (E.tendsto_gradSq w hqw)
    (Eventually.of_forall fun R ↦ E.gradSq_nonneg (w : W2) R)

/-! ## 5. The boundary formulation of `ω` -/

/-- The cut term of Green's *second* identity vanishes identically on the diagonal. -/
theorem cutPair_self (w : W2) (hw : lap w = 0) (R : ℝ) : E.cutPair w w R = 0 := by
  have h := E.green_second w w hw hw R
  linarith

include E in
/-- `ω(u,u) = 0` on the image of `q`: derived from `green_second`, not assumed.  (This is weaker
than `om.IsAlt`, and it is all the argument needs.) -/
theorem om_self (w : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) : om (q w) (q w) = 0 := by
  refine tendsto_nhds_unique (E.om_def w w) ?_
  have h : (fun R : ℝ ↦ E.cutPair (w : W2) (w : W2) R) = fun _ ↦ (0 : ℝ) :=
    funext fun R ↦ E.cutPair_self (w : W2) (coe_lap_eq_zero w) R
  rw [h]
  exact tendsto_const_nhds

include E in
/-- **Proposition `prop:boundary_formulation`, `eq:boundary_pairing_general` (`paper:471`)**, here
a theorem rather than a hypothesis: for two harmonic functions
`ω(u,v) = -∫_{∂Σ}(v ∂_ν u - u ∂_ν v) dS`.
Proof: Green's second identity makes the cut integral constant in `R`, and `ω` is its limit.
This is exactly field 10 of `SteklovLean.Paper1Input.Paper1AnalyticInput`. -/
theorem green_omega (u v : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) :
    om (q u) (q v) = bdry (tr (u : W2)) (cn (v : W2)) - bdry (tr (v : W2)) (cn (u : W2)) := by
  refine tendsto_nhds_unique (E.om_def u v) ?_
  have h : (fun R : ℝ ↦ E.cutPair (u : W2) (v : W2) R)
      = fun _ ↦ bdry (tr (u : W2)) (cn (v : W2)) - bdry (tr (v : W2)) (cn (u : W2)) := by
    funext R
    have := E.green_second (u : W2) (v : W2) (coe_lap_eq_zero u) (coe_lap_eq_zero v) R
    linarith
  rw [h]
  exact tendsto_const_nhds

/-! ## 6. The headline: energy transversality -/

include E in
/-- The conormal derivative of `ℓ_a = a·x` is `-ℓ_a`: the free-boundary condition, extended from
the coordinate functions to their linear combinations. -/
theorem cn_lcoord (a : Fin 3 → ℝ) :
    cn ((lcoord xco a : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) : W2)
      = -(j32 (tr ((lcoord xco a : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) : W2))) := by
  rw [coe_lcoord]
  simp [map_sum, E.fb, smul_neg]

/-- **The energy identity of Proposition 5.17 (`paper:1478-1486`), for an abstract `L`.**

Let `u` be harmonic with vanishing boundary trace, and let `L` be harmonic and satisfy the
free-boundary relation `∂_ν L = -L` on `∂Σ` (hypothesis `hcnL`; on `Σ` this holds for every
`ℓ_a = a·x` by minimality, which is field `fb`).  Suppose the two carry the same asymptotic data,
`q(u) = q(L)`, and put `h = L - u`.  Then

  `∫_Σ |∇h|² dV_g = -‖L‖²_{L²(∂Σ)}`,

the left side being `≥ 0` and the right side `≤ 0`; hence **both vanish**, and `L` vanishes on
`∂Σ`.

The minus sign is produced by `hcnL`, i.e. by the free-boundary condition — the only place
minimality enters.  The middle step `-∫_{∂Σ} L ∂_ν u = ω(u, L)` is `green_omega`, and
`ω(u, L) = ω(L, L) = 0` uses `q(u) = q(L)` and `om_self`.

Everything is conditional on the `ExhaustionSetup` fields; nothing geometric is proved. -/
theorem energy_identity
    (u L : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)))
    (hu : tr (u : W2) = 0)
    (hcnL : cn (L : W2) = -(j32 (tr (L : W2))))
    (hq : q u = q L) :
    E.energy ((L : W2) - (u : W2)) = -(bdryNormSq bdry j32 (tr (L : W2)))
      ∧ E.energy ((L : W2) - (u : W2)) = 0
      ∧ bdryNormSq bdry j32 (tr (L : W2)) = 0
      ∧ tr (L : W2) = 0 := by
  have hcoe : ((L - u : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) : W2) = (L : W2) - (u : W2) := rfl
  have hqh : q (L - u) = 0 := by rw [map_sub, hq, sub_self]
  -- the symplectic step: `∫_{∂Σ} L ∂_ν u = -ω(u, L) = -ω(L, L) = 0`
  have hsymp : bdry (tr (L : W2)) (cn (u : W2)) = 0 := by
    have hg := E.green_omega u L
    rw [hu, hq, E.om_self L] at hg
    simp only [map_zero, zero_apply, zero_sub] at hg
    linarith
  -- the boundary term of Green's first identity, computed
  have hb : bdry (tr ((L : W2) - (u : W2))) (cn ((L : W2) - (u : W2)))
      = -(bdryNormSq bdry j32 (tr (L : W2))) - bdry (tr (L : W2)) (cn (u : W2)) := by
    have e1 : tr ((L : W2) - (u : W2)) = tr (L : W2) := by rw [map_sub, hu, sub_zero]
    have e2 : cn ((L : W2) - (u : W2)) = -(j32 (tr (L : W2))) - cn (u : W2) := by
      rw [map_sub, hcnL]
    rw [e1, e2, bdryNormSq]
    simp [map_sub, map_neg]
  -- Green's identity in the limit
  have h1 : E.energy ((L : W2) - (u : W2))
      = bdry (tr ((L : W2) - (u : W2))) (cn ((L : W2) - (u : W2))) := by
    have := E.green_limit (L - u) hqh
    rwa [hcoe] at this
  have hEq : E.energy ((L : W2) - (u : W2)) = -(bdryNormSq bdry j32 (tr (L : W2))) := by
    rw [h1, hb, hsymp, sub_zero]
  -- the two signs
  have hEnn : 0 ≤ E.energy ((L : W2) - (u : W2)) := by
    have := E.energy_nonneg (L - u) hqh
    rwa [hcoe] at this
  have hNn : 0 ≤ bdryNormSq bdry j32 (tr (L : W2)) := E.bdry_sq_nonneg _
  have hN0 : bdryNormSq bdry j32 (tr (L : W2)) = 0 := by rw [hEq] at hEnn; linarith
  exact ⟨hEq, by rw [hEq, hN0, neg_zero], hN0, E.bdry_sq_eq_zero _ hN0⟩

/-- **Proposition 5.17, energy transversality (`paper:1478-1486`)**, for the coordinate function
`ℓ_a = a·x`: the case of `energy_identity` in which the free-boundary hypothesis is discharged by
the field `fb`. -/
theorem energy_transversality
    (u : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) (hu : tr (u : W2) = 0)
    (a : Fin 3 → ℝ) (hq : q u = q (lcoord xco a)) :
    E.energy (((lcoord xco a : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) : W2) - (u : W2))
        = -(bdryNormSq bdry j32
            (tr ((lcoord xco a : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) : W2)))
      ∧ E.energy (((lcoord xco a : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) : W2) - (u : W2)) = 0
      ∧ bdryNormSq bdry j32
          (tr ((lcoord xco a : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) : W2)) = 0
      ∧ tr ((lcoord xco a : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) : W2) = 0 :=
  E.energy_identity u (lcoord xco a) hu (E.cn_lcoord a) hq

/-! ## 7. Transversality -/

include E in
/-- **`q(K) ∩ V = {0}` (`paper:1476-1486`)** — field 17 of
`SteklovLean.Paper1Input.Paper1AnalyticInput`, whose docstring calls it "the deepest single
input".

Besides the `ExhaustionSetup` fields this consumes exactly one further hypothesis, `hindep`: the
coordinate boundary traces `x_i|_{∂Σ}` are linearly independent.  The paper proves it at
`paper:1476` from Weyl's lemma, harmonic unique continuation and the classification of the ends
(a component carrying a catenoidal end cannot lie in a plane).  None of the three is in Mathlib
and the last is geometry, not analysis, so it is carried here, not faked.  It is field 38 of
`Paper1AnalyticInput`. -/
theorem transverse (hindep : LinearIndependent ℝ fun i ↦ tr ((xco i : W2))) :
    Submodule.map q (LinearMap.ker
        ((tr : W2 →ₗ[ℝ] B32).domRestrict (LinearMap.ker (lap : W2 →ₗ[ℝ] W0))))
      ⊓ Submodule.span ℝ (Set.range fun i ↦ q (xco i)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro z ⟨hz1, hz2⟩
  obtain ⟨u, hu, rfl⟩ := hz1
  have hu' : tr (u : W2) = 0 := by
    have h := LinearMap.mem_ker.mp hu
    rwa [LinearMap.domRestrict_apply] at h
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hz2
  have hq : q u = q (lcoord xco a) := by
    simp only [lcoord, map_sum, map_smul]
    exact ha.symm
  obtain ⟨-, -, -, htr⟩ := E.energy_transversality u hu' a hq
  have hsum : ∑ i, a i • tr ((xco i : W2)) = 0 := by
    rw [coe_lcoord, map_sum] at htr
    simpa using htr
  have ha0 : ∀ i, a i = 0 := Fintype.linearIndependent_iff.mp hindep a hsum
  rw [← ha]
  simp [ha0]

end ExhaustionSetup

/-! ## 8. Non-vacuity -/

section NonVacuity

/-- **The 23 fields are consistent.**  A degenerate witness: every space is the trivial one, every
map is zero, every integral is zero.  It shows only that the hypotheses can be satisfied
together — the "surface" it describes has no boundary, no end and no functions on it, so no
theorem above has any content on it.  It exists so that a contradiction hidden among the fields
would be visible. -/
def trivialExhaustion :
    ExhaustionSetup (W2 := PUnit) (W0 := PUnit) (B32 := PUnit) (B12 := PUnit) (Adata := PUnit)
      0 0 0 0 0 0 0 0 where
  gradSq _ _ := 0
  gradSq_nonneg _ _ := le_rfl
  gradSq_mono _ := monotone_const
  lapPair _ _ := 0
  lapPair_harmonic _ _ _ := rfl
  cutFlux _ _ := 0
  green_first _ _ := by simp
  cutPair _ _ _ := 0
  green_second _ _ _ _ _ := by simp
  om_def _ _ := by simp
  supAbs _ _ := 0
  supAbs_nonneg _ _ := le_rfl
  supGrad _ _ := 0
  supGrad_nonneg _ _ := le_rfl
  cutLen _ := 0
  cutLen_nonneg _ := le_rfl
  cutFlux_le _ _ := by simp
  lenC := 0
  cutLen_le _ _ := by simp
  decay _ _ := ⟨0, 1, le_rfl, fun _ _ => ⟨by simp, by simp⟩⟩
  fb _ := by simp
  bdry_sq_nonneg _ := by simp [bdryNormSq]
  bdry_sq_eq_zero f _ := Subsingleton.elim f 0

theorem exhaustionSetup_nonempty :
    Nonempty (ExhaustionSetup (W2 := PUnit) (W0 := PUnit) (B32 := PUnit) (B12 := PUnit)
      (Adata := PUnit) 0 0 0 0 0 0 0 0) :=
  ⟨trivialExhaustion⟩

end NonVacuity

/-! ## 9. The bridge to `SteklovLean.Paper1Input` -/

section Paper1

open SteklovLean.Paper1Input

variable {H V B32 B12 W2 W0 Adata : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2] [CompleteSpace W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0] [CompleteSpace W0]
  [AddCommGroup Adata] [Module ℝ Adata] [FiniteDimensional ℝ Adata]

/-- **Conditional reduction of field 17 of `Paper1AnalyticInput`.**  Given the exhaustion package
over the same maps, the proposition carried by `transverse` is a theorem.  The form `om` is left
free because the conclusion does not mention it.

Field 38 (`coord_traces_indep`) is still consumed, as a hypothesis of `P`; so is every field of
`ExhaustionSetup`, none of which is proved anywhere in this package. -/
theorem paper1_transverse (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata)
    {om : BilinForm ℝ Adata}
    (E : ExhaustionSetup P.lap P.tr P.conormal P.j32 P.q om P.bdry P.xco) :
    Submodule.map P.q (LinearMap.ker
        ((P.tr : W2 →ₗ[ℝ] B32).domRestrict (LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))))
      ⊓ Submodule.span ℝ (Set.range fun i ↦ P.q (P.xco i)) = ⊥ :=
  E.transverse (LinearIndependent.of_comp (P.i32 : B32 →ₗ[ℝ] V) P.coord_traces_indep)

/-- **Exact bridge for field 10.**  The proof uses only `E`; the complete input `P` supplies the
names and types of the maps.  In particular it does not invoke `P.green`. -/
theorem paper1_green (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata)
    (E : ExhaustionSetup P.lap P.tr P.conormal P.j32 P.q P.om P.bdry P.xco) :
    ∀ u v : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0)),
      P.om (P.q u) (P.q v)
        = P.bdry (P.tr (u : W2)) (P.conormal (v : W2))
          - P.bdry (P.tr (v : W2)) (P.conormal (u : W2)) :=
  E.green_omega

/-- Machine check that `paper1_green` has exactly the proposition carried by field 10. -/
theorem paper1_green_eq_field (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata)
    (E : ExhaustionSetup P.lap P.tr P.conormal P.j32 P.q P.om P.bdry P.xco) :
    paper1_green P E = P.green := rfl

/-- `L_V|_{K_D} : K_D ≅ ℝ³` (`paper:1488-1493`), packaged as a linear equivalence.  The
bijectivity is `Paper1AnalyticInput.LVK_bijective`, which consumes the existing field 17.  A
future base interface can use `paper1_transverse` to construct that field from an exhaustion. -/
def paper1_LVKEquiv (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata) :
    ↥P.Kd ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.ofBijective P.LVK P.LVK_bijective

/-- **Uniqueness of the normalised harmonic extension** (`paper:509`, `paper:1493`): a
harmonic `u` with prescribed trace `f` and vanishing normalisation `L_V(u) = 0` is *the*
normalised extension `u_f`.  Immediate from injectivity of the augmented operator, which is
`Paper1AnalyticInput.aug_bij` and rests on field 17. -/
theorem paper1_normExt_unique (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata)
    (f : B32) (u : W2) (h1 : P.lap u = 0) (h2 : P.tr u = f) (h3 : P.LV u = 0) :
    u = P.normExt f := by
  refine P.aug_bij.1 ?_
  rw [P.aug_normExt f, P.aug_apply, h1, h2, h3]

/-- **Machine check that `paper1_transverse` really is field 17.**  The equation forces the two
statements to have the same type; proof irrelevance then makes `rfl` close it.  If the shape of
either ever drifted, this line would stop compiling. -/
theorem paper1_transverse_eq_field (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata)
    {om : BilinForm ℝ Adata}
    (E : ExhaustionSetup P.lap P.tr P.conormal P.j32 P.q om P.bdry P.xco) :
    paper1_transverse P E = P.transverse := rfl

end Paper1

end SteklovLean.GreenExhaustion

section AxiomCheck
open SteklovLean.GreenExhaustion
/-- info: 'SteklovLean.GreenExhaustion.ExhaustionSetup.cutFlux_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExhaustionSetup.cutFlux_tendsto_zero
/-- info: 'SteklovLean.GreenExhaustion.ExhaustionSetup.decay_of_flatTail_envelope_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExhaustionSetup.decay_of_flatTail_envelope_transfer
/-- info: 'SteklovLean.GreenExhaustion.ExhaustionSetup.green_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExhaustionSetup.green_limit
/-- info: 'SteklovLean.GreenExhaustion.ExhaustionSetup.green_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExhaustionSetup.green_omega
/-- info: 'SteklovLean.GreenExhaustion.ExhaustionSetup.energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExhaustionSetup.energy_identity
/-- info: 'SteklovLean.GreenExhaustion.ExhaustionSetup.energy_transversality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExhaustionSetup.energy_transversality
/-- info: 'SteklovLean.GreenExhaustion.ExhaustionSetup.transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExhaustionSetup.transverse
/-- info: 'SteklovLean.GreenExhaustion.trivialExhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trivialExhaustion
/-- info: 'SteklovLean.GreenExhaustion.exhaustionSetup_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exhaustionSetup_nonempty
/-- info: 'SteklovLean.GreenExhaustion.paper1_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paper1_transverse
/-- info: 'SteklovLean.GreenExhaustion.paper1_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paper1_green
/-- info: 'SteklovLean.GreenExhaustion.paper1_green_eq_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paper1_green_eq_field
/-- info: 'SteklovLean.GreenExhaustion.paper1_LVKEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paper1_LVKEquiv
/-- info: 'SteklovLean.GreenExhaustion.paper1_normExt_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paper1_normExt_unique
/-- info: 'SteklovLean.GreenExhaustion.paper1_transverse_eq_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paper1_transverse_eq_field
/-- info: 'SteklovLean.GreenExhaustion.ExhaustionSetup.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExhaustionSetup.energy
/-- info: 'SteklovLean.GreenExhaustion.bdryNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdryNormSq
/-- info: 'SteklovLean.GreenExhaustion.lcoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lcoord
end AxiomCheck
