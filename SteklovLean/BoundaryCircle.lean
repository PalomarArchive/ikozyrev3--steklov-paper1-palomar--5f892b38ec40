module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.HalfCylinder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section

/-!
# The boundary circle: a flat model toolkit for the collar of `∂Σ`

## What this file is, and what it is not

Mathlib has no Sobolev space on a manifold, no trace operator, no Rellich–Kondrachov and no
Laplace–Beltrami.  It does have an axiomatic covariant derivative (`CovariantDerivative`, with
`IsMetricCompatible` and `torsion`) but constructs no connection — no Levi-Civita existence, no
Christoffel symbols, no parallel transport — so the quantity `|∇² f|_g` of the paper's weighted
norm (:250--262) is writable only by *positing* the connection and the fibre metric, and nothing
about it is constructible or provable.  The paper's own trace theorem (:303--333) is therefore
*not* formalised here, and nothing below should be read as formalising it.

What this file does is build the flat model that the paper's proof reduces to, and only that.
The paper's argument is: the trace sees only a fixed compact collar of `∂Σ`, the weight `ρ` is
bounded between positive constants there (:246), so the weighted problem *is* the unweighted
problem on a compact collar; and `∂Σ` is a compact `1`-manifold, i.e. a finite disjoint union of
circles.  On a circle the Sobolev scale can be *defined* by Fourier coefficients, and on a flat
periodic collar `S¹ × [0,a]` the trace can be estimated by hand.  That model is what is proved
here.

**Scope, stated before the results.**  Every *analytic* theorem below lives on the *flat*
periodic collar `ℝ/L × [0,T]` and the *round* circle; the last section (`CollarTrace`) is an
abstract carrier of hypotheses and proves nothing about any surface at all.  The paper's `Σ`
carries a genuine induced metric and its collar is only approximately flat.  To transfer these
statements to `Σ` one still needs, and this file does not supply:

* a bi-Lipschitz (or conformal) identification of a collar neighbourhood of `∂Σ` with a flat
  `S¹ × [0,a]`, under which the metric coefficients are two-sidedly bounded — the paper gets this
  from the boundedness of `ρ` near `∂Σ` (:246) together with the conformal structure of the end
  (Lemma `lem:conformal_end`);
* the invariance of the Sobolev scale on the circle under such an identification;
* the identification of the actual boundary components and collar partition with the finite flat
  component model below.

Until those three are formalised, the results here are a *model computation*, not the general
trace theorem.

## Main results

* `hsMeasure`, `Hs` — the scale `H^s(S¹)` **defined** as the Fourier-coefficient space
  `L²(ℤ, ⟨n⟩^{2s} · counting)`.  This is a definition, not a theorem: it agrees with the intrinsic
  `H^s` of the round circle, but that agreement is not proved here.  Its virtue is that every
  Hilbert-space instance resolves by instance search (`hsCompleteSpace`), and that the scale is
  nested (`hsMeasure_mono`).
* `rellich_circle` — **Rellich–Kondrachov on the circle**, in the Fourier model: the embedding
  `H¹(S¹) ↪ L²(S¹)`, which in Fourier variables is multiplication by `⟨n⟩⁻¹`, is a compact
  operator on `ℓ²(ℤ)`.  This is the input the paper's trace theorem uses at :328--330, in the
  model where the boundary is one round circle.
* `green_periodic_collar` — Green/divergence on a flat periodic collar: Mathlib's divergence
  theorem is on a rectangle in `ℝ²`, and identifying the two vertical sides kills their boundary
  terms, leaving exactly the two cross-section integrals.
* `trace1d` — **the one-dimensional multiplicative trace inequality**, which is the paper's
  `eq:mult_trace` at :325--327 in one variable: `c(0)² ≤ a⁻¹∫₀^a c² + 2∫₀^a |c c'|`.
* `trace1d_mode`, `trace_collar_fourier` — the Fourier-side collar trace estimate for real
modes, assembled from `trace1d` mode by mode; `trace1d_mode_complex` and
`trace_collar_fourier_complex` give the same estimate for the complex coefficients produced
by Fourier analysis.  The summed forms carry an explicit `Summable` hypothesis on the
right-hand side; without it the statement is *false*, because an unsummable `∑'` evaluates to
`0` in Lean (see the note before `trace_collar_fourier`).
* `conormal_trace_collar_fourier_complex` — the same flat Fourier estimate applied to the
  longitudinal derivative, giving the model `H² → H^(1/2)` conormal bound with explicit first
  and second derivative summability; its finite-component companion assembles this estimate
  across an explicit finite family of round collars. Neither is a conormal trace on the paper
  surface.
* `CollarTrace` — the interface recording, as hypotheses, exactly what the paper proves about the
  compact collar (:504--514) and Green's identity with the flux at infinity (:1471--1495).  It is
  a hypothesis carrier, **not** a proof of its own fields; `LV` and `dtn_symmetric` are the two
  consumers, and they are genuinely derived from the fields.
-/

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

noncomputable section

namespace SteklovLean.BoundaryCircle

/-! ## 1. The Sobolev scale of a circle, by Fourier coefficients

The Japanese bracket `⟨n⟩ = (1 + n²)^{1/2}` weights the counting measure on `ℤ`, and `H^s` is
`L²` of that weighted measure.  This is a *definition* of the scale, chosen because it makes the
Hilbert structure free; the theorem that it agrees with the intrinsic `H^s` of the round circle
(via `fourierBasis`) is not proved here. -/

/-- `⟨n⟩^{2s} = (1 + n²)^s` as a density on `ℤ`. -/
def japDensity (s : ℝ) : ℤ → ENNReal := fun n ↦ ENNReal.ofReal ((1 + (n : ℝ) ^ 2) ^ s)

theorem japDensity_zero : japDensity 0 = 1 := by
  funext n
  simp [japDensity]

/-- the measure `⟨n⟩^{2s} · (counting measure)` on `ℤ` -/
def hsMeasure (s : ℝ) : Measure ℤ := Measure.count.withDensity (japDensity s)

/-- at `s = 0` the scale is plain `ℓ²(ℤ)`: the density is `1`. -/
theorem hsMeasure_zero : hsMeasure 0 = Measure.count := by
  rw [hsMeasure, japDensity_zero, withDensity_one]

/-- the scale is nested: a larger smoothness index gives a larger measure, hence a smaller space.
(Only the inequality of measures is proved; the induced inclusion of `Lp` spaces is not built.) -/
theorem hsMeasure_mono {s t : ℝ} (h : s ≤ t) : hsMeasure s ≤ hsMeasure t :=
  withDensity_mono (ae_of_all _ fun n ↦ ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ((n : ℝ))]) h))

/-- **`H^s` of a circle**, *defined* as its space of Fourier coefficients: the genuine Mathlib
`Lp` space of the weighted counting measure `hsMeasure s`.  The identification with the intrinsic
Sobolev space of the round circle is not part of this definition. -/
abbrev Hs (s : ℝ) : Type := Lp ℂ 2 (hsMeasure s)

/-- Summability of the displayed weighted Fourier coefficient squares constructs an actual
element of the coefficient-model `H^s`.  This uses only the definition of `Hs` as weighted
counting-measure `Lp`; it does not identify that model with an intrinsic Sobolev space of a
geometric circle. -/
theorem memLp_two_hsMeasure_of_summable {s : ℝ} (c : ℤ → ℂ)
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖c n‖ ^ 2) :
    MemLp c 2 (hsMeasure s) := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_of_countable c).aestronglyMeasurable).2
  rw [hsMeasure, integrable_withDensity_iff (μ := Measure.count) (by fun_prop)]
  · rw [integrable_count_iff]
    refine hsum.congr ?_
    intro n
    simp only [japDensity]
    rw [ENNReal.toReal_ofReal]
    · rw [Real.norm_eq_abs, abs_of_nonneg]
      · ring
      · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
    · exact Real.rpow_nonneg (by positivity) _
  · filter_upwards [] with n
    exact ENNReal.ofReal_lt_top

/-- witness that the normed group structure of `H^s` is found by instance search -/
@[instance_reducible] def hsNormedAddCommGroup (s : ℝ) : NormedAddCommGroup (Hs s) := inferInstance

/-- witness that the inner product structure of `H^s` is found by instance search -/
@[instance_reducible] def hsInnerProductSpace (s : ℝ) : InnerProductSpace ℂ (Hs s) := inferInstance

/-- `H^s` is complete, at every `s`: the whole point of realising the scale as a weighted `ℓ²`. -/
theorem hsCompleteSpace (s : ℝ) : CompleteSpace (Hs s) := inferInstance

/-! ## 2. Rellich–Kondrachov on the circle

In Fourier variables the embedding `H¹(S¹) ↪ L²(S¹)` is multiplication by the symbol `⟨n⟩⁻¹`,
so compactness of the embedding is compactness of a diagonal operator on `ℓ²(ℤ)` whose weights
tend to `0` — which is `SteklovLean.HalfCylinder.isCompactOperator_diagCLM`. -/

/-- `⟨n⟩⁻¹ = (1 + n²)^{-1/2}`: the symbol of the embedding `H¹(S¹) ↪ L²(S¹)` in Fourier
variables. -/
def japInv (n : ℤ) : ℝ := (1 + (n : ℝ) ^ 2) ^ (-(1 : ℝ) / 2)

theorem japInv_le_one (n : ℤ) : |japInv n| ≤ 1 := by
  have h1 : (1 : ℝ) ≤ 1 + (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ))]
  have hpos : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by linarith
  have hle : (1 + (n : ℝ) ^ 2) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  rw [japInv, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact hle

theorem tendsto_japInv : Tendsto japInv cofinite (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num))
    have h2 : Tendsto (fun y : ℝ ↦ y ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (y := (1 : ℝ) / 2) (by norm_num)
      simpa [neg_div] using this
    exact h2.comp h1
  have hreal' : Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 : ℝ) / 2)) atBot (𝓝 0) := by
    have hc : Tendsto (fun x : ℝ ↦ -x) atBot atTop := tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using hreal.comp hc
  rw [Int.cofinite_eq, tendsto_sup]
  exact ⟨hreal'.comp ((tendsto_intCast_atBot_iff (R := ℝ)).2 tendsto_id),
    hreal.comp tendsto_intCast_atTop_atTop⟩

/-- **Rellich–Kondrachov on the circle**, in the Fourier model: the embedding `H¹(S¹) ↪ L²(S¹)`,
which in Fourier variables is multiplication by `⟨n⟩⁻¹`, is a compact operator on `ℓ²(ℤ)`.

This is the compactness input that the paper's trace theorem invokes at :328--330, in the model
case where `∂Σ` is a single round circle.  What is compact here is the *diagonal multiplier*
`diagCLM japInv`; the identification of that multiplier with the intrinsic embedding
`H¹(S¹) ↪ L²(S¹)` is the unproved half (see the scope note in the module docstring). -/
theorem rellich_circle :
    IsCompactOperator ((HalfCylinder.diagCLM japInv 1 japInv_le_one zero_le_one :
      HalfCylinder.L2 ℤ →L[ℝ] HalfCylinder.L2 ℤ) : HalfCylinder.L2 ℤ → HalfCylinder.L2 ℤ) :=
  HalfCylinder.isCompactOperator_diagCLM japInv_le_one zero_le_one tendsto_japInv

/-- The reciprocal Japanese-bracket multiplier still tends to zero when the Fourier index is
augmented by a finite boundary-component label. -/
theorem tendsto_japInv_component {κ : Type*} [Finite κ] :
    Tendsto (fun p : κ × ℤ ↦ japInv p.2) cofinite (𝓝 0) := by
  apply tendsto_japInv.comp
  rw [← Filter.coprod_cofinite, Filter.cofinite_eq_bot, Filter.bot_coprod]
  exact tendsto_comap

/-- Rellich--Kondrachov for an explicit finite disjoint union of round circles, represented in
Fourier variables by the finite component label times the integer frequency.  This is still only
the flat Fourier model; no identification with the actual boundary components of `Sigma` is
claimed. -/
theorem rellich_circle_finset {κ : Type*} [Finite κ] [DecidableEq κ] :
    IsCompactOperator ((HalfCylinder.diagCLM (fun p : κ × ℤ ↦ japInv p.2) 1
      (fun p ↦ japInv_le_one p.2) zero_le_one :
        HalfCylinder.L2 (κ × ℤ) →L[ℝ] HalfCylinder.L2 (κ × ℤ)) :
      HalfCylinder.L2 (κ × ℤ) → HalfCylinder.L2 (κ × ℤ)) :=
  HalfCylinder.isCompactOperator_diagCLM (I := κ × ℤ) (w := fun p ↦ japInv p.2)
    (C := 1) (fun p ↦ japInv_le_one p.2) zero_le_one tendsto_japInv_component

/-! ## 3. Green's identity on a flat periodic collar

Mathlib's only divergence theorem is on a rectangle in `ℝ²`
(`MeasureTheory.integral2_divergence_prod_of_hasFDerivAt`).  The paper's collar
`Σ ∩ {ρ ≤ 2R₀}` is, in the flat model, `S¹ × [0,T]` — a rectangle with the two vertical sides
identified.  The identification kills the two side terms, leaving exactly the two cross-section
integrals a collar Green identity needs. -/

/-- On the rectangle `[0,L] × [0,T]`, if the first field `f` takes the same values on the two
vertical sides, the divergence theorem retains only the two cross-section boundary terms: the
`θ = 0` and `θ = L` contributions cancel.

This is the flat model of the collar `S¹ × [0,T]`.  Periodicity enters only as the hypothesis
`hper`, on `f` alone, which is all the cancellation needs; nothing here asserts that the paper's
collar *is* such a rectangle, and no metric appears — the divergence is the flat one. -/
theorem green_periodic_collar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (f g : ℝ × ℝ → E) (f' g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] E) (L T : ℝ)
    (hper : ∀ y, f (L, y) = f (0, y))
    (Hcf : ContinuousOn f (uIcc 0 L ×ˢ uIcc 0 T))
    (Hcg : ContinuousOn g (uIcc 0 L ×ˢ uIcc 0 T))
    (Hdf : ∀ x ∈ Ioo (min 0 L) (max 0 L) ×ˢ Ioo (min 0 T) (max 0 T), HasFDerivAt f (f' x) x)
    (Hdg : ∀ x ∈ Ioo (min 0 L) (max 0 L) ×ˢ Ioo (min 0 T) (max 0 T), HasFDerivAt g (g' x) x)
    (Hi : IntegrableOn (fun x ↦ f' x (1, 0) + g' x (0, 1)) (uIcc 0 L ×ˢ uIcc 0 T)) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..T, f' (x, y) (1, 0) + g' (x, y) (0, 1))
      = (∫ x in (0 : ℝ)..L, g (x, T)) - ∫ x in (0 : ℝ)..L, g (x, 0) := by
  have h := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt
    f g f' g' 0 0 L T Hcf Hcg Hdf Hdg Hi
  rw [h]
  have hcancel : (∫ y in (0 : ℝ)..T, f (L, y)) = ∫ y in (0 : ℝ)..T, f (0, y) :=
    intervalIntegral.integral_congr fun y _ ↦ hper y
  rw [hcancel]
  abel

/-- The outward flux density on the lower boundary `t = 0` of a flat collar whose interior is
`0 < t < T`.  The sign is negative because the outward normal there is `-∂ₜ`. -/
def flatOutwardLowerFlux {E : Type*} [Neg E] (g : ℝ × ℝ → E) (x : ℝ) : E := -g (x, 0)

/-- The outward flux density on the upper boundary `t = T` of a flat collar.  Its outward normal
is `+∂ₜ`; this remains only a flat-coordinate convention. -/
def flatOutwardUpperFlux {E : Type*} (g : ℝ × ℝ → E) (T x : ℝ) : E := g (x, T)

/-- The periodic-collar divergence identity written as the sum of the two outward fluxes.  This
is exactly `green_periodic_collar` with the lower-boundary sign made explicit.  It does not
identify a geometric collar, boundary orientation, or Green formula on the paper surface. -/
theorem green_periodic_collar_outward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (f g : ℝ × ℝ → E) (f' g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] E) (L T : ℝ)
    (hper : ∀ y, f (L, y) = f (0, y))
    (Hcf : ContinuousOn f (uIcc 0 L ×ˢ uIcc 0 T))
    (Hcg : ContinuousOn g (uIcc 0 L ×ˢ uIcc 0 T))
    (Hdf : ∀ x ∈ Ioo (min 0 L) (max 0 L) ×ˢ Ioo (min 0 T) (max 0 T), HasFDerivAt f (f' x) x)
    (Hdg : ∀ x ∈ Ioo (min 0 L) (max 0 L) ×ˢ Ioo (min 0 T) (max 0 T), HasFDerivAt g (g' x) x)
    (Hi : IntegrableOn (fun x ↦ f' x (1, 0) + g' x (0, 1)) (uIcc 0 L ×ˢ uIcc 0 T)) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..T, f' (x, y) (1, 0) + g' (x, y) (0, 1))
      = (∫ x in (0 : ℝ)..L, flatOutwardUpperFlux g T x) +
        ∫ x in (0 : ℝ)..L, flatOutwardLowerFlux g x := by
  rw [green_periodic_collar f g f' g' L T hper Hcf Hcg Hdf Hdg Hi]
  change (∫ x in (0 : ℝ)..L, g (x, T)) - ∫ x in (0 : ℝ)..L, g (x, 0) =
    (∫ x in (0 : ℝ)..L, g (x, T)) + ∫ x in (0 : ℝ)..L, -g (x, 0)
  rw [intervalIntegral.integral_neg]
  abel

/-! ## 4. The one-dimensional multiplicative trace inequality

This is the analytic heart of the paper's `eq:mult_trace` (:325--327), in one variable and with
explicit constants: the boundary value of a `C¹` function on a collar `[0,a]` is controlled by
its `L²` norm and the cross term `∫|c c'|` on the collar. -/

/-- **The one-dimensional trace inequality** (the paper's `eq:mult_trace`, :325--327, in one
variable).  For a `C¹` function on a collar `[0,a]` with `a > 0`,
`c(0)² ≤ a⁻¹ ∫₀^a c² + 2 ∫₀^a |c c'|`.

The proof is the paper's: integrate `(c²)' = 2cc'` from `0` to `t`, so `c(0)² ≤ c(t)² + 2∫|cc'|`
for every `t ∈ [0,a]`, then average over `t`.  The `C¹` hypothesis on all of `ℝ` is a
simplification of the model — the paper works with `H¹` functions on the collar. -/
theorem trace1d (c : ℝ → ℝ) (hc : ContDiff ℝ 1 c) {a : ℝ} (ha : 0 < a) :
    c 0 ^ 2 ≤ a⁻¹ * (∫ t in (0 : ℝ)..a, c t ^ 2)
      + 2 * ∫ t in (0 : ℝ)..a, |c t * deriv c t| := by
  have hcd : Differentiable ℝ c := hc.differentiable (by norm_num)
  have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hcc : Continuous c := hcd.continuous
  set J : ℝ := ∫ s in (0 : ℝ)..a, |c s * deriv c s| with hJ
  -- pointwise bound at every `t ∈ [0,a]`
  have key : ∀ t ∈ Icc (0 : ℝ) a, c 0 ^ 2 ≤ c t ^ 2 + 2 * J := by
    intro t ht
    have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ c r ^ 2) (2 * c s * deriv c s) s := by
      intro s
      have h := ((hcd s).hasDerivAt).mul ((hcd s).hasDerivAt)
      have hsq : (c * c : ℝ → ℝ) = fun r : ℝ ↦ c r ^ 2 := by
        funext r; show c r * c r = c r ^ 2; ring
      rw [hsq, show deriv c s * c s + c s * deriv c s = 2 * c s * deriv c s by ring] at h
      exact h
    have hint : IntervalIntegrable (fun s ↦ 2 * c s * deriv c s) MeasureTheory.volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hftc : (∫ s in (0 : ℝ)..t, 2 * c s * deriv c s) = c t ^ 2 - c 0 ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint
    have habs : |∫ s in (0 : ℝ)..t, 2 * c s * deriv c s|
        ≤ ∫ s in (0 : ℝ)..t, |2 * c s * deriv c s| :=
      intervalIntegral.abs_integral_le_integral_abs ht.1
    have hmono : (∫ s in (0 : ℝ)..t, |2 * c s * deriv c s|)
        ≤ ∫ s in (0 : ℝ)..a, |2 * c s * deriv c s| := by
      refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      filter_upwards with s using abs_nonneg _
    have hrw : (∫ s in (0 : ℝ)..a, |2 * c s * deriv c s|) = 2 * J := by
      rw [hJ, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      show |2 * c s * deriv c s| = 2 * |c s * deriv c s|
      rw [mul_assoc, abs_mul]
      norm_num
    have hlow : c t ^ 2 - c 0 ^ 2 ≥ -(2 * J) := by
      rw [← hftc]
      linarith [(abs_le.1 (le_trans habs (hmono.trans_eq hrw))).1]
    linarith
  -- integrate the pointwise bound over `t ∈ [0,a]`
  have hI : (∫ _t in (0 : ℝ)..a, c 0 ^ 2) ≤ ∫ t in (0 : ℝ)..a, (c t ^ 2 + 2 * J) :=
    intervalIntegral.integral_mono_on ha.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) key
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const] at hI
  simp only [sub_zero, smul_eq_mul] at hI
  have haJ : a * c 0 ^ 2 ≤ (∫ t in (0 : ℝ)..a, c t ^ 2) + a * (2 * J) := hI
  rw [← sub_nonneg]
  have h2 : 0 ≤ a⁻¹ * ((∫ t in (0 : ℝ)..a, c t ^ 2) + a * (2 * J) - a * c 0 ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have h3 : a⁻¹ * ((∫ t in (0 : ℝ)..a, c t ^ 2) + a * (2 * J) - a * c 0 ^ 2)
      = a⁻¹ * (∫ t in (0 : ℝ)..a, c t ^ 2) + 2 * J - c 0 ^ 2 := by
    field_simp
  linarith [h3 ▸ h2]

/-! ## 5. The collar trace estimate in Fourier variables

Writing `H¹(S¹ × [0,a])` modewise as `⨁_n H¹_{⟨n⟩}([0,a])`, the trace is `c ↦ c(0)` on each
mode, and `trace1d` applied to the `n`-th mode with the weight `⟨n⟩` is the summand estimate. -/

/-- the elementary algebra behind `trace1d_mode`: with `A = ∫c²`, `B = ∫c'²`, `J = ∫|c c'|`
and `ainv = a⁻¹`, the one-dimensional trace bound and the Cauchy–Schwarz step combine to the
weighted bound.  Stated separately so that the analysis and the arithmetic stay apart. -/
theorem trace_mode_algebra {A B J c0 lam ainv : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 1 ≤ lam) (hainv : 0 < ainv)
    (h0 : c0 ^ 2 ≤ ainv * A + 2 * J)
    (hcs : 2 * lam * J ≤ lam ^ 2 * A + B) :
    lam * c0 ^ 2 ≤ (1 + ainv) * (lam ^ 2 * A + B) := by
  have hlam0 : (0 : ℝ) ≤ lam := le_trans zero_le_one hlam
  have h1 : lam * c0 ^ 2 ≤ lam * (ainv * A + 2 * J) := mul_le_mul_of_nonneg_left h0 hlam0
  have hgap : (0 : ℝ) ≤ lam ^ 2 - lam := by nlinarith
  have h2 : lam * (ainv * A) ≤ ainv * (lam ^ 2 * A) := by
    nlinarith [mul_nonneg (mul_nonneg hainv.le hA) hgap]
  nlinarith [h1, h2, hcs, mul_nonneg hainv.le hB]

/-- the single-mode collar trace estimate: for a weight `lam ≥ 1` (in the application
`lam = ⟨n⟩`), `lam · c(0)² ≤ (1 + a⁻¹)(lam² ∫₀^a c² + ∫₀^a c'²)`.

This is `trace1d` plus the Cauchy–Schwarz step `2 lam |c c'| ≤ lam² c² + c'²`, which is what
turns the cross term of the paper's `eq:mult_trace` (:325--327) into a genuine `H¹` bound. -/
theorem trace1d_mode (c : ℝ → ℝ) (hc : ContDiff ℝ 1 c) {a lam : ℝ} (ha : 0 < a)
    (hlam : 1 ≤ lam) :
    lam * c 0 ^ 2
      ≤ (1 + a⁻¹) * (lam ^ 2 * (∫ t in (0 : ℝ)..a, c t ^ 2)
          + ∫ t in (0 : ℝ)..a, deriv c t ^ 2) := by
  have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hcc : Continuous c := (hc.differentiable (by norm_num)).continuous
  have hlam0 : (0 : ℝ) ≤ lam := le_trans zero_le_one hlam
  have hA0 : 0 ≤ ∫ t in (0 : ℝ)..a, c t ^ 2 :=
    intervalIntegral.integral_nonneg ha.le fun t _ ↦ sq_nonneg _
  have hB0 : 0 ≤ ∫ t in (0 : ℝ)..a, deriv c t ^ 2 :=
    intervalIntegral.integral_nonneg ha.le fun t _ ↦ sq_nonneg _
  -- Cauchy–Schwarz mode by mode: `2 lam |c c'| ≤ lam² c² + c'²`
  have hcs : 2 * lam * (∫ t in (0 : ℝ)..a, |c t * deriv c t|)
      ≤ lam ^ 2 * (∫ t in (0 : ℝ)..a, c t ^ 2) + ∫ t in (0 : ℝ)..a, deriv c t ^ 2 := by
    have hstep : (∫ t in (0 : ℝ)..a, 2 * lam * |c t * deriv c t|)
        ≤ ∫ t in (0 : ℝ)..a, (lam ^ 2 * c t ^ 2 + deriv c t ^ 2) := by
      refine intervalIntegral.integral_mono_on ha.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ ↦ ?_
      have h1 : 2 * lam * |c t * deriv c t| ≤ lam ^ 2 * |c t| ^ 2 + |deriv c t| ^ 2 := by
        nlinarith [sq_nonneg (lam * |c t| - |deriv c t|), abs_mul (c t) (deriv c t),
          abs_nonneg (c t), abs_nonneg (deriv c t)]
      rwa [sq_abs, sq_abs] at h1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul] at hstep
    exact hstep
  exact trace_mode_algebra hA0 hB0 hlam (by positivity) (trace1d c hc ha) hcs

/-- The complex-coefficient form of `trace1d_mode`.  Actual Fourier coefficients take values in
`ℂ`; this theorem is obtained by applying the real estimate to their real and imaginary parts and
using `‖z‖² = z.re² + z.im²`.  It is still only a flat interval calculation. -/
theorem trace1d_mode_complex (c : ℝ → ℂ) (hc : ContDiff ℝ 1 c) {a lam : ℝ} (ha : 0 < a)
    (hlam : 1 ≤ lam) :
    lam * ‖c 0‖ ^ 2
      ≤ (1 + a⁻¹) * (lam ^ 2 * (∫ t in (0 : ℝ)..a, ‖c t‖ ^ 2)
          + ∫ t in (0 : ℝ)..a, ‖deriv c t‖ ^ 2) := by
  have hcre : ContDiff ℝ 1 (fun t ↦ (c t).re) := by
    rw [show (fun t ↦ (c t).re) = (Complex.reCLM : ℂ → ℝ) ∘ c by funext t; rfl]
    exact hc.continuousLinearMap_comp Complex.reCLM
  have hcim : ContDiff ℝ 1 (fun t ↦ (c t).im) := by
    rw [show (fun t ↦ (c t).im) = (Complex.imCLM : ℂ → ℝ) ∘ c by funext t; rfl]
    exact hc.continuousLinearMap_comp Complex.imCLM
  have hdre : deriv (fun t ↦ (c t).re) = fun t ↦ (deriv c t).re := by
    funext t
    change deriv ((Complex.reCLM : ℂ → ℝ) ∘ c) t = Complex.reCLM (deriv c t)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hc.differentiable (by norm_num) t).hasDerivAt)).deriv
  have hdim : deriv (fun t ↦ (c t).im) = fun t ↦ (deriv c t).im := by
    funext t
    change deriv ((Complex.imCLM : ℂ → ℝ) ∘ c) t = Complex.imCLM (deriv c t)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      ((hc.differentiable (by norm_num) t).hasDerivAt)).deriv
  have hre := trace1d_mode (fun t ↦ (c t).re) hcre ha hlam
  have him := trace1d_mode (fun t ↦ (c t).im) hcim ha hlam
  rw [hdre] at hre
  rw [hdim] at him
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp_rw [hnorm]
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  linarith

/-- **The collar trace estimate in Fourier variables**, `k = 1`:
`∑_n ⟨n⟩ |c_n(0)|² ≤ (1 + a⁻¹) ∑_n (⟨n⟩² ∫₀^a c_n² + ∫₀^a c_n'²)`, with `trace1d_mode` as the
`n`-th summand.

The `Summable` hypothesis is **not** removable.  Lean's `∑'` of an unsummable family is `0`, so
without it the statement is false: take `c₀ ≡ 1` and `c_n(t) = n t` for `n ≠ 0`; the left side is
`1`, the right-hand family is unsummable, so the right side evaluates to `0`.

This is the Fourier-coefficient form of the trace estimate `H¹(S¹ × [0,a]) → H^{1/2}(S¹)`, on
data whose right-hand side is finite.  The identification of these two sums with the intrinsic
Sobolev norms of the collar and of its boundary circle is *not* proved here. -/
theorem trace_collar_fourier {a : ℝ} (ha : 0 < a) (c : ℤ → ℝ → ℝ)
    (hc : ∀ n, ContDiff ℝ 1 (c n))
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, c n t ^ 2)
      + ∫ t in (0 : ℝ)..a, deriv (c n) t ^ 2) :
    ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * c n 0 ^ 2
      ≤ (1 + a⁻¹) * ∑' n : ℤ, ((1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, c n t ^ 2)
          + ∫ t in (0 : ℝ)..a, deriv (c n) t ^ 2) := by
  set F : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * c n 0 ^ 2 with hF
  set G : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, c n t ^ 2)
      + ∫ t in (0 : ℝ)..a, deriv (c n) t ^ 2 with hG
  have hbase : ∀ n : ℤ, (1 : ℝ) ≤ 1 + (n : ℝ) ^ 2 := fun n ↦ by nlinarith [sq_nonneg ((n : ℝ))]
  have hlam : ∀ n : ℤ, (1 : ℝ) ≤ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := fun n ↦
    Real.one_le_rpow (hbase n) (by norm_num)
  have hsq : ∀ n : ℤ, ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 = 1 + (n : ℝ) ^ 2 := by
    intro n
    rw [← Real.rpow_natCast ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by linarith [hbase n])]
    norm_num
  -- the termwise estimate
  have hterm : ∀ n : ℤ, F n ≤ (1 + a⁻¹) * G n := by
    intro n
    have h := trace1d_mode (c n) (hc n) ha (hlam n)
    rwa [hsq n] at h
  have hF0 : ∀ n : ℤ, 0 ≤ F n := fun n ↦ by
    rw [hF]
    exact mul_nonneg (Real.rpow_nonneg (by linarith [hbase n]) _) (sq_nonneg _)
  have hsumG : Summable fun n : ℤ ↦ (1 + a⁻¹) * G n := hsum.mul_left _
  have hsumF : Summable F := hsumG.of_nonneg_of_le hF0 hterm
  calc ∑' n : ℤ, F n ≤ ∑' n : ℤ, (1 + a⁻¹) * G n := hsumF.tsum_le_tsum hterm hsumG
    _ = (1 + a⁻¹) * ∑' n : ℤ, G n := tsum_mul_left

/-- The complex-coefficient counterpart of `trace_collar_fourier`.  Its norm-square terms are
the ones carried by the actual complex Fourier coefficients of the round circle.  As above, this
does not identify a curved surface collar with the flat model or turn the Fourier sums into the
paper's intrinsic Sobolev norms. -/
theorem trace_collar_fourier_complex {a : ℝ} (ha : 0 < a) (c : ℤ → ℝ → ℂ)
    (hc : ∀ n, ContDiff ℝ 1 (c n))
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖c n t‖ ^ 2)
      + ∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2) :
    ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖c n 0‖ ^ 2
      ≤ (1 + a⁻¹) * ∑' n : ℤ, ((1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖c n t‖ ^ 2)
          + ∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2) := by
  set F : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖c n 0‖ ^ 2 with hF
  set G : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖c n t‖ ^ 2)
      + ∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2 with hG
  have hbase : ∀ n : ℤ, (1 : ℝ) ≤ 1 + (n : ℝ) ^ 2 := fun n ↦ by nlinarith [sq_nonneg ((n : ℝ))]
  have hlam : ∀ n : ℤ, (1 : ℝ) ≤ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := fun n ↦
    Real.one_le_rpow (hbase n) (by norm_num)
  have hsq : ∀ n : ℤ, ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 = 1 + (n : ℝ) ^ 2 := by
    intro n
    rw [← Real.rpow_natCast ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by linarith [hbase n])]
    norm_num
  have hterm : ∀ n : ℤ, F n ≤ (1 + a⁻¹) * G n := by
    intro n
    have h := trace1d_mode_complex (c n) (hc n) ha (hlam n)
    rwa [hsq n] at h
  have hF0 : ∀ n : ℤ, 0 ≤ F n := fun n ↦ by
    rw [hF]
    exact mul_nonneg (Real.rpow_nonneg (by linarith [hbase n]) _) (sq_nonneg _)
  have hsumG : Summable fun n : ℤ ↦ (1 + a⁻¹) * G n := hsum.mul_left _
  have hsumF : Summable F := hsumG.of_nonneg_of_le hF0 hterm
  calc ∑' n : ℤ, F n ≤ ∑' n : ℤ, (1 + a⁻¹) * G n := hsumF.tsum_le_tsum hterm hsumG
    _ = (1 + a⁻¹) * ∑' n : ℤ, G n := tsum_mul_left

/-- The finite collar energy in the flat complex Fourier model also gives genuine summability of
the boundary `H^(1/2)` coefficient energy.  This extracts the finiteness fact implicit in the
trace estimate; it does not identify this coefficient space with an intrinsic trace space on a
curved boundary. -/
theorem summable_trace_collar_fourier_complex {a : ℝ} (ha : 0 < a) (c : ℤ → ℝ → ℂ)
    (hc : ∀ n, ContDiff ℝ 1 (c n))
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖c n t‖ ^ 2)
      + ∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖c n 0‖ ^ 2 := by
  set F : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖c n 0‖ ^ 2 with hF
  set G : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖c n t‖ ^ 2)
    + ∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2 with hG
  have hbase : ∀ n : ℤ, (1 : ℝ) ≤ 1 + (n : ℝ) ^ 2 := fun n ↦ by
    nlinarith [sq_nonneg ((n : ℝ))]
  have hlam : ∀ n : ℤ, (1 : ℝ) ≤ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := fun n ↦
    Real.one_le_rpow (hbase n) (by norm_num)
  have hsq : ∀ n : ℤ, ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 = 1 + (n : ℝ) ^ 2 := by
    intro n
    rw [← Real.rpow_natCast ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by linarith [hbase n])]
    norm_num
  have hterm : ∀ n : ℤ, F n ≤ (1 + a⁻¹) * G n := by
    intro n
    have h := trace1d_mode_complex (c n) (hc n) ha (hlam n)
    rwa [hsq n] at h
  have hF0 : ∀ n : ℤ, 0 ≤ F n := fun n ↦ by
    rw [hF]
    exact mul_nonneg (Real.rpow_nonneg (by linarith [hbase n]) _) (sq_nonneg _)
  have hsumG : Summable fun n : ℤ ↦ (1 + a⁻¹) * G n := hsum.mul_left _
  exact hsumG.of_nonneg_of_le hF0 hterm

/-- The flat Fourier-model conormal trace estimate.  Applying the collar trace theorem to the
longitudinal derivative gives the boundary `H^(1/2)` bound from the explicit modewise `H²`
energy, with both first and second longitudinal derivative terms retained in the summability
hypothesis.  This is not a conormal trace on the curved boundary of `Sigma`: no collar transfer,
metric coefficient, or intrinsic Sobolev identification is asserted. -/
theorem conormal_trace_collar_fourier_complex {a : ℝ} (ha : 0 < a) (c : ℤ → ℝ → ℂ)
    (hc : ∀ n, ContDiff ℝ 2 (c n))
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) *
      (∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2)
        + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c n)) t‖ ^ 2) :
    ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖deriv (c n) 0‖ ^ 2
      ≤ (1 + a⁻¹) * ∑' n : ℤ, ((1 + (n : ℝ) ^ 2) *
        (∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2)
          + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c n)) t‖ ^ 2) := by
  apply trace_collar_fourier_complex ha (fun n ↦ deriv (c n)) ?_ hsum
  intro n
  simpa using (hc n).deriv'

/-- The flat complex collar conormal hypotheses also yield summability of the boundary
`H^(1/2)` coefficient energy of `∂ₜc`.  This is still a Fourier-model finiteness theorem, not a
geometric conormal trace. -/
theorem summable_conormal_trace_collar_fourier_complex {a : ℝ} (ha : 0 < a) (c : ℤ → ℝ → ℂ)
    (hc : ∀ n, ContDiff ℝ 2 (c n))
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) *
      (∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2)
        + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c n)) t‖ ^ 2) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖deriv (c n) 0‖ ^ 2 := by
  apply summable_trace_collar_fourier_complex ha (fun n ↦ deriv (c n)) ?_ hsum
  intro n
  simpa using (hc n).deriv'

/-- On the flat collar `[0,a] × S¹`, whose interior points toward increasing `t`, the outward
conormal at the boundary `t = 0` is `-∂ₜ`.  This is a definition for the flat model only and
does not identify any conormal on the paper surface. -/
def flatOutwardConormal (c : ℤ → ℝ → ℂ) (n : ℤ) : ℂ := -deriv (c n) 0

/-- The flat Fourier conormal estimate with the actual outward sign at `t = 0`.  Negating the
longitudinal derivative changes no squared boundary norm, so this is the oriented version of the
proved model estimate; it does not transfer that orientation to the curved boundary of `Σ`. -/
theorem outward_conormal_trace_collar_fourier_complex {a : ℝ} (ha : 0 < a) (c : ℤ → ℝ → ℂ)
    (hc : ∀ n, ContDiff ℝ 2 (c n))
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) *
      (∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2)
        + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c n)) t‖ ^ 2) :
    ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖flatOutwardConormal c n‖ ^ 2
      ≤ (1 + a⁻¹) * ∑' n : ℤ, ((1 + (n : ℝ) ^ 2) *
        (∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2)
          + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c n)) t‖ ^ 2) := by
  simpa [flatOutwardConormal] using conormal_trace_collar_fourier_complex ha c hc hsum

/-- The oriented flat outward conormal has the same summable `H^(1/2)` coefficient energy as
`∂ₜc`, since the model orientation contributes only a sign. -/
theorem summable_outward_conormal_trace_collar_fourier_complex {a : ℝ} (ha : 0 < a)
    (c : ℤ → ℝ → ℂ) (hc : ∀ n, ContDiff ℝ 2 (c n))
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) *
      (∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2)
        + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c n)) t‖ ^ 2) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
      ‖flatOutwardConormal c n‖ ^ 2 := by
  simpa [flatOutwardConormal] using summable_conormal_trace_collar_fourier_complex ha c hc hsum

/-- The flat complex Fourier conormal estimate assembles over an explicit finite family of round
collars.  It is only the finite sum of the already proved longitudinal-derivative estimates; it
does not identify a geometric boundary, its outward conormal, or a curved collar with this model. -/
theorem conormal_trace_collar_fourier_complex_finset {κ : Type*} {a : ℝ} (ha : 0 < a)
    (s : Finset κ) (c : κ → ℤ → ℝ → ℂ)
    (hc : ∀ k n, ContDiff ℝ 2 (c k n))
    (hsum : ∀ k, Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) *
      (∫ t in (0 : ℝ)..a, ‖deriv (c k n) t‖ ^ 2)
        + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c k n)) t‖ ^ 2) :
    (∑ k ∈ s, (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
      ‖deriv (c k n) 0‖ ^ 2))
      ≤ (1 + a⁻¹) * ∑ k ∈ s, (∑' n : ℤ, ((1 + (n : ℝ) ^ 2) *
        (∫ t in (0 : ℝ)..a, ‖deriv (c k n) t‖ ^ 2)
          + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c k n)) t‖ ^ 2)) := by
  calc
    (∑ k ∈ s, (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
      ‖deriv (c k n) 0‖ ^ 2))
        ≤ ∑ k ∈ s, (1 + a⁻¹) * (∑' n : ℤ, ((1 + (n : ℝ) ^ 2) *
          (∫ t in (0 : ℝ)..a, ‖deriv (c k n) t‖ ^ 2)
            + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c k n)) t‖ ^ 2)) := by
          gcongr with k hk
          exact conormal_trace_collar_fourier_complex ha (c k) (hc k) (hsum k)
    _ = (1 + a⁻¹) * ∑ k ∈ s, (∑' n : ℤ, ((1 + (n : ℝ) ^ 2) *
        (∫ t in (0 : ℝ)..a, ‖deriv (c k n) t‖ ^ 2)
          + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c k n)) t‖ ^ 2)) := by
      rw [Finset.mul_sum]

/-- The oriented flat outward-conormal estimate over an explicit finite family of collars.
Each component has the model orientation `-∂ₜ` at its `t = 0` boundary; this is not a
geometric boundary-component identification for `Σ`. -/
theorem outward_conormal_trace_collar_fourier_complex_finset {κ : Type*} {a : ℝ} (ha : 0 < a)
    (s : Finset κ) (c : κ → ℤ → ℝ → ℂ)
    (hc : ∀ k n, ContDiff ℝ 2 (c k n))
    (hsum : ∀ k, Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) *
      (∫ t in (0 : ℝ)..a, ‖deriv (c k n) t‖ ^ 2)
        + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c k n)) t‖ ^ 2) :
    (∑ k ∈ s, (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
      ‖flatOutwardConormal (c k) n‖ ^ 2))
      ≤ (1 + a⁻¹) * ∑ k ∈ s, (∑' n : ℤ, ((1 + (n : ℝ) ^ 2) *
        (∫ t in (0 : ℝ)..a, ‖deriv (c k n) t‖ ^ 2)
          + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c k n)) t‖ ^ 2)) := by
  calc
    (∑ k ∈ s, (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
      ‖flatOutwardConormal (c k) n‖ ^ 2))
        ≤ ∑ k ∈ s, (1 + a⁻¹) * (∑' n : ℤ, ((1 + (n : ℝ) ^ 2) *
          (∫ t in (0 : ℝ)..a, ‖deriv (c k n) t‖ ^ 2)
            + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c k n)) t‖ ^ 2)) := by
          gcongr with k hk
          exact outward_conormal_trace_collar_fourier_complex ha (c k) (hc k) (hsum k)
    _ = (1 + a⁻¹) * ∑ k ∈ s, (∑' n : ℤ, ((1 + (n : ℝ) ^ 2) *
        (∫ t in (0 : ℝ)..a, ‖deriv (c k n) t‖ ^ 2)
          + ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c k n)) t‖ ^ 2)) := by
      rw [Finset.mul_sum]

/-- The flat complex Fourier collar trace estimate assembles over a finite family of disjoint
round components.  The result is still only the direct finite sum of flat collars: it neither
identifies a geometric boundary with these components nor supplies a collar partition on `Σ`. -/
theorem trace_collar_fourier_complex_finset {κ : Type*} {a : ℝ} (ha : 0 < a)
    (s : Finset κ) (c : κ → ℤ → ℝ → ℂ)
    (hc : ∀ k n, ContDiff ℝ 1 (c k n))
    (hsum : ∀ k, Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) *
      (∫ t in (0 : ℝ)..a, ‖c k n t‖ ^ 2) + ∫ t in (0 : ℝ)..a, ‖deriv (c k n) t‖ ^ 2) :
    (∑ k ∈ s, (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖c k n 0‖ ^ 2))
      ≤ (1 + a⁻¹) * ∑ k ∈ s, (∑' n : ℤ,
        ((1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖c k n t‖ ^ 2)
          + ∫ t in (0 : ℝ)..a, ‖deriv (c k n) t‖ ^ 2)) := by
  calc
    (∑ k ∈ s, (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖c k n 0‖ ^ 2))
        ≤ ∑ k ∈ s, (1 + a⁻¹) * (∑' n : ℤ,
          ((1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖c k n t‖ ^ 2)
            + ∫ t in (0 : ℝ)..a, ‖deriv (c k n) t‖ ^ 2)) := by
      gcongr with k hk
      exact trace_collar_fourier_complex ha (c k) (hc k) (hsum k)
    _ = (1 + a⁻¹) * ∑ k ∈ s, (∑' n : ℤ,
          ((1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖c k n t‖ ^ 2)
            + ∫ t in (0 : ℝ)..a, ‖deriv (c k n) t‖ ^ 2)) := by
      rw [Finset.mul_sum]

/-! ## 6. The honest interface: what the paper supplies about the compact collar

Everything the paper uses about `∂Σ` between Definition 4.9 and Theorem 6.1 is carried by the
fields below.  This structure **proves nothing about `Σ`**: each field is a *hypothesis*, quoting
a theorem of the paper, and the point of the structure is that the two consumers below are then
genuine proofs.  Supplying an instance of `CollarTrace` for the paper's `Σ` is precisely the work
this file does not do. -/

section Interface

variable (W2 B32 B12 Lb Lint : Type*)
  [NormedAddCommGroup W2] [InnerProductSpace ℝ W2]
  [NormedAddCommGroup B32] [InnerProductSpace ℝ B32]
  [NormedAddCommGroup B12] [InnerProductSpace ℝ B12]
  [NormedAddCommGroup Lb] [InnerProductSpace ℝ Lb]
  [NormedAddCommGroup Lint] [InnerProductSpace ℝ Lint]

/-- The compact-collar trace package of the paper (:504--514, :1471--1495), as a bundle of
hypotheses.  In the intended reading `W2 = W^{2,2}_δ(Σ)`, `B32 = H^{3/2}(∂Σ)`,
`B12 = H^{1/2}(∂Σ)`, `Lb = L²(∂Σ)`, `Lint = W^{0,2}_{δ+2}(Σ)` — but nothing forces that reading,
and no field is proved here. -/
structure CollarTrace where
  /-- Dirichlet trace, bounded `H² → H^{3/2}` on the compact collar (paper :505). -/
  tr : W2 →L[ℝ] B32
  /-- conormal trace, bounded `H² → H^{1/2}` on the compact collar (paper :505). -/
  cn : W2 →L[ℝ] B12
  /-- the boundary scale `H^{3/2}(∂Σ)` sits continuously in `L²(∂Σ)`. -/
  i32 : B32 →L[ℝ] Lb
  /-- the boundary scale `H^{1/2}(∂Σ)` sits continuously in `L²(∂Σ)`. -/
  i12 : B12 →L[ℝ] Lb
  /-- the Laplace–Beltrami operator on the weighted scale, `W^{2,2}_δ → W^{0,2}_{δ+2}`. -/
  lap : W2 →L[ℝ] Lint
  /-- the interior duality pairing slot `W^{2,2}_δ → W^{0,2}_{δ+2}`. -/
  pair : W2 →L[ℝ] Lint
  /-- The signed cut contribution in the displayed `green` convention below.  This field is
  deliberately not identified with the paper's `ω` until the orientations and Laplacian sign in a
  geometric collar transfer have been matched. -/
  flux : W2 → W2 → ℝ
  /-- **Green's second identity on the exhaustion, with the flux at infinity** (paper
  :1471--1495). -/
  green : ∀ u v : W2,
    ⟪lap u, pair v⟫ - ⟪pair u, lap v⟫
      = (⟪i32 (tr u), i12 (cn v)⟫ - ⟪i12 (cn u), i32 (tr v)⟫) + flux u v
  /-- the coordinate-Lagrangian normalised extensions (Def. 4.16). -/
  lagr : Submodule ℝ W2
  /-- **Isotropy of the Lagrangian** — Proposition 6.1, the whole reason `S` is symmetric. -/
  flux_zero : ∀ u ∈ lagr, ∀ v ∈ lagr, flux u v = 0

variable {W2 B32 B12 Lb Lint}

/-- `L_V(u) = -⟪x, ∂_ν u + u⟫_{∂Σ}` (paper :505--508) as a bounded functional on `W^{2,2}_δ`.

This is *derived* from the fields: boundedness of `L_V` needs nothing beyond boundedness of the
two collar traces, which is exactly the paper's own one-line argument.  It is a definition on the
interface, so it says nothing about `Σ` until an instance of `CollarTrace` is supplied. -/
def LV (C : CollarTrace W2 B32 B12 Lb Lint) (x : Lb) : W2 →L[ℝ] ℝ :=
  -(innerSL ℝ x).comp (C.i12.comp C.cn + C.i32.comp C.tr)

@[simp] theorem LV_apply (C : CollarTrace W2 B32 B12 Lb Lint) (x : Lb) (u : W2) :
    LV C x u = -⟪x, C.i12 (C.cn u) + C.i32 (C.tr u)⟫ := rfl

/-- The normalization functional has the explicit operator-norm bound obtained from the two
bounded collar maps.  This is the abstract boundedness reduction only: it does not construct the
paper's geometric trace or conormal operators. -/
theorem norm_LV_le (C : CollarTrace W2 B32 B12 Lb Lint) (x : Lb) :
    ‖LV C x‖ ≤ ‖x‖ *
      (‖C.i12‖ * ‖C.cn‖ + ‖C.i32‖ * ‖C.tr‖) := by
  have hsum : ‖C.i12.comp C.cn + C.i32.comp C.tr‖ ≤
      ‖C.i12‖ * ‖C.cn‖ + ‖C.i32‖ * ‖C.tr‖ := by
    calc
      ‖C.i12.comp C.cn + C.i32.comp C.tr‖ ≤
          ‖C.i12.comp C.cn‖ + ‖C.i32.comp C.tr‖ :=
        ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ ‖C.i12‖ * ‖C.cn‖ + ‖C.i32‖ * ‖C.tr‖ := by
        gcongr
        · exact ContinuousLinearMap.opNorm_comp_le _ _
        · exact ContinuousLinearMap.opNorm_comp_le _ _
  unfold LV
  rw [norm_neg]
  calc
    ‖(innerSL ℝ x).comp (C.i12.comp C.cn + C.i32.comp C.tr)‖ ≤
        ‖innerSL ℝ x‖ * ‖C.i12.comp C.cn + C.i32.comp C.tr‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖x‖ * (‖C.i12‖ * ‖C.cn‖ + ‖C.i32‖ * ‖C.tr‖) := by
      rw [innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)

/-- **Derived from the fields.**  On the Lagrangian, and for harmonic elements, the
Dirichlet-to-Neumann form is symmetric — the paper's Proposition 6.1.  The proof is Green's
identity (field `green`) with both Laplacians zero and the flux killed by `flux_zero`. -/
theorem dtn_symmetric (C : CollarTrace W2 B32 B12 Lb Lint)
    {u v : W2} (hu : u ∈ C.lagr) (hv : v ∈ C.lagr)
    (hlu : C.lap u = 0) (hlv : C.lap v = 0) :
    ⟪C.i12 (C.cn u), C.i32 (C.tr v)⟫ = ⟪C.i32 (C.tr u), C.i12 (C.cn v)⟫ := by
  have h := C.green u v
  rw [hlu, hlv, C.flux_zero u hu v hv] at h
  simp only [inner_zero_left, inner_zero_right, sub_zero, add_zero] at h
  linarith [h]

end Interface

end SteklovLean.BoundaryCircle

section AxiomCheck
/-- info: 'SteklovLean.BoundaryCircle.japDensity_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.japDensity_zero
/-- info: 'SteklovLean.BoundaryCircle.hsMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.hsMeasure
/-- info: 'SteklovLean.BoundaryCircle.Hs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.Hs
/-- info: 'SteklovLean.BoundaryCircle.memLp_two_hsMeasure_of_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.memLp_two_hsMeasure_of_summable
/-- info: 'SteklovLean.BoundaryCircle.hsMeasure_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.hsMeasure_zero
/-- info: 'SteklovLean.BoundaryCircle.hsMeasure_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.hsMeasure_mono
/-- info: 'SteklovLean.BoundaryCircle.hsNormedAddCommGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.hsNormedAddCommGroup
/-- info: 'SteklovLean.BoundaryCircle.hsInnerProductSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.hsInnerProductSpace
/-- info: 'SteklovLean.BoundaryCircle.hsCompleteSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.hsCompleteSpace
/-- info: 'SteklovLean.BoundaryCircle.japInv_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.japInv_le_one
/-- info: 'SteklovLean.BoundaryCircle.tendsto_japInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.tendsto_japInv
/-- info: 'SteklovLean.BoundaryCircle.rellich_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.rellich_circle
/-- info: 'SteklovLean.BoundaryCircle.tendsto_japInv_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.tendsto_japInv_component
/-- info: 'SteklovLean.BoundaryCircle.rellich_circle_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.rellich_circle_finset
/-- info: 'SteklovLean.BoundaryCircle.green_periodic_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.green_periodic_collar
/-- info: 'SteklovLean.BoundaryCircle.flatOutwardLowerFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.flatOutwardLowerFlux
/-- info: 'SteklovLean.BoundaryCircle.flatOutwardUpperFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.flatOutwardUpperFlux
/-- info: 'SteklovLean.BoundaryCircle.green_periodic_collar_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.green_periodic_collar_outward
/-- info: 'SteklovLean.BoundaryCircle.trace1d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.trace1d
/-- info: 'SteklovLean.BoundaryCircle.trace_mode_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.trace_mode_algebra
/-- info: 'SteklovLean.BoundaryCircle.trace1d_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.trace1d_mode
/-- info: 'SteklovLean.BoundaryCircle.trace1d_mode_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.trace1d_mode_complex
/-- info: 'SteklovLean.BoundaryCircle.trace_collar_fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.trace_collar_fourier
/-- info: 'SteklovLean.BoundaryCircle.trace_collar_fourier_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.trace_collar_fourier_complex
/-- info: 'SteklovLean.BoundaryCircle.summable_trace_collar_fourier_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.summable_trace_collar_fourier_complex
/-- info: 'SteklovLean.BoundaryCircle.conormal_trace_collar_fourier_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conormal_trace_collar_fourier_complex
/-- info: 'SteklovLean.BoundaryCircle.summable_conormal_trace_collar_fourier_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.summable_conormal_trace_collar_fourier_complex
/-- info: 'SteklovLean.BoundaryCircle.flatOutwardConormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.flatOutwardConormal
/-- info: 'SteklovLean.BoundaryCircle.outward_conormal_trace_collar_fourier_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.outward_conormal_trace_collar_fourier_complex
/-- info: 'SteklovLean.BoundaryCircle.summable_outward_conormal_trace_collar_fourier_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.summable_outward_conormal_trace_collar_fourier_complex
/-- info: 'SteklovLean.BoundaryCircle.conormal_trace_collar_fourier_complex_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conormal_trace_collar_fourier_complex_finset
/-- info: 'SteklovLean.BoundaryCircle.outward_conormal_trace_collar_fourier_complex_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.outward_conormal_trace_collar_fourier_complex_finset
/-- info: 'SteklovLean.BoundaryCircle.trace_collar_fourier_complex_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.trace_collar_fourier_complex_finset
/-- info: 'SteklovLean.BoundaryCircle.CollarTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.CollarTrace
/-- info: 'SteklovLean.BoundaryCircle.LV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.LV
/-- info: 'SteklovLean.BoundaryCircle.LV_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.LV_apply
/-- info: 'SteklovLean.BoundaryCircle.norm_LV_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.norm_LV_le
/-- info: 'SteklovLean.BoundaryCircle.dtn_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.dtn_symmetric
end AxiomCheck
