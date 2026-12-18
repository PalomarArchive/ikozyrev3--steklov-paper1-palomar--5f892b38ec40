module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.RiemannianVolume
public import SteklovLean.WeightedLp
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# The weighted `L²` space `W^{0,2}_δ` of a Riemannian manifold

This file builds the `k = 0` member of the weighted Sobolev scale used in the study of the
Steklov spectrum of exterior free-boundary minimal surfaces,

```
  ‖f‖²_{W^{k,2}_δ}  =  Σ_{j=0}^{k}  ∫_M |∇^j f|² ρ^{2δ + 2j} dV_g ,
```

for `k = 0`, where `ρ` is a positive weight (in the application `ρ = cosh(v/c)` on the
catenoidal ends) and `δ ∈ ℝ`.  Note that the weight exponent RISES with the derivative order —
this is the dissertation's convention, and it is what makes every term of the norm impose the
SAME admissibility threshold `α < -δ-1` on a mode `r^α`.  This file handles the single term
`j = 0`, i.e. the exponent `2δ`, but the weight `weightPow` is defined for an ARBITRARY real
exponent, so that the exponents `2δ + 2j` of the higher terms are already available.

## What is proved

*The Riemannian measure, named.*  `SteklovLean.RiemannianVolume` proves only an `ExistsUnique`.
* `riemannianMeasure` — the measure it produces, as a `def`, so that no downstream user has to
  touch `Classical.choose`;
* `riemannianMeasure_restrict` — its defining chart property;
* `eq_riemannianMeasure` — uniqueness, in the usable form `ν = riemannianMeasure …`;
* `riemannianMeasure_apply` — the coordinate integral `ν s = ∫⁻ √det g dμ` over the chart image,
  transported to the *named* measure through uniqueness.

*The weight.*
* `weightPow rho s = (ENNReal.ofReal ∘ rho) ^ s`, for arbitrary real `s`, with
  `weightPow_eq_ofReal`, `weightPow_pos`, `weightPow_ne_top` (all on the locus `0 < ρ`) and
  `measurable_weightPow`;
* `rpow_le_of_comparable` / `weightPow_le_smul` — comparable positive weights stay comparable
  after raising to *any* real power, positive or negative.

*The space.*
* `weightedMeasureOf ν rho δ = ν.withDensity (weightPow rho (2δ))`, `WeightedMemLp`, `WeightedL2`;
* `eLpNorm_weighted_sq` — **the definition computes the intended norm**: the Mathlib
  `L²`-seminorm of the weighted measure squared is literally `∫⁻ |f|² ρ^{2δ} dν`;
* `instCompleteSpaceWeightedL2`, `instInnerProductSpaceWeightedL2` — the weighted `L²` space is a
  Hilbert space (free from Mathlib's `Lp`: no σ-finiteness or regularity of `ν` is required);
* `WeightedMemLp.mono_delta` — where `ρ ≥ 1`, `W^{0,2}_{δ'} ⊆ W^{0,2}_δ` for `δ ≤ δ'`;
* `weightedMemLp_congr_of_le_smul` and `weightedMemLp_congr_of_comparable` — **comparable
  weights define the same space**, which is what licenses "a different admissible cutoff gives
  the same space" (membership; the quantitative norm bound is separate);
* `weightedMeasure`, `MemW02`, `W02` — the same objects on a Riemannian manifold, with the
  Riemannian measure as base.

*Non-vacuity* (namespace `REFW`), on `M = Set.Icc (0:ℝ) 1` modelled on `EuclideanHalfSpace 1`
with the package's hand-built flat metric `REF.gStd` — a manifold with corners whose atlas has
TWO PROVABLY DISTINCT charts (`SteklovLean.charts_ne`), so the chart-change hypotheses are
genuinely exercised:
* `volRef_chart`, `volRef_univ_lt_top`, `volRef_univ_pos` — the named Riemannian measure of
  `Icc 0 1` has finite and strictly positive total mass (so the `Classical.choose` is not the
  zero measure and not identically `⊤`);
* with the concrete non-constant weight `ρ(x) = 1 + x`: `wmRef_univ_lt_top`, `wmRef_univ_pos`,
  `const_memW02` (the constants lie in `W^{0,2}_δ` for every `δ`), `eLpNorm_one_ne_zero` (and the
  constant `1` is a NONZERO element, so the space is not complete merely by being trivial),
  `eLpNorm_wmRef_sq` (the norm is the intended integral), `memW02_congr` (comparability applied:
  `1 + x` and `1` give the same space), and `completeSpace_W02Ref`.

## What is assumed

Exactly the hypotheses of `SteklovLean.RiemannianVolume`'s `section Volume`: `M` is a
second-countable `C¹` manifold with corners modelled on `(E, H)` with `E` finite-dimensional,
carrying a continuous Riemannian metric on its tangent bundle (`RiemannianBundle` +
`IsContinuousRiemannianBundle` as hypotheses, since Mathlib has no metric-existence theorem),
together with a Haar measure `μ` on `E` and a basis `b` of `E`, which fix the normalisation of
the volume.  Positivity of `ρ` is carried explicitly in the API (`weightPow_pos`,
`weightPow_ne_top`, and the `0 < ρ` hypotheses of the comparability lemmas) — it is NOT enforced
by the types: at a negative exponent `ENNReal.ofReal (ρ x) ^ s` silently evaluates to `⊤` where
`ρ x ≤ 0`.

## What is MISSING

This file is the `k = 0` layer only.  The terms `j ≥ 1` of `‖f‖_{W^{k,2}_δ}` are NOT here and
cannot presently be written down in Mathlib:

* `∇f` for a real function is available (`mvfderiv`, notation `d% f`), but there is **no
  Levi-Civita connection** in Mathlib — `CovariantDerivative` exists together with
  `IsMetricCompatible` and `torsion`, i.e. the defining *properties*, but no construction and no
  existence theorem.  A connection must therefore be carried as a hypothesis, exactly like the
  metric.
* There is **no induced connection on a Hom bundle** (an explicit TODO in
  `Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Metric.lean`), no cotangent bundle
  as a named object, and no tensor product of vector bundles.  Consequently `∇^j f` for `j ≥ 2`
  does not exist as a term.
* There is **no lemma giving measurability or continuity of `x ↦ ‖σ x‖`** for a section `σ` of a
  Riemannian bundle; only `Continuous.inner_bundle` exists, from which it must be derived.

So the integrand `|∇^j f|²` of the higher terms is not yet definable, and nothing in this file
should be read as formalising the full scale `W^{k,2}_δ` for `k ≥ 1`.  Mathlib also has no
Sobolev space on a manifold of any kind (`TemperedDistribution.MemSobolev` is a Bessel-potential
space of tempered distributions on a finite-dimensional inner product space), no weak derivative,
no trace theorem and no Sobolev embedding.

Also not proved here: separability of `W^{0,2}_δ`, density of compactly supported functions, and
any relation between `riemannianMeasure` and Lebesgue measure beyond the two-sided mass bound of
the `Icc 0 1` witness.
-/

open scoped Manifold Topology Bundle ENNReal
open Bundle Set MeasureTheory

namespace SteklovLean

section Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def riemannianMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) : Measure M :=
  (existsUnique_riemannianMeasure (M := M) I μ b).choose

theorem riemannianMeasure_restrict (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (x : M) :
    (riemannianMeasure (M := M) I μ b).restrict (chartAt H x).source
      = (Measure.map (extChartAt I x).symm
          ((μ.withDensity (riemannianChartDensity I b x)).restrict
            (extChartAt I x).target)).restrict (chartAt H x).source :=
  (existsUnique_riemannianMeasure (M := M) I μ b).choose_spec.1 x

theorem eq_riemannianMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (ν : Measure M)
    (hν : ∀ x : M, ν.restrict (chartAt H x).source
      = (Measure.map (extChartAt I x).symm
          ((μ.withDensity (riemannianChartDensity I b x)).restrict
            (extChartAt I x).target)).restrict (chartAt H x).source) :
    ν = riemannianMeasure (M := M) I μ b :=
  (existsUnique_riemannianMeasure (M := M) I μ b).choose_spec.2 ν hν

theorem riemannianMeasure_apply (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (x : M) {s : Set M} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt H x).source) :
    riemannianMeasure (M := M) I μ b s
      = ∫⁻ y in extChartAt I x '' s, riemannianChartDensity I b x y ∂μ := by
  obtain ⟨ν, hrestr, happly⟩ := exists_riemannianMeasure_apply (M := M) I μ b
  have hν : ν = riemannianMeasure (M := M) I μ b := by
    refine eq_riemannianMeasure I μ b ν ?_
    intro y
    rw [hrestr y, chartPullback_eq]
  rw [← hν]
  exact happly x s hs hsub

end Volume

/-! ## The weight `ρ ^ s` -/

section Weight

variable {α : Type*}

/-- The `ℝ≥0∞`-valued weight `ρ ^ s`, defined for an arbitrary real exponent `s`
(in the application `s = 2δ + 2j`; for the working weights `δ < 0` this is negative at the low
derivative orders, and it RISES by `2` with each derivative). -/
noncomputable def weightPow (rho : α → ℝ) (s : ℝ) : α → ℝ≥0∞ :=
  fun x ↦ (ENNReal.ofReal (rho x)) ^ s

theorem weightPow_apply (rho : α → ℝ) (s : ℝ) (x : α) :
    weightPow rho s x = (ENNReal.ofReal (rho x)) ^ s := rfl

/-- On the positive locus the `ℝ≥0∞` reading and the real reading of `ρ ^ s` agree. -/
theorem weightPow_eq_ofReal {rho : α → ℝ} (s : ℝ) {x : α} (hx : 0 < rho x) :
    weightPow rho s x = ENNReal.ofReal (rho x ^ s) := by
  rw [weightPow_apply, ENNReal.ofReal_rpow_of_pos hx]

theorem weightPow_pos {rho : α → ℝ} (s : ℝ) {x : α} (hx : 0 < rho x) :
    0 < weightPow rho s x := by
  rw [weightPow_eq_ofReal s hx]
  exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hx s)

theorem weightPow_ne_top {rho : α → ℝ} (s : ℝ) {x : α} (hx : 0 < rho x) :
    weightPow rho s x ≠ ⊤ := by
  rw [weightPow_eq_ofReal s hx]
  exact ENNReal.ofReal_ne_top

theorem measurable_weightPow [MeasurableSpace α] {rho : α → ℝ} (h : Measurable rho) (s : ℝ) :
    Measurable (weightPow rho s) :=
  (ENNReal.continuous_rpow_const (y := s)).measurable.comp h.ennreal_ofReal

/-- Monotonicity of the weight in the exponent, on the region where `ρ ≥ 1`. -/
theorem weightPow_mono_exponent {rho : α → ℝ} {s t : ℝ} (hst : s ≤ t) {x : α}
    (hx : 1 ≤ rho x) : weightPow rho s x ≤ weightPow rho t x :=
  ENNReal.rpow_le_rpow_of_exponent_le (by
    simpa using ENNReal.ofReal_le_ofReal hx) hst

/-- The real-number heart of the comparability estimate: if `a` and `a'` are positive and
comparable with constant `K ≥ 1`, then `a ^ s ≤ K ^ |s| * a' ^ s` **for every real `s`**,
positive or negative. -/
theorem rpow_le_of_comparable {K a a' s : ℝ} (hK : 1 ≤ K) (ha : 0 < a) (ha' : 0 < a')
    (h : a ≤ K * a') (h' : a' ≤ K * a) : a ^ s ≤ K ^ |s| * a' ^ s := by
  have hK0 : (0:ℝ) < K := lt_of_lt_of_le zero_lt_one hK
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    calc a ^ s ≤ (K * a') ^ s := Real.rpow_le_rpow ha.le h hs
      _ = K ^ s * a' ^ s := Real.mul_rpow hK0.le ha'.le
  · rw [abs_of_neg hs]
    have hdiv : a' / K ≤ a := by
      rw [div_le_iff₀ hK0, mul_comm]; exact h'
    calc a ^ s ≤ (a' / K) ^ s :=
          Real.rpow_le_rpow_of_nonpos (div_pos ha' hK0) hdiv hs.le
      _ = a' ^ s / K ^ s := Real.div_rpow ha'.le hK0.le s
      _ = K ^ (-s) * a' ^ s := by
          rw [Real.rpow_neg hK0.le, div_eq_mul_inv, mul_comm]

/-- Comparable positive weights, at any exponent: the `ℝ≥0∞` form of `rpow_le_of_comparable`. -/
theorem weightPow_le_smul {rho rho' : α → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hpos : ∀ x, 0 < rho x) (hpos' : ∀ x, 0 < rho' x)
    (h : ∀ x, rho x ≤ K * rho' x) (h' : ∀ x, rho' x ≤ K * rho x) (s : ℝ) :
    weightPow rho s ≤ (ENNReal.ofReal (K ^ |s|)) • weightPow rho' s := by
  intro x
  have hK0 : (0:ℝ) < K := lt_of_lt_of_le zero_lt_one hK
  rw [weightPow_eq_ofReal s (hpos x), Pi.smul_apply, smul_eq_mul,
    weightPow_eq_ofReal s (hpos' x), ← ENNReal.ofReal_mul (Real.rpow_nonneg hK0.le _)]
  exact ENNReal.ofReal_le_ofReal
    (rpow_le_of_comparable hK (hpos x) (hpos' x) (h x) (h' x))

end Weight

/-! ## The weighted `L²` space `W^{0,2}_δ` -/

section WeightedL2

variable {α : Type*} [MeasurableSpace α]

/-- The measure `ρ^{2δ} dν`.  This is the `k = 0` member of the weighted Sobolev scale:
`‖f‖²_{W^{0,2}_δ} = ∫ |f|² ρ^{2δ} dν`. -/
noncomputable def weightedMeasureOf (ν : Measure α) (rho : α → ℝ) (δ : ℝ) : Measure α :=
  ν.withDensity (weightPow rho (2 * δ))

/-- Membership in `W^{0,2}_δ`. -/
def WeightedMemLp (ν : Measure α) (rho : α → ℝ) (δ : ℝ) (f : α → ℝ) : Prop :=
  MemLp f 2 (weightedMeasureOf ν rho δ)

/-- The weighted `L²` space itself, as a Mathlib `Lp` space. -/
noncomputable def WeightedL2 (ν : Measure α) (rho : α → ℝ) (δ : ℝ) : Type _ :=
  Lp ℝ 2 (weightedMeasureOf ν rho δ)

noncomputable instance instNormedAddCommGroupWeightedL2 (ν : Measure α) (rho : α → ℝ) (δ : ℝ) :
    NormedAddCommGroup (WeightedL2 ν rho δ) :=
  inferInstanceAs (NormedAddCommGroup (Lp ℝ 2 (weightedMeasureOf ν rho δ)))

/-- **Completeness.**  Free from Mathlib: no σ-finiteness, no regularity of `ν`, no
positivity of `ρ` is needed. -/
instance instCompleteSpaceWeightedL2 (ν : Measure α) (rho : α → ℝ) (δ : ℝ) :
    CompleteSpace (WeightedL2 ν rho δ) :=
  inferInstanceAs (CompleteSpace (Lp ℝ 2 (weightedMeasureOf ν rho δ)))

/-- **The weighted `L²` space is a Hilbert space.** -/
noncomputable instance instInnerProductSpaceWeightedL2 (ν : Measure α) (rho : α → ℝ) (δ : ℝ) :
    InnerProductSpace ℝ (WeightedL2 ν rho δ) :=
  inferInstanceAs (InnerProductSpace ℝ (Lp ℝ 2 (weightedMeasureOf ν rho δ)))

/-- **The definition computes the dissertation's norm.**  The Mathlib `L²`-seminorm of the
weighted measure is literally `(∫ |f|² ρ^{2δ} dν)^{1/2}`, i.e. its square is the weighted
integral.  This is what licenses writing `‖·‖_{W^{0,2}_δ}` as an `Lp` norm. -/
theorem eLpNorm_weighted_sq {ν : Measure α} {f : α → ℝ} (hf : Measurable f)
    {rho : α → ℝ} (hrho : Measurable rho) (δ : ℝ) :
    (eLpNorm f 2 (weightedMeasureOf ν rho δ)) ^ (2:ℝ)
      = ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) * weightPow rho (2 * δ) x ∂ν := by
  have hg : Measurable fun x ↦ ‖f x‖ₑ ^ (2:ℝ) :=
    (ENNReal.continuous_rpow_const (y := (2:ℝ))).measurable.comp hf.enorm
  rw [weightedMeasureOf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul, show (1:ℝ) / 2 * 2 = 1 from by norm_num, ENNReal.rpow_one,
    lintegral_withDensity_eq_lintegral_mul ν (measurable_weightPow hrho (2 * δ)) hg]
  exact lintegral_congr fun x ↦ mul_comm _ _

/-- **Monotonicity in `δ`.**  Where the weight is `≥ 1` (the situation on the ends, where
`ρ = cosh(v/c) ≥ 1`), a larger `δ` gives a smaller space: `W^{0,2}_{δ'} ⊆ W^{0,2}_δ`
for `δ ≤ δ'`. -/
theorem WeightedMemLp.mono_delta {ν : Measure α} {rho : α → ℝ} {δ δ' : ℝ} (hδ : δ ≤ δ')
    (h1 : ∀ᵐ x ∂ν, 1 ≤ rho x) {f : α → ℝ} (hf : WeightedMemLp ν rho δ' f) :
    WeightedMemLp ν rho δ f :=
  MemLp.mono_withDensity (by
    filter_upwards [h1] with x hx
    exact weightPow_mono_exponent (by linarith) hx) hf

/-- **Comparable weights define the same space** — the general form. -/
theorem weightedMemLp_congr_of_le_smul {ν : Measure α} {rho rho' : α → ℝ} {δ : ℝ} {c c' : ℝ≥0∞}
    (hc : c ≠ ⊤) (hc' : c' ≠ ⊤)
    (h₁ : weightPow rho (2 * δ) ≤ᵐ[ν] c • weightPow rho' (2 * δ))
    (h₂ : weightPow rho' (2 * δ) ≤ᵐ[ν] c' • weightPow rho (2 * δ)) {f : α → ℝ} :
    WeightedMemLp ν rho δ f ↔ WeightedMemLp ν rho' δ f :=
  memLp_withDensity_congr_of_le_smul hc hc' h₁ h₂

/-- **Comparable weights define the same space** — the form actually used: two positive
weights that are comparable with a single constant `K ≥ 1` give the same `W^{0,2}_δ`,
for *every* `δ`.  This is what licenses "a different admissible cutoff / a different
choice of `ρ` gives the same space".  Note that what is proved is the membership `Iff`;
a quantitative norm-equivalence statement is *not* exported at this level (the quantitative
input is `eLpNorm_withDensity_le_of_le_smul`, with factor `c ^ (1/p)`). -/
theorem weightedMemLp_congr_of_comparable {ν : Measure α} {rho rho' : α → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hpos : ∀ x, 0 < rho x) (hpos' : ∀ x, 0 < rho' x)
    (h : ∀ x, rho x ≤ K * rho' x) (h' : ∀ x, rho' x ≤ K * rho x) (δ : ℝ) {f : α → ℝ} :
    WeightedMemLp ν rho δ f ↔ WeightedMemLp ν rho' δ f := by
  refine weightedMemLp_congr_of_le_smul (c := ENNReal.ofReal (K ^ |2 * δ|))
    (c' := ENNReal.ofReal (K ^ |2 * δ|)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
  · exact weightPow_le_smul hK hpos hpos' h h' (2 * δ)
  · exact weightPow_le_smul hK hpos' hpos h' h (2 * δ)

/-- On a finite weighted measure the constants belong to `W^{0,2}_δ`. -/
theorem weightedMemLp_const {ν : Measure α} {rho : α → ℝ} {δ : ℝ}
    [IsFiniteMeasure (weightedMeasureOf ν rho δ)] (c : ℝ) :
    WeightedMemLp ν rho δ (fun _ ↦ c) :=
  memLp_const c

end WeightedL2

/-! ## The weighted `L²` space of a Riemannian manifold -/

section ManifoldWeighted

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The measure `ρ^{2δ} dV_g` on a Riemannian manifold. -/
noncomputable def weightedMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (rho : M → ℝ) (δ : ℝ) : Measure M :=
  weightedMeasureOf (riemannianMeasure (M := M) I μ b) rho δ

theorem weightedMeasure_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (rho : M → ℝ) (δ : ℝ) :
    weightedMeasure (M := M) I μ b rho δ
      = (riemannianMeasure (M := M) I μ b).withDensity (weightPow rho (2 * δ)) := rfl

/-- Membership in the weighted space `W^{0,2}_δ(M)` of the dissertation. -/
def MemW02 (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ) (f : M → ℝ) : Prop :=
  WeightedMemLp (riemannianMeasure (M := M) I μ b) rho δ f

/-- The weighted `L²` space `W^{0,2}_δ(M)` — a Hilbert space by the instances above. -/
noncomputable def W02 (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ) : Type _ :=
  WeightedL2 (riemannianMeasure (M := M) I μ b) rho δ

noncomputable instance instNormedAddCommGroupW02 (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (rho : M → ℝ) (δ : ℝ) :
    NormedAddCommGroup (W02 (M := M) I μ b rho δ) :=
  inferInstanceAs (NormedAddCommGroup (WeightedL2 (riemannianMeasure (M := M) I μ b) rho δ))

instance instCompleteSpaceW02 (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (rho : M → ℝ) (δ : ℝ) :
    CompleteSpace (W02 (M := M) I μ b rho δ) :=
  inferInstanceAs (CompleteSpace (WeightedL2 (riemannianMeasure (M := M) I μ b) rho δ))

noncomputable instance instInnerProductSpaceW02 (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (rho : M → ℝ) (δ : ℝ) :
    InnerProductSpace ℝ (W02 (M := M) I μ b rho δ) :=
  inferInstanceAs (InnerProductSpace ℝ (WeightedL2 (riemannianMeasure (M := M) I μ b) rho δ))

end ManifoldWeighted

end SteklovLean

/-! ## Non-vacuity: the weighted `L²` space on `Icc (0:ℝ) 1` -/

noncomputable section

namespace REFW

open REF RefIcc Metric

attribute [local instance] REF.RBstd

/-- The Riemannian measure of the flat metric on `M = Icc (0:ℝ) 1`, a manifold with
corners whose atlas has two provably distinct charts. -/
noncomputable abbrev volRef : Measure REF.MI :=
  SteklovLean.riemannianMeasure (𝓡∂ 1) (volume : Measure REF.E1) REF.b1

/-- On a measurable subset of a chart source, `volRef` is the Lebesgue measure of the
chart image: the flat density is `1`. -/
theorem volRef_chart (x : REF.MI) {s : Set REF.MI} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt (EuclideanHalfSpace 1) x).source) :
    volRef s = volume (extChartAt (𝓡∂ 1) x '' s) := by
  have himg : extChartAt (𝓡∂ 1) x '' s ⊆ (extChartAt (𝓡∂ 1) x).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (extChartAt (𝓡∂ 1) x).map_source (by rw [extChartAt_source]; exact hsub hp)
  rw [SteklovLean.riemannianMeasure_apply (𝓡∂ 1) (volume : Measure REF.E1) REF.b1 x hs hsub,
    ← setLIntegral_one]
  exact setLIntegral_congr_fun
    (SteklovLean.measurableSet_extChartAt_image (I := 𝓡∂ 1) x hs hsub)
    (fun y hy ↦ REF.dens_std_target x (himg hy))

/-! ### the total mass is finite and positive -/

theorem norm_const_toLp (t : ℝ) : ‖(WithLp.toLp 2 (fun _ ↦ t) : REF.E1)‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

theorem image_L_subset : extChartAt (𝓡∂ 1) (⊥ : REF.MI) '' Set.univ ⊆ closedBall 0 1 := by
  rintro _ ⟨p, -, rfl⟩
  rw [mem_closedBall, dist_zero_right, RefIcc.extL (⊥ : REF.MI) (by norm_num) p,
    norm_const_toLp]
  rw [abs_of_nonneg p.2.1]
  exact p.2.2

theorem image_R_subset : extChartAt (𝓡∂ 1) (⊤ : REF.MI) '' Set.univ ⊆ closedBall 0 1 := by
  rintro _ ⟨p, -, rfl⟩
  rw [mem_closedBall, dist_zero_right, RefIcc.extR (⊤ : REF.MI) (by norm_num) p,
    norm_const_toLp]
  rw [abs_of_nonneg (by linarith [p.2.2] : (0:ℝ) ≤ 1 - (p:ℝ))]
  linarith [p.2.1]

theorem measurableSet_Rsrc : MeasurableSet RefIcc.Rsrc :=
  (chartAt (EuclideanHalfSpace 1) (⊤ : REF.MI)).open_source.measurableSet

theorem univ_subset : (Set.univ : Set REF.MI) ⊆ RefIcc.Lsrc ∪ RefIcc.Rsrc := by
  intro p _
  by_cases h : (p : ℝ) < 1
  · exact Or.inl (by rw [RefIcc.Lsrc, SteklovLean.chart_bot]; exact h)
  · refine Or.inr ?_
    rw [RefIcc.Rsrc, SteklovLean.chart_top]
    have : (1:ℝ) ≤ (p:ℝ) := not_lt.mp h
    show (0:ℝ) < (p : ℝ)
    linarith

/-- **The total mass is finite.** -/
theorem volRef_univ_lt_top : volRef Set.univ < ⊤ := by
  have hL : volRef RefIcc.Lsrc ≤ volume (closedBall (0 : REF.E1) 1) := by
    rw [volRef_chart (⊥ : REF.MI) RefIcc.isOpen_Lsrc.measurableSet (subset_refl _)]
    exact measure_mono ((Set.image_mono (Set.subset_univ _)).trans image_L_subset)
  have hR : volRef RefIcc.Rsrc ≤ volume (closedBall (0 : REF.E1) 1) := by
    rw [volRef_chart (⊤ : REF.MI) measurableSet_Rsrc (subset_refl _)]
    exact measure_mono ((Set.image_mono (Set.subset_univ _)).trans image_R_subset)
  have hball : volume (closedBall (0 : REF.E1) 1) < ⊤ := measure_closedBall_lt_top
  calc volRef Set.univ ≤ volRef (RefIcc.Lsrc ∪ RefIcc.Rsrc) := measure_mono univ_subset
    _ ≤ volRef RefIcc.Lsrc + volRef RefIcc.Rsrc := measure_union_le _ _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt hL hball, lt_of_le_of_lt hR hball⟩

instance instIsFiniteMeasureVolRef : IsFiniteMeasure volRef := ⟨volRef_univ_lt_top⟩

/-- **The total mass is positive** — the space is not built over the zero measure. -/
theorem volRef_univ_pos : 0 < volRef Set.univ := by
  have h1 : volRef RefIcc.Lsrc = volume (extChartAt (𝓡∂ 1) (⊥ : REF.MI) '' RefIcc.Lsrc) :=
    volRef_chart (⊥ : REF.MI) RefIcc.isOpen_Lsrc.measurableSet (subset_refl _)
  have h2 : 0 < volume (extChartAt (𝓡∂ 1) (⊥ : REF.MI) '' RefIcc.Lsrc) :=
    lt_of_lt_of_le
      (SteklovLean.isOpen_Sopen.measure_pos volume SteklovLean.Sopen_nonempty)
      (measure_mono RefIcc.Sopen_subset_image)
  exact lt_of_lt_of_le (h1 ▸ h2) (measure_mono (Set.subset_univ _))

/-! ### a concrete non-constant weight, and the weighted space it defines -/

/-- A concrete positive, non-constant, continuous weight on `Icc (0:ℝ) 1`. -/
def rhoRef : REF.MI → ℝ := fun p ↦ 1 + (p : ℝ)

/-- The constant weight `1`, for comparison. -/
def oneR : REF.MI → ℝ := fun _ ↦ 1

theorem measurable_rhoRef : Measurable rhoRef :=
  (continuous_const.add continuous_subtype_val).measurable

theorem rhoRef_pos (p : REF.MI) : 0 < rhoRef p := by
  have := p.2.1; simp only [rhoRef]; linarith

theorem oneR_pos (p : REF.MI) : 0 < oneR p := zero_lt_one

/-- `ρ ≤ 2 · 1` on `Icc 0 1`. -/
theorem rhoRef_le (p : REF.MI) : rhoRef p ≤ 2 * oneR p := by
  have := p.2.2; simp only [rhoRef, oneR]; linarith

/-- `1 ≤ 2 · ρ` on `Icc 0 1`. -/
theorem oneR_le (p : REF.MI) : oneR p ≤ 2 * rhoRef p := by
  have := p.2.1; simp only [rhoRef, oneR]; linarith

theorem weightPow_oneR (s : ℝ) : SteklovLean.weightPow oneR s = 1 := by
  funext x
  rw [SteklovLean.weightPow_apply]
  simp [oneR]

/-- The weighted measure `ρ^{2δ} dV_g` on `Icc (0:ℝ) 1`. -/
noncomputable abbrev wmRef (δ : ℝ) : Measure REF.MI :=
  SteklovLean.weightedMeasureOf volRef rhoRef δ

theorem wmRef_eq_weightedMeasure (δ : ℝ) :
    wmRef δ = SteklovLean.weightedMeasure (𝓡∂ 1) (volume : Measure REF.E1) REF.b1 rhoRef δ :=
  rfl

theorem weightPow_rhoRef_le (s : ℝ) :
    SteklovLean.weightPow rhoRef s ≤ (ENNReal.ofReal ((2:ℝ) ^ |s|)) • (1 : REF.MI → ℝ≥0∞) := by
  have h := SteklovLean.weightPow_le_smul (rho := rhoRef) (rho' := oneR) (K := 2)
    (by norm_num) rhoRef_pos oneR_pos rhoRef_le oneR_le s
  rwa [weightPow_oneR] at h

theorem one_le_weightPow_rhoRef (s : ℝ) :
    (1 : REF.MI → ℝ≥0∞) ≤ (ENNReal.ofReal ((2:ℝ) ^ |s|)) • SteklovLean.weightPow rhoRef s := by
  have h := SteklovLean.weightPow_le_smul (rho := oneR) (rho' := rhoRef) (K := 2)
    (by norm_num) oneR_pos rhoRef_pos oneR_le rhoRef_le s
  rwa [weightPow_oneR] at h

theorem wmRef_le (δ : ℝ) : wmRef δ ≤ (ENNReal.ofReal ((2:ℝ) ^ |2 * δ|)) • volRef := by
  have h := withDensity_mono (μ := volRef)
    (Filter.Eventually.of_forall (weightPow_rhoRef_le (2 * δ)))
  rwa [withDensity_smul' _ _ ENNReal.ofReal_ne_top, withDensity_one] at h

theorem volRef_le_wmRef (δ : ℝ) : volRef ≤ (ENNReal.ofReal ((2:ℝ) ^ |2 * δ|)) • wmRef δ := by
  have h := withDensity_mono (μ := volRef)
    (Filter.Eventually.of_forall (one_le_weightPow_rhoRef (2 * δ)))
  rwa [withDensity_one, withDensity_smul' _ _ ENNReal.ofReal_ne_top] at h

/-- **The weighted measure has finite total mass.** -/
theorem wmRef_univ_lt_top (δ : ℝ) : wmRef δ Set.univ < ⊤ := by
  refine lt_of_le_of_lt (Measure.le_iff'.1 (wmRef_le δ) Set.univ) ?_
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volRef_univ_lt_top

instance instIsFiniteMeasureWmRef (δ : ℝ) : IsFiniteMeasure (wmRef δ) := ⟨wmRef_univ_lt_top δ⟩

/-- **The weighted measure has strictly positive total mass** — for *every* `δ`, so the
weighted `L²` space is never the space over the zero measure. -/
theorem wmRef_univ_pos (δ : ℝ) : 0 < wmRef δ Set.univ := by
  rw [pos_iff_ne_zero]
  intro h
  have hle := Measure.le_iff'.1 (volRef_le_wmRef δ) Set.univ
  rw [Measure.smul_apply, smul_eq_mul, h, mul_zero] at hle
  exact volRef_univ_pos.ne' (nonpos_iff_eq_zero.mp hle)

/-- **The dissertation's norm, on a concrete manifold**:
`‖f‖²_{W^{0,2}_δ} = ∫ |f|² ρ^{2δ} dV_g`. -/
theorem eLpNorm_wmRef_sq {f : REF.MI → ℝ} (hf : Measurable f) (δ : ℝ) :
    (eLpNorm f 2 (wmRef δ)) ^ (2:ℝ)
      = ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) * SteklovLean.weightPow rhoRef (2 * δ) x ∂volRef :=
  SteklovLean.eLpNorm_weighted_sq hf measurable_rhoRef δ

/-- **The constants belong to `W^{0,2}_δ(Icc 0 1)`, for every `δ`.** -/
theorem const_memW02 (δ c : ℝ) :
    SteklovLean.MemW02 (𝓡∂ 1) (volume : Measure REF.E1) REF.b1 rhoRef δ (fun _ ↦ c) :=
  SteklovLean.weightedMemLp_const c

/-- **Comparable weights give the same space, instantiated.**  `ρ = 1 + x` and the constant
weight `1` are comparable on `Icc 0 1`, hence define the same `W^{0,2}_δ` for every `δ`. -/
theorem memW02_congr (δ : ℝ) (f : REF.MI → ℝ) :
    SteklovLean.MemW02 (𝓡∂ 1) (volume : Measure REF.E1) REF.b1 rhoRef δ f
      ↔ SteklovLean.MemW02 (𝓡∂ 1) (volume : Measure REF.E1) REF.b1 oneR δ f :=
  SteklovLean.weightedMemLp_congr_of_comparable (K := 2) (by norm_num) rhoRef_pos oneR_pos
    rhoRef_le oneR_le δ

/-- The squared weighted norm of the constant function `1` is the total weighted mass. -/
theorem eLpNorm_one_sq (δ : ℝ) :
    (eLpNorm (fun _ : REF.MI ↦ (1:ℝ)) 2 (wmRef δ)) ^ (2:ℝ) = wmRef δ Set.univ := by
  rw [eLpNorm_wmRef_sq measurable_const δ]
  simp only [enorm_one, ENNReal.one_rpow, one_mul]
  rw [show wmRef δ = volRef.withDensity (SteklovLean.weightPow rhoRef (2 * δ)) from rfl,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- **The constant function `1` is a NONZERO element of `W^{0,2}_δ(Icc 0 1)`.**  Together with
`const_memW02` this rules out the degenerate reading in which the weighted `L²` space is
complete only because it is trivial. -/
theorem eLpNorm_one_ne_zero (δ : ℝ) :
    eLpNorm (fun _ : REF.MI ↦ (1:ℝ)) 2 (wmRef δ) ≠ 0 := by
  intro h
  have hsq := eLpNorm_one_sq δ
  rw [h, ENNReal.zero_rpow_of_pos (by norm_num)] at hsq
  exact (wmRef_univ_pos δ).ne' hsq.symm

/-- The Hilbert-space structure really is available on the concrete space. -/
theorem completeSpace_W02Ref (δ : ℝ) :
    CompleteSpace (SteklovLean.W02 (𝓡∂ 1) (volume : Measure REF.E1) REF.b1 rhoRef δ) :=
  inferInstance

end REFW

end

/-! ####################################################################################
    #   Adversarial probes: what this definition does NOT give                         #
    #################################################################################### -/

open MeasureTheory Set

/-! ### Probe 1.  The exponent, checked by `rfl` rather than by docstring. -/

example {α : Type*} [MeasurableSpace α] (ν : Measure α) (rho : α → ℝ) (δ : ℝ) :
    SteklovLean.weightedMeasureOf ν rho δ
      = ν.withDensity (fun x ↦ (ENNReal.ofReal (rho x)) ^ (2 * δ)) := rfl

example {α : Type*} [MeasurableSpace α] (ν : Measure α) (rho : α → ℝ) (δ : ℝ) (f : α → ℝ) :
    SteklovLean.WeightedMemLp ν rho δ f
      = MemLp f 2 (ν.withDensity (fun x ↦ (ENNReal.ofReal (rho x)) ^ (2 * δ))) := rfl

noncomputable section
namespace REFW
attribute [local instance] REF.RBstd

/-! ### Probe 2.  **δ is inert on this witness**, and provably so.

`Icc 0 1` is compact and `ρ = 1 + x` is bounded above and below, so `memW02_congr` collapses
the whole δ-indexed scale to a single space wearing different names.  This is a limitation of
the *witness*, not of the definition: δ-sensitivity needs an unbounded weight, i.e. a
non-compact end, which is exactly the setting the scale was invented for.  Probe 4 exhibits the
sensitivity on such a weight. -/

theorem REFUTE_weightedMeasureOf_oneR (e : ℝ) :
    SteklovLean.weightedMeasureOf volRef oneR e = volRef := by
  rw [SteklovLean.weightedMeasureOf, weightPow_oneR, withDensity_one]

/-- **On the file's only instantiation, `W^{0,2}_δ` does not depend on `δ` at all.** -/
theorem delta_inert_on_compact_witness (δ δ' : ℝ) (f : REF.MI → ℝ) :
    SteklovLean.MemW02 (𝓡∂ 1) (volume : Measure REF.E1) REF.b1 rhoRef δ f
      ↔ SteklovLean.MemW02 (𝓡∂ 1) (volume : Measure REF.E1) REF.b1 rhoRef δ' f := by
  have e1 : SteklovLean.MemW02 (𝓡∂ 1) (volume : Measure REF.E1) REF.b1 oneR δ f
      = MemLp f 2 volRef := by
    show SteklovLean.WeightedMemLp volRef oneR δ f = _
    rw [SteklovLean.WeightedMemLp, REFUTE_weightedMeasureOf_oneR δ]
  have e2 : SteklovLean.MemW02 (𝓡∂ 1) (volume : Measure REF.E1) REF.b1 oneR δ' f
      = MemLp f 2 volRef := by
    show SteklovLean.WeightedMemLp volRef oneR δ' f = _
    rw [SteklovLean.WeightedMemLp, REFUTE_weightedMeasureOf_oneR δ']
  rw [memW02_congr δ f, memW02_congr δ' f, e1, e2]

/-- Not merely the same set: the weighted measures are two-sided comparable across all `δ`,
so no `W^{0,2}_δ` norm on the witness can distinguish two values of `δ` either. -/
theorem wmRef_comparable (δ δ' : ℝ) :
    wmRef δ ≤ (ENNReal.ofReal ((2:ℝ) ^ |2 * δ|) * ENNReal.ofReal ((2:ℝ) ^ |2 * δ'|)) • wmRef δ' := by
  refine Measure.le_iff'.2 fun s ↦ ?_
  calc wmRef δ s ≤ (ENNReal.ofReal ((2:ℝ) ^ |2 * δ|) • volRef) s :=
        Measure.le_iff'.1 (wmRef_le δ) s
    _ ≤ (ENNReal.ofReal ((2:ℝ) ^ |2 * δ|) •
          (ENNReal.ofReal ((2:ℝ) ^ |2 * δ'|) • wmRef δ')) s := by
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact Measure.le_iff'.1 (volRef_le_wmRef δ') s
    _ = _ := by simp [Measure.smul_apply, smul_eq_mul, mul_assoc]


/-! ### Probe 3.  Is anything *outside* the space?

The file exhibits only members (`const_memW02`).  Here is a non-member: `f p = 1/p`
on `Icc (0:ℝ) 1`.  It is not in `W^{0,2}_δ` for any `δ`. -/

/-- the offending function -/
def fInv : REF.MI → ℝ := fun p ↦ ((p : ℝ))⁻¹

theorem measurable_fInv : Measurable fInv :=
  (measurable_subtype_coe).inv

/-- the dyadic annuli `2^{-(N+1)} < p < 2^{-N}` -/
def Wn (N : ℕ) : Set REF.MI :=
  {p | ((2:ℝ) ^ (N+1))⁻¹ < (p : ℝ) ∧ (p : ℝ) < ((2:ℝ) ^ N)⁻¹}

theorem isOpen_Wn (N : ℕ) : IsOpen (Wn N) := by
  have h1 : Continuous (fun p : REF.MI ↦ (p : ℝ)) := continuous_subtype_val
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)

theorem measurableSet_Wn (N : ℕ) : MeasurableSet (Wn N) := (isOpen_Wn N).measurableSet

theorem Wn_lt_one {N : ℕ} {p : REF.MI} (hp : p ∈ Wn N) : (p : ℝ) < 1 := by
  have h2 : ((2:ℝ) ^ N)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    exact one_le_pow₀ (by norm_num)
  exact lt_of_lt_of_le hp.2 h2

theorem Wn_sub_Lsrc (N : ℕ) : Wn N ⊆ RefIcc.Lsrc := by
  intro p hp
  rw [RefIcc.Lsrc, SteklovLean.chart_bot]
  exact Wn_lt_one hp

/-- the coordinate box, as a preimage under the volume-preserving `ofLp` -/
def Box (a b : ℝ) : Set REF.E1 :=
  (@WithLp.ofLp 2 (Fin 1 → ℝ)) ⁻¹' (Set.univ.pi fun _ ↦ Set.Ioo a b)

theorem measurableSet_Box (a b : ℝ) : MeasurableSet (Box a b) :=
  (PiLp.volume_preserving_ofLp (Fin 1)).measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)

theorem volume_Box (a b : ℝ) : volume (Box a b) = ENNReal.ofReal (b - a) := by
  rw [Box, (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Ioo]

theorem mem_Box_iff {a b : ℝ} {v : REF.E1} : v ∈ Box a b ↔ a < v 0 ∧ v 0 < b := by
  constructor
  · intro hv
    have := hv 0 (Set.mem_univ _)
    exact ⟨this.1, this.2⟩
  · intro hv i _
    have : i = 0 := Subsingleton.elim i 0
    subst this
    exact ⟨hv.1, hv.2⟩

/-- The chart image of `Wn N` contains the coordinate box, hence has measure `≥ 2^{-(N+1)}`. -/
theorem Box_sub_image (N : ℕ) :
    Box (((2:ℝ) ^ (N+1))⁻¹) (((2:ℝ) ^ N)⁻¹)
      ⊆ extChartAt (𝓡∂ 1) (⊥ : REF.MI) '' Wn N := by
  intro v hv
  rw [mem_Box_iff] at hv
  have hpos : (0:ℝ) < v 0 := lt_trans (by positivity) hv.1
  have hle1 : v 0 ≤ 1 := by
    refine le_trans hv.2.le ?_
    rw [inv_le_one₀ (by positivity)]
    exact one_le_pow₀ (by norm_num)
  refine ⟨⟨v 0, ⟨hpos.le, hle1⟩⟩, ⟨hv.1, hv.2⟩, ?_⟩
  rw [RefIcc.extL (⊥ : REF.MI) (by norm_num) _]
  ext i
  have : i = 0 := Subsingleton.elim i 0
  subst this
  rfl

theorem volRef_Wn_lower (N : ℕ) :
    ((2:ℝ≥0∞) ^ (N+1))⁻¹ ≤ volRef (Wn N) := by
  rw [volRef_chart (⊥ : REF.MI) (measurableSet_Wn N) (Wn_sub_Lsrc N)]
  refine le_trans ?_ (measure_mono (Box_sub_image N))
  rw [volume_Box]
  have harith : ((2:ℝ) ^ N)⁻¹ - ((2:ℝ) ^ (N+1))⁻¹ = ((2:ℝ) ^ (N+1))⁻¹ := by
    field_simp
    ring
  rw [harith, ENNReal.ofReal_inv_of_pos (by positivity)]
  refine le_of_eq ?_
  congr 1
  rw [ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- On `Wn N` the integrand `|f|²` is at least `2^N · 2^N`. -/
theorem fInv_lower {N : ℕ} {p : REF.MI} (hp : p ∈ Wn N) :
    (2:ℝ≥0∞) ^ N * (2:ℝ≥0∞) ^ N ≤ ‖fInv p‖ₑ ^ (2:ℝ) := by
  have hpos : (0:ℝ) < (p : ℝ) := lt_trans (by positivity) hp.1
  have hgt : ((2:ℝ) ^ N) < ((p : ℝ))⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hpos]
    exact hp.2
  have hen : (2:ℝ≥0∞) ^ N ≤ ‖fInv p‖ₑ := by
    rw [fInv, Real.enorm_eq_ofReal (by positivity)]
    calc (2:ℝ≥0∞) ^ N = ENNReal.ofReal ((2:ℝ) ^ N) := by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal (((p:ℝ))⁻¹) := ENNReal.ofReal_le_ofReal hgt.le
  calc (2:ℝ≥0∞) ^ N * (2:ℝ≥0∞) ^ N ≤ ‖fInv p‖ₑ * ‖fInv p‖ₑ := by
        exact mul_le_mul' hen hen
    _ = ‖fInv p‖ₑ ^ (2:ℕ) := by rw [pow_two]
    _ = ‖fInv p‖ₑ ^ (2:ℝ) := by
        rw [show ((2:ℝ)) = ((2:ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

theorem lintegral_fInv_lower (N : ℕ) :
    (2:ℝ≥0∞) ^ N * (2:ℝ≥0∞) ^ N * ((2:ℝ≥0∞) ^ (N+1))⁻¹
      ≤ ∫⁻ x, ‖fInv x‖ₑ ^ (2:ℝ) ∂volRef := by
  have h1 : (2:ℝ≥0∞) ^ N * (2:ℝ≥0∞) ^ N * volRef (Wn N)
      ≤ ∫⁻ x in Wn N, ‖fInv x‖ₑ ^ (2:ℝ) ∂volRef := by
    rw [← setLIntegral_const (Wn N) ((2:ℝ≥0∞) ^ N * (2:ℝ≥0∞) ^ N)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Wn N)] with x hx
    exact fInv_lower hx
  calc (2:ℝ≥0∞) ^ N * (2:ℝ≥0∞) ^ N * ((2:ℝ≥0∞) ^ (N+1))⁻¹
      ≤ (2:ℝ≥0∞) ^ N * (2:ℝ≥0∞) ^ N * volRef (Wn N) := by
        exact mul_le_mul' le_rfl (volRef_Wn_lower N)
    _ ≤ ∫⁻ x in Wn N, ‖fInv x‖ₑ ^ (2:ℝ) ∂volRef := h1
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem two_pow_eq (N : ℕ) :
    (2:ℝ≥0∞) ^ N = 2 * ((2:ℝ≥0∞) ^ N * (2:ℝ≥0∞) ^ N * ((2:ℝ≥0∞) ^ (N+1))⁻¹) := by
  have hne0 : ((2:ℝ≥0∞) ^ (N+1)) ≠ 0 := by
    exact pow_ne_zero _ (by norm_num)
  have hnet : ((2:ℝ≥0∞) ^ (N+1)) ≠ ⊤ := by
    exact ENNReal.pow_ne_top (by norm_num)
  refine Eq.symm ?_
  calc 2 * ((2:ℝ≥0∞) ^ N * (2:ℝ≥0∞) ^ N * ((2:ℝ≥0∞) ^ (N+1))⁻¹)
      = (2:ℝ≥0∞) ^ N * ((2 * (2:ℝ≥0∞) ^ N) * ((2:ℝ≥0∞) ^ (N+1))⁻¹) := by ring
    _ = (2:ℝ≥0∞) ^ N * (((2:ℝ≥0∞) ^ (N+1)) * ((2:ℝ≥0∞) ^ (N+1))⁻¹) := by
        rw [show (2 * (2:ℝ≥0∞) ^ N) = (2:ℝ≥0∞) ^ (N+1) by ring]
    _ = (2:ℝ≥0∞) ^ N := by rw [ENNReal.mul_inv_cancel hne0 hnet, mul_one]

/-- **The `L²`-integral of `1/p` against the Riemannian measure of `Icc 0 1` diverges.** -/
theorem lintegral_fInv_top : ∫⁻ x, ‖fInv x‖ₑ ^ (2:ℝ) ∂volRef = ⊤ := by
  by_contra hL
  set L := ∫⁻ x, ‖fInv x‖ₑ ^ (2:ℝ) ∂volRef with hLdef
  have h2L : 2 * L ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hL
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h2L
  have hbig : (2:ℝ≥0∞) ^ n ≤ 2 * L := by
    rw [two_pow_eq n]
    exact mul_le_mul' le_rfl (lintegral_fInv_lower n)
  have hcast : ((n : ℕ) : ℝ≥0∞) < (2:ℝ≥0∞) ^ n := by
    have h := @Nat.lt_two_pow_self n
    calc ((n : ℕ) : ℝ≥0∞) < (((2 ^ n : ℕ)) : ℝ≥0∞) := by exact_mod_cast h
      _ = (2:ℝ≥0∞) ^ n := by push_cast; ring
  exact absurd (lt_of_lt_of_le hcast hbig) (not_lt.2 hn.le)

/-- **`f p = 1/p` is NOT in `W^{0,2}_δ(Icc 0 1)` — for any `δ`.**  So the space really is
a proper subspace of the measurable functions; it is not everything. -/
theorem fInv_not_memW02 (δ : ℝ) :
    ¬ SteklovLean.MemW02 (𝓡∂ 1) (volume : Measure REF.E1) REF.b1 rhoRef δ fInv := by
  intro hmem
  have hlt : eLpNorm fInv 2 (wmRef δ) < ⊤ := hmem.eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    hmem.aestronglyMeasurable] at hlt
  simp only [ENNReal.toReal_ofNat] at hlt
  have hmono : ∫⁻ x, ‖fInv x‖ₑ ^ (2:ℝ) ∂volRef
      ≤ ∫⁻ x, ‖fInv x‖ₑ ^ (2:ℝ) ∂((ENNReal.ofReal ((2:ℝ) ^ |2 * δ|)) • wmRef δ) :=
    lintegral_mono' (volRef_le_wmRef δ) le_rfl
  rw [lintegral_smul_measure, smul_eq_mul] at hmono
  rw [lintegral_fInv_top] at hmono
  exact absurd (le_antisymm le_top hmono)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne)

end REFW
end

/-- info: 'REFW.delta_inert_on_compact_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REFW.delta_inert_on_compact_witness
/-- info: 'REFW.wmRef_comparable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REFW.wmRef_comparable
/-- info: 'REFW.fInv_not_memW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REFW.fInv_not_memW02
/-- info: 'REFW.lintegral_fInv_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REFW.lintegral_fInv_top
