module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# The derivative is closable

`SteklovLean.W12Injective` reduces injectivity of `W^{1,2}_δ → L²_δ` — that the completion consists
of honest functions — to **closability of the gradient**, and settles it on the one-dimensional
witness by hand.  In general the argument has an analytic heart that has nothing to do with
manifolds: if `Cⁿ` functions tend to zero while their derivatives converge, the limit of the
derivatives is zero.  That is this file, in a finite-dimensional real vector space.

The proof is the classical one and both of its ingredients are now in Mathlib, though not the
combination:

* integration by parts, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, which moves the
  derivative off `fₙ` and onto the test function;
* the fundamental lemma of the calculus of variations,
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, which turns "integrates to zero against
  every test function" into "is zero".

What is *not* here is the reduction of the manifold statement to this one.  Mathlib's fundamental
lemma is already available on a manifold (`ae_eq_zero_of_integral_contMDiff_smul_eq_zero`), so the
missing step is integration by parts there — equivalently the divergence theorem, which Mathlib has
only for boxes in `ℝⁿ`.

The route, recorded so it is not lost.  One does *not* need an `L²` space of sections, which is
just as well since Mathlib has no Bochner `L^p` of bundle sections.  Cauchyness in the `W^{1,2}`
seminorm makes the **scalar** functions `|∇fₙ|` Cauchy in `L²`, by the reverse triangle inequality
`| |∇fₙ| - |∇fₘ| | ≤ |∇(fₙ - fₘ)|`; so they converge to a scalar `u` and `bTerm fₙ → ‖u‖`.  It
remains to see `u = 0`, and that is local: in a chart, `|∇f|²` is a quadratic form in the
components `df(vᵢ)` of `df` along the frame of `SteklovLean.RiemannianGradient`, each component is
a partial derivative of the coordinate representation — that dictionary is
`SteklovLean.ChartDeriv` — and the theorems below apply.  What is still to be written is the
measure half of the transport: the weights and the density are harmless because on a compact set
they are bounded above and below, but that comparison has to be made.

## Main results

* `integral_fderiv_mul_test` — integration by parts against a smooth compactly supported test
  function, with the integrability side conditions discharged from `C¹`-ness.
* `ae_eq_zero_of_tendsto_test` — **closability**, in the test-function form.
* `ae_eq_zero_of_tendsto_test_of_isOpen` — the same, localised to an open set.
* `ae_eq_zero_of_tendsto_L2` — the form an application actually meets: `L²` convergence rather
  than convergence of pairings.
-/

open MeasureTheory Filter Set Function
open scoped Topology ContDiff

noncomputable section

namespace SteklovLean.EuclideanClosable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ## 1. The test functions -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- the directional derivative of a test function is a test function -/
theorem contDiff_fderiv_apply {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ φ x v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hφ.fderiv_right (by simp))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_fderiv_apply {φ : E → ℝ}
    (hφc : HasCompactSupport φ) (v : E) : HasCompactSupport (fun x ↦ fderiv ℝ φ x v) :=
  (hφc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L v) rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tsupport_fderiv_apply_subset {φ : E → ℝ} (v : E) :
    tsupport (fun x ↦ fderiv ℝ φ x v) ⊆ tsupport φ := by
  have h1 : support (fun x ↦ fderiv ℝ φ x v) ⊆ tsupport φ := by
    intro x hx
    refine support_fderiv_subset ℝ ?_
    simp only [mem_support] at hx ⊢
    intro hcon
    exact hx (by rw [hcon]; rfl)
  exact closure_minimal h1 isClosed_closure

/-! ## 2. Gluing a locally continuous factor against a compactly supported one -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- a product with a test function supported inside `U` is globally continuous as soon as the
other factor is continuous **on `U`** -- which is all a coordinate representation is -/
theorem continuous_mul_of_continuousOn {U : Set E} (hU : IsOpen U) {f φ : E → ℝ}
    (hf : ContinuousOn f U) (hφ : Continuous φ) (hsupp : tsupport φ ⊆ U) :
    Continuous (fun x ↦ f x * φ x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact ((hf.continuousAt (hU.mem_nhds hx)).mul hφ.continuousAt)
  · have hx' : x ∉ tsupport φ := fun h ↦ hx (hsupp h)
    have hnhds : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hx'
    refine ContinuousAt.congr (continuousAt_const (y := (0:ℝ))) ?_
    filter_upwards [hnhds] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

/-! ## 3. Integration by parts against a test function -/

/-- **Integration by parts.**  The boundary term is absent because the test function has compact
support, and all three integrability side conditions of Mathlib's theorem are automatic.  The
hypotheses on `f` are the ones that actually arise: differentiable, with `f` and the directional
derivative continuous — *not* `ContDiff`, which a function in a Sobolev carrier need not be. -/
theorem integral_fderiv_mul_test (v : E) {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hfd : ∀ x ∈ U, DifferentiableAt ℝ f x) (hfc : ContinuousOn f U)
    (hdfc : ContinuousOn (fun x ↦ fderiv ℝ f x v) U) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ U) :
    ∫ x, (fderiv ℝ f x v) * φ x ∂μ = - ∫ x, f x * (fderiv ℝ φ x v) ∂μ := by
  have hφcont : Continuous φ := hφ.continuous
  have hdφcont : Continuous (fun x ↦ fderiv ℝ φ x v) := (contDiff_fderiv_apply hφ v).continuous
  have hdφc : HasCompactSupport (fun x ↦ fderiv ℝ φ x v) :=
    hasCompactSupport_fderiv_apply hφc v
  have hdsupp : tsupport (fun x ↦ fderiv ℝ φ x v) ⊆ U :=
    (tsupport_fderiv_apply_subset v).trans hsupp
  have h1 : Integrable (fun x ↦ (fderiv ℝ f x v) * φ x) μ :=
    (continuous_mul_of_continuousOn hU hdfc hφcont hsupp).integrable_of_hasCompactSupport
      hφc.mul_left
  have h2 : Integrable (fun x ↦ f x * (fderiv ℝ φ x v)) μ :=
    (continuous_mul_of_continuousOn hU hfc hdφcont hdsupp).integrable_of_hasCompactSupport
      hdφc.mul_left
  have h3 : Integrable (fun x ↦ f x * φ x) μ :=
    (continuous_mul_of_continuousOn hU hfc hφcont hsupp).integrable_of_hasCompactSupport
      hφc.mul_left
  have hd1 : ∀ x ∈ tsupport φ, DifferentiableAt ℝ f x := fun x hx ↦ hfd x (hsupp hx)
  have hd2 : ∀ x ∈ tsupport f, DifferentiableAt ℝ φ x :=
    fun x _ ↦ (hφ.differentiable (by simp)).differentiableAt
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := f) (g := φ) (v := v) h1 h2 h3 hd1 hd2
  linarith [this]

/-! ## 3. Closability -/

/-- **The derivative is closable.**  If `fₙ → 0` and `∂ᵥfₙ → X` in the sense of testing against
smooth compactly supported functions, then `X = 0` almost everywhere.  This is the analytic
content of "the Sobolev completion consists of honest functions". -/
theorem ae_eq_zero_of_tendsto_test {f : ℕ → E → ℝ} {X : E → ℝ} {v : E}
    (hfd : ∀ n, Differentiable ℝ (f n)) (hfc : ∀ n, Continuous (f n))
    (hdfc : ∀ n, Continuous (fun x ↦ fderiv ℝ (f n) x v)) (hX : LocallyIntegrable X μ)
    (hf0 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n ↦ ∫ x, f n x * φ x ∂μ) atTop (𝓝 0))
    (hfX : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n ↦ ∫ x, (fderiv ℝ (f n) x v) * φ x ∂μ) atTop (𝓝 (∫ x, X x * φ x ∂μ))) :
    ∀ᵐ x ∂μ, X x = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hX (fun φ hφ hφc ↦ ?_)
  have hφ' : ContDiff ℝ ∞ φ := hφ
  -- the limit of the pairings, computed twice
  have hlim₁ : Tendsto (fun n ↦ ∫ x, (fderiv ℝ (f n) x v) * φ x ∂μ) atTop
      (𝓝 (∫ x, X x * φ x ∂μ)) := hfX φ hφ' hφc
  have hIBP : ∀ n, ∫ x, (fderiv ℝ (f n) x v) * φ x ∂μ
      = - ∫ x, f n x * (fderiv ℝ φ x v) ∂μ :=
    fun n ↦ integral_fderiv_mul_test v isOpen_univ (fun x _ ↦ (hfd n).differentiableAt)
      (hfc n).continuousOn (hdfc n).continuousOn hφ' hφc (subset_univ _)
  have hlim₂ : Tendsto (fun n ↦ ∫ x, (fderiv ℝ (f n) x v) * φ x ∂μ) atTop (𝓝 0) := by
    have hz := (hf0 (fun x ↦ fderiv ℝ φ x v) (contDiff_fderiv_apply hφ' v)
      (hasCompactSupport_fderiv_apply hφc v)).neg
    rw [neg_zero] at hz
    exact hz.congr (fun n ↦ (hIBP n).symm)
  have hzero : ∫ x, X x * φ x ∂μ = 0 := tendsto_nhds_unique hlim₁ hlim₂
  rw [← hzero]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- **the same, localised**: the functions need only be differentiable, with `f` and `∂ᵥf`
continuous, **on the open set `U`** — which is the situation of a coordinate representation, which
lives only on a chart. -/
theorem ae_eq_zero_of_tendsto_test_of_isOpen {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → ℝ} {X : E → ℝ} {v : E}
    (hfd : ∀ n, ∀ x ∈ U, DifferentiableAt ℝ (f n) x) (hfc : ∀ n, ContinuousOn (f n) U)
    (hdfc : ∀ n, ContinuousOn (fun x ↦ fderiv ℝ (f n) x v) U) (hX : LocallyIntegrableOn X U μ)
    (hf0 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Tendsto (fun n ↦ ∫ x, f n x * φ x ∂μ) atTop (𝓝 0))
    (hfX : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Tendsto (fun n ↦ ∫ x, (fderiv ℝ (f n) x v) * φ x ∂μ) atTop (𝓝 (∫ x, X x * φ x ∂μ))) :
    ∀ᵐ x ∂μ, x ∈ U → X x = 0 := by
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hX (fun φ hφ hφc hφU ↦ ?_)
  have hφ' : ContDiff ℝ ∞ φ := hφ
  have hlim₁ : Tendsto (fun n ↦ ∫ x, (fderiv ℝ (f n) x v) * φ x ∂μ) atTop
      (𝓝 (∫ x, X x * φ x ∂μ)) := hfX φ hφ' hφc hφU
  have hIBP : ∀ n, ∫ x, (fderiv ℝ (f n) x v) * φ x ∂μ
      = - ∫ x, f n x * (fderiv ℝ φ x v) ∂μ :=
    fun n ↦ integral_fderiv_mul_test v hU (hfd n) (hfc n) (hdfc n) hφ' hφc hφU
  have hlim₂ : Tendsto (fun n ↦ ∫ x, (fderiv ℝ (f n) x v) * φ x ∂μ) atTop (𝓝 0) := by
    have hz := (hf0 (fun x ↦ fderiv ℝ φ x v) (contDiff_fderiv_apply hφ' v)
      (hasCompactSupport_fderiv_apply hφc v)
      ((tsupport_fderiv_apply_subset v).trans hφU)).neg
    rw [neg_zero] at hz
    exact hz.congr (fun n ↦ (hIBP n).symm)
  have hzero : ∫ x, X x * φ x ∂μ = 0 := tendsto_nhds_unique hlim₁ hlim₂
  rw [← hzero]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-! ## 4. The `L²` form

Testing hypotheses are what the proof wants; `L²` convergence is what an application has.  Hölder
turns one into the other. -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- the pairing of an `L²` function with a test function is controlled by the `L²` norm -/
theorem abs_integral_mul_le {g φ : E → ℝ} (hg : MemLp g 2 μ) (hφ : MemLp φ 2 μ) :
    |∫ x, g x * φ x ∂μ| ≤ (eLpNorm g 2 μ).toReal * (eLpNorm φ 2 μ).toReal := by
  have hinner : (inner ℝ (hg.toLp g) (hφ.toLp φ) : ℝ) = ∫ x, g x * φ x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hφ.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    simp [RCLike.inner_apply, mul_comm]
  rw [← hinner]
  have := abs_real_inner_le_norm (hg.toLp g) (hφ.toLp φ)
  rwa [Lp.norm_toLp, Lp.norm_toLp] at this

set_option linter.unusedSectionVars false in
/-- **Closability, in `L²` form.**  If `fₙ → 0` in `L²` and `∂ᵥfₙ → X` in `L²`, then `X = 0`. -/
theorem ae_eq_zero_of_tendsto_L2 {f : ℕ → E → ℝ} {X : E → ℝ} {v : E}
    (hfd : ∀ n, Differentiable ℝ (f n)) (hfc : ∀ n, Continuous (f n))
    (hdfc : ∀ n, Continuous (fun x ↦ fderiv ℝ (f n) x v))
    (hfmem : ∀ n, MemLp (f n) 2 μ) (hdmem : ∀ n, MemLp (fun x ↦ fderiv ℝ (f n) x v) 2 μ)
    (hXmem : MemLp X 2 μ)
    (hf0 : Tendsto (fun n ↦ (eLpNorm (f n) 2 μ).toReal) atTop (𝓝 0))
    (hfX : Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (f n) x v - X x) 2 μ).toReal) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, X x = 0 := by
  have htest : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ → MemLp φ 2 μ :=
    fun φ hc hs ↦ hc.memLp_of_hasCompactSupport hs
  refine ae_eq_zero_of_tendsto_test (v := v) hfd hfc hdfc
    (hXmem.locallyIntegrable one_le_two) ?_ ?_
  · intro φ hφ hφc
    have hφmem : MemLp φ 2 μ := htest φ hφ.continuous hφc
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ (eLpNorm (f n) 2 μ).toReal * (eLpNorm φ 2 μ).toReal)
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      exact abs_integral_mul_le (hfmem n) hφmem
    · simpa using hf0.mul_const ((eLpNorm φ 2 μ).toReal)
  · intro φ hφ hφc
    have hφmem : MemLp φ 2 μ := htest φ hφ.continuous hφc
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (f n) x v - X x) 2 μ).toReal
        * (eLpNorm φ 2 μ).toReal) (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · have h1 : Integrable (fun x ↦ (fderiv ℝ (f n) x v) * φ x) μ :=
        (hdmem n).integrable_mul hφmem
      have h2 : Integrable (fun x ↦ X x * φ x) μ := hXmem.integrable_mul hφmem
      have hsub : ∫ x, (fderiv ℝ (f n) x v) * φ x ∂μ - ∫ x, X x * φ x ∂μ
          = ∫ x, ((fderiv ℝ (f n) x v) - X x) * φ x ∂μ := by
        rw [← integral_sub h1 h2]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        ring
      rw [Real.norm_eq_abs, hsub]
      exact abs_integral_mul_le ((hdmem n).sub hXmem) hφmem
    · simpa using hfX.mul_const ((eLpNorm φ 2 μ).toReal)

/-! ## 5. The localised `L²` form

The shape an application on a manifold meets: the functions live on an open set `U` and the `L²`
bounds are available on a measurable `S ⊇ U` — in practice a compact piece of a chart. -/

set_option linter.unusedSectionVars false in
/-- **Closability, localised and in `L²` form.**  Test functions supported in `U` see only `S`, so
`L²` bounds there suffice. -/
theorem ae_eq_zero_of_tendsto_L2_of_isOpen {U S : Set E} (hU : IsOpen U) (hUS : U ⊆ S)
    {f : ℕ → E → ℝ} {X : E → ℝ} {v : E}
    (hfd : ∀ n, ∀ x ∈ U, DifferentiableAt ℝ (f n) x) (hfc : ∀ n, ContinuousOn (f n) U)
    (hdfc : ∀ n, ContinuousOn (fun x ↦ fderiv ℝ (f n) x v) U)
    (hXloc : LocallyIntegrableOn X U μ)
    (hfmem : ∀ n, MemLp (f n) 2 (μ.restrict S))
    (hdmem : ∀ n, MemLp (fun x ↦ fderiv ℝ (f n) x v) 2 (μ.restrict S))
    (hXmem : MemLp X 2 (μ.restrict S))
    (hf0 : Tendsto (fun n ↦ (eLpNorm (f n) 2 (μ.restrict S)).toReal) atTop (𝓝 0))
    (hfX : Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (f n) x v - X x) 2
      (μ.restrict S)).toReal) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, x ∈ U → X x = 0 := by
  -- a test function supported in `U` lets every integral be read on `S`
  have hrestr : ∀ (g φ : E → ℝ), tsupport φ ⊆ U →
      ∫ x, g x * φ x ∂μ = ∫ x, g x * φ x ∂(μ.restrict S) := by
    intro g φ hsupp
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun x hx ↦ ?_)).symm
    have : x ∉ tsupport φ := fun h ↦ hx (hUS (hsupp h))
    rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
  refine ae_eq_zero_of_tendsto_test_of_isOpen hU hfd hfc hdfc hXloc ?_ ?_
  · intro φ hφ hφc hφU
    have hφmem : MemLp φ 2 (μ.restrict S) :=
      (hφ.continuous.memLp_of_hasCompactSupport (μ := μ) hφc).restrict S
    have hEq : ∀ n, ∫ x, f n x * φ x ∂μ = ∫ x, f n x * φ x ∂(μ.restrict S) :=
      fun n ↦ hrestr (f n) φ hφU
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ (eLpNorm (f n) 2 (μ.restrict S)).toReal
      * (eLpNorm φ 2 (μ.restrict S)).toReal) (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs, hEq n]
      exact abs_integral_mul_le (hfmem n) hφmem
    · simpa using hf0.mul_const ((eLpNorm φ 2 (μ.restrict S)).toReal)
  · intro φ hφ hφc hφU
    have hφmem : MemLp φ 2 (μ.restrict S) :=
      (hφ.continuous.memLp_of_hasCompactSupport (μ := μ) hφc).restrict S
    have hE1 : ∀ n, ∫ x, (fderiv ℝ (f n) x v) * φ x ∂μ
        = ∫ x, (fderiv ℝ (f n) x v) * φ x ∂(μ.restrict S) :=
      fun n ↦ hrestr _ φ hφU
    have hE2 : ∫ x, X x * φ x ∂μ = ∫ x, X x * φ x ∂(μ.restrict S) :=
      hrestr X φ hφU
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (f n) x v - X x) 2
      (μ.restrict S)).toReal * (eLpNorm φ 2 (μ.restrict S)).toReal)
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · have hi1 : Integrable (fun x ↦ (fderiv ℝ (f n) x v) * φ x) (μ.restrict S) :=
        (hdmem n).integrable_mul hφmem
      have hi2 : Integrable (fun x ↦ X x * φ x) (μ.restrict S) := hXmem.integrable_mul hφmem
      have hsub : ∫ x, (fderiv ℝ (f n) x v) * φ x ∂(μ.restrict S)
          - ∫ x, X x * φ x ∂(μ.restrict S)
          = ∫ x, ((fderiv ℝ (f n) x v) - X x) * φ x ∂(μ.restrict S) := by
        rw [← integral_sub hi1 hi2]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        ring
      rw [Real.norm_eq_abs, hE1 n, hE2, hsub]
      exact abs_integral_mul_le ((hdmem n).sub hXmem) hφmem
    · simpa using hfX.mul_const ((eLpNorm φ 2 (μ.restrict S)).toReal)

end SteklovLean.EuclideanClosable

section AxiomCheck
/-- info: 'SteklovLean.EuclideanClosable.integral_fderiv_mul_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanClosable.integral_fderiv_mul_test
/-- info: 'SteklovLean.EuclideanClosable.ae_eq_zero_of_tendsto_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanClosable.ae_eq_zero_of_tendsto_test
/-- info: 'SteklovLean.EuclideanClosable.ae_eq_zero_of_tendsto_test_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanClosable.ae_eq_zero_of_tendsto_test_of_isOpen
/-- info: 'SteklovLean.EuclideanClosable.ae_eq_zero_of_tendsto_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanClosable.ae_eq_zero_of_tendsto_L2
/-- info: 'SteklovLean.EuclideanClosable.ae_eq_zero_of_tendsto_L2_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanClosable.ae_eq_zero_of_tendsto_L2_of_isOpen
end AxiomCheck
