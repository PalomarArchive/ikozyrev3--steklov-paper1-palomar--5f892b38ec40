module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.SobolevW12
public import SteklovLean.ChartDeriv
public import SteklovLean.ChartTransport
public import SteklovLean.EuclideanClosable
public import SteklovLean.ChartDerivComp
public import SteklovLean.WeightedL2
public import Mathlib.Analysis.Convex.Measure
public import SteklovLean.W12Injective

@[expose] public section

/-!
# Closability of the gradient on a manifold

`SteklovLean.W12Injective` reduces injectivity of `W^{1,2}_δ → L²_δ` — that the Sobolev completion
consists of honest functions — to closability of the gradient, and settles it on the
one-dimensional witness.  This file assembles the general case out of the pieces built for it:

* `SteklovLean.EuclideanClosable` — the analytic heart, in a vector space;
* `SteklovLean.ChartDeriv` — the differential of a function on a manifold is the derivative of its
  coordinate representation;
* `SteklovLean.ChartTransport` — the Riemannian measure read in a chart, and its density bounded
  below on a compact;
* `SteklovLean.RiemannianGradient` — a covector is controlled, pointwise, by its components along
  the frame of a trivialization.

The organising observation is that **no `L²` space of sections is needed**.  Cauchyness in the
`W^{1,2}` seminorm makes the *scalars* `|∇fₙ|` Cauchy in `L²`, by the reverse triangle inequality
proved here; they therefore converge to a scalar `u`, and `bTerm fₙ → ‖u‖`.  Everything after that
is about showing `u = 0`, which is a local question.

## Main results

* `abs_dfNorm_sub_le` — the reverse triangle inequality for `|df|_g`.
* `cauchySeq_toLp_dfNorm`, `exists_limit_bTerm` — a sequence Cauchy in the `W^{1,2}` seminorm has
  `|∇fₙ|` Cauchy in `L²`, hence convergent, and `bTerm fₙ` converges to the norm of the limit.
* `fderivWithin_chart_eq_component` — in a chart the components of `df` along the frame are the
  partial derivatives of the coordinate representation.
* `compact_bad_set_null` — the limit vanishes on the interior of a compact piece of a chart.  This
  is where every piece is spent.
* `limit_eq_zero` — hence it vanishes on the manifold.
* `tendsto_bTerm_zero`, `gradClosable` — **the gradient is closable**.
* `injective_inclusionW12` — **hence `W^{1,2}_δ → L²_δ` is injective**: the Sobolev completion
  consists of honest functions.  This is the point `SteklovLean.SobolevW12` recorded as open.
-/

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold

noncomputable section

namespace SteklovLean.ClosableManifold

open SteklovLean SteklovLean.Pointwise SteklovLean.MS

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

/-! ## 1. The reverse triangle inequality -/

set_option linter.unusedSectionVars false in
/-- **The reverse triangle inequality for `|df|_g`.**  It is what makes the *scalar* sequence
`|∇fₙ|` Cauchy, and so lets the whole argument avoid an `L²` space of sections. -/
theorem abs_dfNorm_sub_le {f g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hg : MDifferentiable I 𝓘(ℝ, ℝ) g) (x : M) :
    |dfNorm I f x - dfNorm I g x| ≤ dfNorm I (f - g) x := by
  have hfg : MDifferentiable I 𝓘(ℝ, ℝ) (f - g) := hf.sub hg
  have hgf : MDifferentiable I 𝓘(ℝ, ℝ) (g - f) := hg.sub hf
  have h1 : dfNorm I f x ≤ dfNorm I (f - g) x + dfNorm I g x := by
    have hsum : ((f - g) + g : M → ℝ) = f := by
      funext y
      simp
    calc dfNorm I f x = dfNorm I ((f - g) + g) x := by rw [hsum]
      _ ≤ dfNorm I (f - g) x + dfNorm I g x := dfNorm_add_le I (hfg x) (hg x)
  have h2 : dfNorm I g x ≤ dfNorm I (f - g) x + dfNorm I f x := by
    have hsum : ((g - f) + f : M → ℝ) = g := by
      funext y
      simp
    have hneg : dfNorm I (g - f) x = dfNorm I (f - g) x := by
      have : (g - f : M → ℝ) = -(f - g) := by
        funext y
        simp
      rw [this, dfNorm_neg]
    calc dfNorm I g x = dfNorm I ((g - f) + f) x := by rw [hsum]
      _ ≤ dfNorm I (g - f) x + dfNorm I f x := dfNorm_add_le I (hgf x) (hf x)
      _ = dfNorm I (f - g) x + dfNorm I f x := by rw [hneg]
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-! ## 2. The scalars `|∇fₙ|` are Cauchy in `L²` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E) (rho : M → ℝ) (δ : ℝ)

set_option linter.unusedSectionVars false in
/-- the pointwise reverse triangle inequality, read as an `L²` bound -/
theorem eLpNorm_dfNorm_sub_le {f g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hg : MDifferentiable I 𝓘(ℝ, ℝ) g)
    (hm : AEStronglyMeasurable (dfNorm I f - dfNorm I g) (mu1 I μ b rho δ)) :
    eLpNorm (dfNorm I f - dfNorm I g) 2 (mu1 I μ b rho δ)
      ≤ eLpNorm (dfNorm I (f - g)) 2 (mu1 I μ b rho δ) := by
  refine eLpNorm_mono_real hm (fun x ↦ ?_)
  simpa using abs_dfNorm_sub_le I hf hg x

set_option linter.unusedSectionVars false in
/-- **A sequence Cauchy in the `W^{1,2}` seminorm has `|∇fₙ|` Cauchy in `L²`.**  This is the step
that replaces an `L²` space of sections: the object that converges is a scalar. -/
theorem cauchySeq_toLp_dfNorm {f : ℕ → M → ℝ}
    (hdiff : ∀ n, MDifferentiable I 𝓘(ℝ, ℝ) (f n))
    (hmem : ∀ n, MemLp (dfNorm I (f n)) 2 (mu1 I μ b rho δ))
    (hCauchy : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (eLpNorm (dfNorm I (f n - f m)) 2 (mu1 I μ b rho δ)).toReal < ε)
    (hsub : ∀ n m, MemLp (dfNorm I (f n - f m)) 2 (mu1 I μ b rho δ)) :
    CauchySeq (fun n ↦ (hmem n).toLp (dfNorm I (f n))) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hCauchy ε hε
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have hdist : dist ((hmem n).toLp (dfNorm I (f n))) ((hmem m).toLp (dfNorm I (f m)))
      = (eLpNorm (dfNorm I (f n) - dfNorm I (f m)) 2 (mu1 I μ b rho δ)).toReal := by
    rw [Lp.dist_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hmem n).coeFn_toLp, (hmem m).coeFn_toLp] with x h1 h2
    simp [h1, h2]
  rw [hdist]
  refine lt_of_le_of_lt ?_ (hN n hn m hm)
  refine ENNReal.toReal_mono ((hsub n m).eLpNorm_lt_top.ne) ?_
  exact eLpNorm_dfNorm_sub_le I μ b rho δ (hdiff n) (hdiff m)
    ((hmem n).aestronglyMeasurable.sub (hmem m).aestronglyMeasurable)

/-! ## 3. The limit exists, and the `b`-term converges to its norm -/

set_option linter.unusedSectionVars false in
/-- **The gradient norms converge, and the `b`-term of the seminorm converges to the norm of the
limit.**  After this the whole question is whether that limit is zero. -/
theorem exists_limit_bTerm {f : ℕ → M → ℝ}
    (hdiff : ∀ n, MDifferentiable I 𝓘(ℝ, ℝ) (f n))
    (hmem : ∀ n, MemLp (dfNorm I (f n)) 2 (mu1 I μ b rho δ))
    (hCauchy : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (eLpNorm (dfNorm I (f n - f m)) 2 (mu1 I μ b rho δ)).toReal < ε)
    (hsub : ∀ n m, MemLp (dfNorm I (f n - f m)) 2 (mu1 I μ b rho δ)) :
    ∃ U : Lp ℝ 2 (mu1 I μ b rho δ),
      Tendsto (fun n ↦ (hmem n).toLp (dfNorm I (f n))) atTop (𝓝 U) ∧
        Tendsto (fun n ↦ bTerm I μ b rho δ (f n)) atTop (𝓝 ‖U‖) := by
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_toLp_dfNorm I μ b rho δ hdiff hmem hCauchy hsub)
  refine ⟨U, hU, ?_⟩
  have hnorm : Tendsto (fun n ↦ ‖(hmem n).toLp (dfNorm I (f n))‖) atTop (𝓝 ‖U‖) :=
    hU.norm
  refine hnorm.congr (fun n ↦ ?_)
  rw [Lp.norm_toLp]
  rfl

/-! ## 4. The components of `df` in a chart

`HasContGrad` says the differential is represented by a *continuous* vector field.  Paired with the
frame of a trivialization that makes the components of `df` continuous, and by
`SteklovLean.ChartDerivComp` those components are the partial derivatives of the coordinate
representation — which is exactly the continuity hypothesis the localised Euclidean theorem asks
for. -/

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **The components of `df` along the chart frame are continuous.** -/
theorem continuousOn_component_manifold (x₀ : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eb : Module.Basis ι ℝ E) (i : ι) {f : M → ℝ} (hcg : HasContGrad I f) :
    ContinuousOn (fun p : M ↦ mvfderiv I f p
      (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p))
      (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet := by
  obtain ⟨-, X, hXcont, hXrep⟩ := hcg
  have h1 : ContinuousOn (fun p : M ↦ (inner ℝ (X p)
      (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p) : ℝ))
      (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet :=
    ContinuousOn.inner_bundle hXcont.continuousOn (continuousOn_frame _ eb i)
  refine h1.congr (fun p _ ↦ ?_)
  exact hXrep p _

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **and they are the partial derivatives of the coordinate representation.**  This is the
identity that lets the Euclidean closability theorem be applied inside a chart. -/
theorem fderivWithin_chart_eq_component (x₀ : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eb : Module.Basis ι ℝ E) (i : ι) {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    fderivWithin ℝ (f ∘ (extChartAt I x₀).symm) (range I) y (eb i)
      = mvfderiv I f ((extChartAt I x₀).symm y)
          (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i
            ((extChartAt I x₀).symm y)) := by
  have hp : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    have := (extChartAt I x₀).map_target hy
    rwa [extChartAt_source] at this
  have hy' : extChartAt I x₀ ((extChartAt I x₀).symm y) = y := (extChartAt I x₀).right_inv hy
  rw [ChartDeriv.frame_eq_chartFrame I eb i hp]
  have := ChartDerivComp.fderivWithin_comp_chart_apply I hp (hf _) (eb i)
  rw [hy'] at this
  exact this

/-! ## 5. The Euclidean hypotheses, on the honest part of a chart

The localised Euclidean theorem wants an **open** set on which the coordinate representation is
differentiable with continuous derivative.  The chart target is not open when the manifold has
corners, but its intersection with the interior of `range I` is — and the two differ by a null set,
since the frontier of a convex body is null for a Haar measure. -/

/-- the open part of a chart target: where `fderivWithin (range I)` is an honest `fderiv` -/
def chartU (x₀ : M) : Set E := (extChartAt I x₀).target ∩ interior (range I)

set_option linter.unusedSectionVars false in
theorem chartU_subset_target (x₀ : M) : chartU I x₀ ⊆ (extChartAt I x₀).target :=
  inter_subset_left

set_option linter.unusedSectionVars false in
theorem isOpen_chartU (x₀ : M) : IsOpen (chartU I x₀) := by
  have hEq : chartU I x₀ = (I.symm ⁻¹' (chartAt H x₀).target) ∩ interior (range I) := by
    rw [chartU, extChartAt_target]
    ext y
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, interior_subset h2⟩, h2⟩
  rw [hEq]
  exact ((chartAt H x₀).open_target.preimage I.continuous_symm).inter isOpen_interior

set_option linter.unusedSectionVars false in
theorem range_mem_nhds_of_mem_chartU {x₀ : M} {y : E} (hy : y ∈ chartU I x₀) : range I ∈ 𝓝 y :=
  mem_interior_iff_mem_nhds.mp hy.2

set_option linter.unusedSectionVars false in
/-- on the open part of the chart the coordinate representation is differentiable -/
theorem differentiableAt_comp_chart (x₀ : M) {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    {y : E} (hy : y ∈ chartU I x₀) :
    DifferentiableAt ℝ (f ∘ (extChartAt I x₀).symm) y := by
  have hp : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    have := (extChartAt I x₀).map_target (chartU_subset_target I x₀ hy)
    rwa [extChartAt_source] at this
  have hy' : extChartAt I x₀ ((extChartAt I x₀).symm y) = y :=
    (extChartAt I x₀).right_inv (chartU_subset_target I x₀ hy)
  have h := ChartDerivComp.hasFDerivWithinAt_comp_chart I hp (hf _)
  rw [hy'] at h
  exact h.differentiableWithinAt.differentiableAt (range_mem_nhds_of_mem_chartU I hy)

set_option linter.unusedSectionVars false in
/-- and continuous -/
theorem continuousOn_comp_chart (x₀ : M) {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) :
    ContinuousOn (f ∘ (extChartAt I x₀).symm) (chartU I x₀) :=
  (hf.continuous.comp_continuousOn (continuousOn_extChartAt_symm x₀)).mono
    (chartU_subset_target I x₀)

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- and its directional derivatives are continuous -/
theorem continuousOn_fderiv_comp_chart (x₀ : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eb : Module.Basis ι ℝ E) (i : ι) {f : M → ℝ} (hcg : HasContGrad I f) :
    ContinuousOn (fun y : E ↦ fderiv ℝ (f ∘ (extChartAt I x₀).symm) y (eb i)) (chartU I x₀) := by
  have hbase : ∀ y ∈ (extChartAt I x₀).target,
      (extChartAt I x₀).symm y ∈ (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet := by
    intro y hy
    show (extChartAt I x₀).symm y ∈ (chartAt H x₀).source
    have := (extChartAt I x₀).map_target hy
    rwa [extChartAt_source] at this
  have hcomp : ContinuousOn (fun y : E ↦ mvfderiv I f ((extChartAt I x₀).symm y)
      (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i ((extChartAt I x₀).symm y)))
      (extChartAt I x₀).target :=
    (continuousOn_component_manifold I x₀ eb i hcg).comp (continuousOn_extChartAt_symm x₀) hbase
  refine (hcomp.mono (chartU_subset_target I x₀)).congr (fun y hy ↦ ?_)
  rw [← fderivWithin_of_mem_nhds (range_mem_nhds_of_mem_chartU I hy)]
  exact fderivWithin_chart_eq_component I x₀ eb i hcg.1 (chartU_subset_target I x₀ hy)

/-! ## 6. A component is dominated by `|df|_g` -/

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **The component of `df` along a frame vector is dominated by `|df|_g`** times the length of
that vector.  With the length continuous on the base set, hence bounded on a compact, this is what
carries a bound on the `W^{1,2}` seminorm into a bound on the components in a chart. -/
theorem abs_component_le (x₀ : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eb : Module.Basis ι ℝ E) (i : ι) (f : M → ℝ) (p : M) :
    |mvfderiv I f p (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p)|
      ≤ dfNorm I f p * ‖frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p‖ := by
  rw [← Real.norm_eq_abs]
  exact (mvfderiv I f p).le_opNorm _

/-! ## 7. The coordinate representation as a function on the model space

To feed the Euclidean theorem the coordinate representation has to be a function on all of `E`,
globally measurable.  Extending by zero off the honest part of the chart does that, and changes
nothing on `chartU`, which is open — so derivatives there are unaffected. -/

/-- the coordinate representation of `g`, extended by zero off `chartU` -/
def chartRep (x₀ : M) (g : M → ℝ) : E → ℝ :=
  Set.indicator (chartU I x₀) (fun y ↦ g (chartPull I x₀ y))

set_option linter.unusedSectionVars false in
theorem chartRep_eq_of_mem (x₀ : M) (g : M → ℝ) {y : E} (hy : y ∈ chartU I x₀) :
    chartRep I x₀ g y = g ((extChartAt I x₀).symm y) := by
  rw [chartRep, Set.indicator_of_mem hy, chartPull_eqOn x₀ (chartU_subset_target I x₀ hy)]

set_option linter.unusedSectionVars false in
theorem measurable_chartRep (x₀ : M) {g : M → ℝ} (hg : Measurable g) :
    Measurable (chartRep I x₀ g) :=
  (hg.comp (measurable_chartPull x₀)).indicator (isOpen_chartU I x₀).measurableSet

set_option linter.unusedSectionVars false in
/-- on the open set `chartU` the extension is eventually equal to the honest composition -/
theorem chartRep_eventuallyEq (x₀ : M) (g : M → ℝ) {y : E} (hy : y ∈ chartU I x₀) :
    chartRep I x₀ g =ᶠ[𝓝 y] (g ∘ (extChartAt I x₀).symm) := by
  filter_upwards [(isOpen_chartU I x₀).mem_nhds hy] with z hz
  exact chartRep_eq_of_mem I x₀ g hz

set_option linter.unusedSectionVars false in
theorem differentiableAt_chartRep (x₀ : M) {g : M → ℝ} (hg : MDifferentiable I 𝓘(ℝ, ℝ) g)
    {y : E} (hy : y ∈ chartU I x₀) : DifferentiableAt ℝ (chartRep I x₀ g) y :=
  (differentiableAt_comp_chart I x₀ hg hy).congr_of_eventuallyEq
    (chartRep_eventuallyEq I x₀ g hy)

set_option linter.unusedSectionVars false in
theorem fderiv_chartRep (x₀ : M) (g : M → ℝ) {y : E} (hy : y ∈ chartU I x₀) :
    fderiv ℝ (chartRep I x₀ g) y = fderiv ℝ (g ∘ (extChartAt I x₀).symm) y :=
  (chartRep_eventuallyEq I x₀ g hy).fderiv_eq

set_option linter.unusedSectionVars false in
theorem continuousOn_chartRep (x₀ : M) {g : M → ℝ} (hg : MDifferentiable I 𝓘(ℝ, ℝ) g) :
    ContinuousOn (chartRep I x₀ g) (chartU I x₀) :=
  (continuousOn_comp_chart I x₀ hg).congr (fun _y hy ↦ chartRep_eq_of_mem I x₀ g hy)

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
theorem continuousOn_fderiv_chartRep (x₀ : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eb : Module.Basis ι ℝ E) (i : ι) {g : M → ℝ} (hcg : HasContGrad I g) :
    ContinuousOn (fun y : E ↦ fderiv ℝ (chartRep I x₀ g) y (eb i)) (chartU I x₀) :=
  (continuousOn_fderiv_comp_chart I x₀ eb i hcg).congr
    (fun y hy ↦ by rw [fderiv_chartRep I x₀ g hy])

/-! ## 8. The `L²` bound transported into the chart -/

set_option linter.unusedSectionVars false in
/-- **The `L²` mass of the coordinate representation on a compact is controlled by the weighted
`L²` mass on the manifold.**  Two constants: the Riemannian density and the weight, each bounded
below on the compact. -/
theorem lintegral_sq_chartRep_le (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {g : M → ℝ} (hg : Measurable g)
    {t : ℝ} (hwm : Measurable (wt rho t)) {c w : ℝ}
    (hlow : ∀ y ∈ K, ENNReal.ofReal c ≤ riemannianChartDensity I b x₀ y)
    (hwlow : ∀ y ∈ K, ENNReal.ofReal w ≤ wt rho t ((extChartAt I x₀).symm y)) :
    ENNReal.ofReal c * (ENNReal.ofReal w * ∫⁻ y, ‖chartRep I x₀ g y‖ₑ ^ (2:ℝ) ∂(μ.restrict K))
      ≤ ∫⁻ z, ‖g z‖ₑ ^ (2:ℝ)
          ∂((riemannianMeasure (M := M) I μ b).withDensity (wt rho t)) := by
  have hKt : K ⊆ (extChartAt I x₀).target := hKsub.trans (chartU_subset_target I x₀)
  have hFm : Measurable (fun z : M ↦ ‖g z‖ₑ ^ (2:ℝ)) := by fun_prop
  have hEq : ∫⁻ y, ‖chartRep I x₀ g y‖ₑ ^ (2:ℝ) ∂(μ.restrict K)
      = ∫⁻ y in K, ‖g ((extChartAt I x₀).symm y)‖ₑ ^ (2:ℝ) ∂μ := by
    refine setLIntegral_congr_fun hK.measurableSet (fun y hy ↦ ?_)
    rw [chartRep_eq_of_mem I x₀ g (hKsub hy)]
  rw [hEq]
  exact ChartTransport.lintegral_chart_le_univ I μ b x₀ hK hKt hFm hwm hlow hwlow

set_option linter.unusedSectionVars false in
/-- **the same, as an inequality between `L²` norms** — the form the pairing estimate consumes -/
theorem eLpNorm_chartRep_le (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {g : M → ℝ} (hg : Measurable g)
    {t : ℝ} (hwm : Measurable (wt rho t)) {c w : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hlow : ∀ y ∈ K, ENNReal.ofReal c ≤ riemannianChartDensity I b x₀ y)
    (hwlow : ∀ y ∈ K, ENNReal.ofReal w ≤ wt rho t ((extChartAt I x₀).symm y)) :
    eLpNorm (chartRep I x₀ g) 2 (μ.restrict K)
      ≤ (ENNReal.ofReal c * ENNReal.ofReal w)⁻¹ ^ ((2:ℝ)⁻¹)
        * eLpNorm g 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t)) := by
  have hkey := lintegral_sq_chartRep_le I μ b rho x₀ hK hKsub hg hwm hlow hwlow
  have hA0 : ENNReal.ofReal c * ENNReal.ofReal w ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le, hw, hc]
  have hAtop : ENNReal.ofReal c * ENNReal.ofReal w ≠ ⊤ := by
    simp [ENNReal.mul_eq_top]
  have hXle : (∫⁻ y, ‖chartRep I x₀ g y‖ₑ ^ (2:ℝ) ∂(μ.restrict K))
      ≤ (ENNReal.ofReal c * ENNReal.ofReal w)⁻¹
        * ∫⁻ z, ‖g z‖ₑ ^ (2:ℝ)
            ∂((riemannianMeasure (M := M) I μ b).withDensity (wt rho t)) := by
    calc (∫⁻ y, ‖chartRep I x₀ g y‖ₑ ^ (2:ℝ) ∂(μ.restrict K))
        = (ENNReal.ofReal c * ENNReal.ofReal w)⁻¹ * ((ENNReal.ofReal c * ENNReal.ofReal w)
            * ∫⁻ y, ‖chartRep I x₀ g y‖ₑ ^ (2:ℝ) ∂(μ.restrict K)) := by
          rw [ENNReal.inv_mul_cancel_left hA0 hAtop]
      _ ≤ (ENNReal.ofReal c * ENNReal.ofReal w)⁻¹ * _ := by
          gcongr
          rw [← mul_assoc] at hkey
          exact hkey
  have htwo : ((2:ℝ≥0∞)).toReal = 2 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (measurable_chartRep I x₀ hg).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable, htwo]
  calc (∫⁻ y, ‖chartRep I x₀ g y‖ₑ ^ (2:ℝ) ∂(μ.restrict K)) ^ (1 / (2:ℝ))
      ≤ ((ENNReal.ofReal c * ENNReal.ofReal w)⁻¹
          * ∫⁻ z, ‖g z‖ₑ ^ (2:ℝ)
              ∂((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))) ^ (1 / (2:ℝ)) := by
        exact ENNReal.rpow_le_rpow hXle (by norm_num)
    _ = (ENNReal.ofReal c * ENNReal.ofReal w)⁻¹ ^ ((2:ℝ)⁻¹)
        * (∫⁻ z, ‖g z‖ₑ ^ (2:ℝ)
            ∂((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))) ^ (1 / (2:ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
        norm_num

/-! ## 9. The pairing against a test function -/

set_option linter.unusedSectionVars false in
/-- **The pairing of the coordinate representation with a test function is controlled by the
weighted `L²` norm on the manifold.**  An *alternative* entry point: it is the test-function form
of the estimate, and the main chain does not use it — `tendsto_eLpNorm_compRep_zero` goes through
the `L²` form `EuclideanClosable.ae_eq_zero_of_tendsto_L2_of_isOpen` instead. -/
theorem abs_integral_chartRep_mul_le (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {g : M → ℝ} (hg : Measurable g)
    {t : ℝ} (hwm : Measurable (wt rho t))
    (hgmem : MemLp g 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t)))
    {φ : E → ℝ} (hφmem : MemLp φ 2 μ) (hφ0 : ∀ y, y ∉ K → φ y = 0)
    {c w : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hlow : ∀ y ∈ K, ENNReal.ofReal c ≤ riemannianChartDensity I b x₀ y)
    (hwlow : ∀ y ∈ K, ENNReal.ofReal w ≤ wt rho t ((extChartAt I x₀).symm y)) :
    |∫ y, chartRep I x₀ g y * φ y ∂μ|
      ≤ (((ENNReal.ofReal c * ENNReal.ofReal w)⁻¹ ^ ((2:ℝ)⁻¹)).toReal
          * (eLpNorm g 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))).toReal)
        * (eLpNorm φ 2 μ).toReal := by
  have hbound := eLpNorm_chartRep_le I μ b rho x₀ hK hKsub hg hwm hc hw hlow hwlow
  -- the integral lives on `K`
  have hres : ∫ y, chartRep I x₀ g y * φ y ∂μ
      = ∫ y, chartRep I x₀ g y * φ y ∂(μ.restrict K) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun y hy ↦ by rw [hφ0 y hy, mul_zero])).symm
  -- both factors are in `L²` of the restricted measure
  have hFmem : MemLp (chartRep I x₀ g) 2 (μ.restrict K) := by
    apply memLp_iff.mpr
    refine lt_of_le_of_lt hbound ?_
    refine ENNReal.mul_lt_top ?_ hgmem.eLpNorm_lt_top
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    simp [ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le, hw, hc]
  have hφres : MemLp φ 2 (μ.restrict K) := hφmem.restrict K
  rw [hres]
  refine le_trans (EuclideanClosable.abs_integral_mul_le hFmem hφres) ?_
  have hCne : ((ENNReal.ofReal c * ENNReal.ofReal w)⁻¹ ^ ((2:ℝ)⁻¹)) ≠ ⊤ := by
    refine (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_).ne
    simp [ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le, hw, hc]
  have h1 : (eLpNorm (chartRep I x₀ g) 2 (μ.restrict K)).toReal
      ≤ ((ENNReal.ofReal c * ENNReal.ofReal w)⁻¹ ^ ((2:ℝ)⁻¹)).toReal
        * (eLpNorm g 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))).toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hCne hgmem.eLpNorm_lt_top.ne) hbound
  have h2 : (eLpNorm φ 2 (μ.restrict K)).toReal ≤ (eLpNorm φ 2 μ).toReal :=
    ENNReal.toReal_mono hφmem.eLpNorm_lt_top.ne (eLpNorm_restrict_le φ 2 μ K)
  exact mul_le_mul h1 h2 ENNReal.toReal_nonneg (by positivity)

/-! ## 9b. Three general-purpose bricks -/

/-- **An `L²` domination turns a pointwise bound into a Cauchy sequence of `L²` classes.** -/
theorem cauchySeq_of_eLpNorm_bound {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {g : ℕ → X → ℝ} (hmem : ∀ n, MemLp (g n) 2 ν)
    {d : ℕ → ℕ → X → ℝ} (hd : ∀ n m, MemLp (d n m) 2 ν)
    (hle : ∀ n m, ∀ᵐ x ∂ν, |g n x - g m x| ≤ |d n m x|)
    (hCauchy : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (eLpNorm (d n m) 2 ν).toReal < ε) :
    CauchySeq (fun n ↦ (hmem n).toLp (g n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hCauchy ε hε
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have hdist : dist ((hmem n).toLp (g n)) ((hmem m).toLp (g m))
      = (eLpNorm (g n - g m) 2 ν).toReal := by
    rw [Lp.dist_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hmem n).coeFn_toLp, (hmem m).coeFn_toLp] with x h1 h2
    simp [h1, h2]
  rw [hdist]
  refine lt_of_le_of_lt ?_ (hN n hn m hm)
  refine ENNReal.toReal_mono ((hd n m).eLpNorm_lt_top).ne ?_
  refine eLpNorm_mono_ae ((hmem n).aestronglyMeasurable.sub (hmem m).aestronglyMeasurable) ?_
  filter_upwards [hle n m] with x hx
  simpa using hx

/-- **A continuous strictly positive weight is bounded below on a compact**, for any real power. -/
theorem exists_pos_le_wt {N : Type*} [TopologicalSpace N] {r : N → ℝ}
    (hcont : Continuous r) (hpos : ∀ x, 0 < r x) (t : ℝ) {K : Set N} (hK : IsCompact K) :
    ∃ w : ℝ, 0 < w ∧ ∀ z ∈ K, ENNReal.ofReal w ≤ wt r t z := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · have hc : Continuous fun x ↦ r x ^ t := hcont.rpow_const fun x ↦ Or.inl (hpos x).ne'
    obtain ⟨x₀, hx₀K, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    refine ⟨r x₀ ^ t, Real.rpow_pos_of_pos (hpos x₀) t, fun z hz ↦ ?_⟩
    rw [wt_eq_ofReal_rpow (hpos z) t]
    exact ENNReal.ofReal_le_ofReal (isMinOn_iff.mp hmin z hz)

set_option linter.unusedSectionVars false in
/-- **A null chart image means a null set on the manifold** — the direction that carries a null set
found in a chart back to `M`. -/
theorem riemannianMeasure_eq_zero_of_image_null (x : M) {s : Set M} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt H x).source) (hnull : μ (extChartAt I x '' s) = 0) :
    riemannianMeasure (M := M) I μ b s = 0 := by
  have hEq : riemannianMeasure (M := M) I μ b = SteklovLean.riemannianMeasure (M := M) I μ b := rfl
  rw [hEq, SteklovLean.riemannianMeasure_apply I μ b x hs hsub]
  exact setLIntegral_measure_zero _ _ hnull

set_option linter.unusedSectionVars false in
/-- and it stays null after multiplying by any density -/
theorem withDensity_eq_zero_of_image_null (x : M) (w : M → ℝ≥0∞) {s : Set M}
    (hs : MeasurableSet s) (hsub : s ⊆ (chartAt H x).source)
    (hnull : μ (extChartAt I x '' s) = 0) :
    (riemannianMeasure (M := M) I μ b).withDensity w s = 0 :=
  withDensity_absolutelyContinuous _ w
    (riemannianMeasure_eq_zero_of_image_null I μ b x hs hsub hnull)

/-! ## 10. The difference of components is the component of the difference -/

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **the components are linear in `f`** -/
theorem component_sub (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) (i : ι') {f g : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hg : MDifferentiable I 𝓘(ℝ, ℝ) g) (p : M) :
    mvfderiv I f p (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p)
      - mvfderiv I g p (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p)
      = mvfderiv I (f - g) p
          (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p) := by
  rw [mvfderiv_sub (hf p) (hg p)]
  rfl

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **hence the difference of two components is dominated by `|d(f-g)|_g`** times the length of the
frame vector — the domination that makes the components a Cauchy sequence. -/
theorem abs_component_sub_le (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) (i : ι') {f g : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hg : MDifferentiable I 𝓘(ℝ, ℝ) g) (p : M) :
    |mvfderiv I f p (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p)
        - mvfderiv I g p (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p)|
      ≤ dfNorm I (f - g) p
          * ‖frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p‖ := by
  rw [component_sub I x₀ eb i hf hg p]
  exact abs_component_le I x₀ eb i (f - g) p

/-! ## 11. The components in the chart, and their domination -/

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- the length of a frame vector is bounded on a compact piece of a chart -/
theorem exists_bound_norm_frame (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) (i : ι') {S : Set M} (hS : IsCompact S)
    (hSsub : S ⊆ (chartAt H x₀).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S,
      ‖frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p‖ ≤ C := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, le_rfl, fun p hp ↦ absurd hp (notMem_empty p)⟩
  have hcont : ContinuousOn
      (fun p ↦ ‖frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p‖) S :=
    (continuousOn_norm_frame _ eb i).mono hSsub
  obtain ⟨p₀, hp₀S, hp₀max⟩ := hS.exists_isMaxOn hSne hcont
  exact ⟨_, norm_nonneg _, fun p hp ↦ hp₀max hp⟩

/-- the `i`-th component of `dg` read in the chart at `x₀`, as a function on the model space -/
def compRep (x₀ : M) {ι' : Type*} (eb : Module.Basis ι' ℝ E) (i : ι') (g : M → ℝ) : E → ℝ :=
  fun y ↦ fderiv ℝ (chartRep I x₀ g) y (eb i)

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- on the honest part of the chart it is the component of `dg` along the frame -/
theorem compRep_eq (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) (i : ι') {g : M → ℝ} (hg : MDifferentiable I 𝓘(ℝ, ℝ) g)
    {y : E} (hy : y ∈ chartU I x₀) :
    compRep I x₀ eb i g y
      = mvfderiv I g ((extChartAt I x₀).symm y)
          (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i
            ((extChartAt I x₀).symm y)) := by
  rw [compRep, fderiv_chartRep I x₀ g hy,
    ← fderivWithin_of_mem_nhds (range_mem_nhds_of_mem_chartU I hy)]
  exact fderivWithin_chart_eq_component I x₀ eb i hg (chartU_subset_target I x₀ hy)

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **the domination in the chart**: on a compact piece, the difference of two components is
bounded by a constant times the transported `|d(f-g)|_g` -/
theorem abs_compRep_sub_le (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) (i : ι') {f g : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hg : MDifferentiable I 𝓘(ℝ, ℝ) g)
    {C : ℝ} {y : E} (hy : y ∈ chartU I x₀)
    (hC : ‖frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i
      ((extChartAt I x₀).symm y)‖ ≤ C) :
    |compRep I x₀ eb i f y - compRep I x₀ eb i g y|
      ≤ C * |chartRep I x₀ (dfNorm I (f - g)) y| := by
  rw [compRep_eq I x₀ eb i hf hy, compRep_eq I x₀ eb i hg hy,
    chartRep_eq_of_mem I x₀ _ hy]
  have h1 := abs_component_sub_le I x₀ eb i hf hg ((extChartAt I x₀).symm y)
  have h2 : |dfNorm I (f - g) ((extChartAt I x₀).symm y)|
      = dfNorm I (f - g) ((extChartAt I x₀).symm y) :=
    abs_of_nonneg (dfNorm_nonneg I _ _)
  rw [h2]
  refine h1.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hC (dfNorm_nonneg I _ _)

/-! ## 12. Membership in `L²` of a compact piece -/

set_option linter.unusedSectionVars false in
/-- the transported function is in `L²` of a compact piece of the chart -/
theorem memLp_chartRep (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {g : M → ℝ} (hg : Measurable g)
    {t : ℝ} (hwm : Measurable (wt rho t)) {c w : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hgmem : MemLp g 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t)))
    (hlow : ∀ y ∈ K, ENNReal.ofReal c ≤ riemannianChartDensity I b x₀ y)
    (hwlow : ∀ y ∈ K, ENNReal.ofReal w ≤ wt rho t ((extChartAt I x₀).symm y)) :
    MemLp (chartRep I x₀ g) 2 (μ.restrict K) := by
  apply memLp_iff.mpr
  refine lt_of_le_of_lt (eLpNorm_chartRep_le I μ b rho x₀ hK hKsub hg hwm hc hw hlow hwlow) ?_
  refine ENNReal.mul_lt_top ?_ hgmem.eLpNorm_lt_top
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  simp [ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le, hw, hc]

set_option linter.unusedSectionVars false in
theorem measurable_compRep (x₀ : M) {ι' : Type*} (eb : Module.Basis ι' ℝ E) (i : ι')
    {g : M → ℝ} : Measurable (compRep I x₀ eb i g) :=
  (ContinuousLinearMap.apply ℝ ℝ (eb i)).continuous.measurable.comp
    (measurable_fderiv ℝ (chartRep I x₀ g))

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **the component is in `L²` of a compact piece**, being dominated there by a constant times the
transported `|dg|_g` -/
theorem memLp_compRep (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) (i : ι') {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {g : M → ℝ} (hg : MDifferentiable I 𝓘(ℝ, ℝ) g) {C : ℝ}
    (hC : ∀ y ∈ K, ‖frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i
      ((extChartAt I x₀).symm y)‖ ≤ C)
    (hdom : MemLp (fun y ↦ C * chartRep I x₀ (dfNorm I g) y) 2 (μ.restrict K)) :
    MemLp (compRep I x₀ eb i g) 2 (μ.restrict K) := by
  refine MemLp.of_le hdom (measurable_compRep I x₀ eb i).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy
  have hyU : y ∈ chartU I x₀ := hKsub hy
  have h1 : compRep I x₀ eb i g y
      = mvfderiv I g ((extChartAt I x₀).symm y)
          (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i
            ((extChartAt I x₀).symm y)) := compRep_eq I x₀ eb i hg hyU
  have h2 : chartRep I x₀ (dfNorm I g) y = dfNorm I g ((extChartAt I x₀).symm y) :=
    chartRep_eq_of_mem I x₀ _ hyU
  have hnn : 0 ≤ dfNorm I g ((extChartAt I x₀).symm y) := dfNorm_nonneg I _ _
  have hCnn : 0 ≤ C := le_trans (norm_nonneg _) (hC y hy)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, h2,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ C * dfNorm I g ((extChartAt I x₀).symm y))]
  refine le_trans (abs_component_le I x₀ eb i g _) ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hC y hy) hnn

/-! ## 13. The components tend to zero in a chart

Everything the reduction needs is now in place, and this is where it is spent: on a compact piece
of a chart the components of `dfₙ` are Cauchy by the domination, hence converge; their limit is
zero by the localised Euclidean closability theorem; so the components tend to zero. -/

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **The components of `dfₙ` tend to zero in `L²` of the interior of a compact piece of a
chart.** -/
theorem tendsto_eLpNorm_compRep_zero (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) (i : ι') {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {C₀ : ℝ}
    {f : ℕ → M → ℝ} (hcg : ∀ n, HasContGrad I (f n))
    (hA : ∀ n, MemLp (chartRep I x₀ (f n)) 2 (μ.restrict K))
    (hD : ∀ n, MemLp (compRep I x₀ eb i (f n)) 2 (μ.restrict K))
    (hd : ∀ n m, MemLp (fun y ↦ C₀ * chartRep I x₀ (dfNorm I (f n - f m)) y) 2 (μ.restrict K))
    (hC₀ : ∀ y ∈ K, ‖frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i
      ((extChartAt I x₀).symm y)‖ ≤ C₀)
    (ha0 : Tendsto (fun n ↦ (eLpNorm (chartRep I x₀ (f n)) 2 (μ.restrict K)).toReal) atTop (𝓝 0))
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (eLpNorm (fun y ↦ C₀ * chartRep I x₀ (dfNorm I (f n - f m)) y) 2
        (μ.restrict K)).toReal < ε) :
    Tendsto (fun n ↦ (eLpNorm (compRep I x₀ eb i (f n)) 2
      (μ.restrict (interior K))).toReal) atTop (𝓝 0) := by
  classical
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hVsub : interior K ⊆ chartU I x₀ := interior_subset.trans hKsub
  have hfin : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have _ := hfin
  -- the components are Cauchy on `K`, hence converge there
  have hCau : CauchySeq (fun n ↦ (hD n).toLp (compRep I x₀ eb i (f n))) := by
    refine cauchySeq_of_eLpNorm_bound hD hd (fun n m ↦ ?_) hcauchy
    filter_upwards [ae_restrict_mem hKm] with y hy
    have hyU : y ∈ chartU I x₀ := hKsub hy
    have hb := abs_compRep_sub_le I x₀ eb i (hcg n).1 (hcg m).1 hyU (hC₀ y hy)
    refine hb.trans (le_of_eq ?_)
    have hCnn : 0 ≤ C₀ := le_trans (norm_nonneg _) (hC₀ y hy)
    have hnn : 0 ≤ chartRep I x₀ (dfNorm I (f n - f m)) y := by
      rw [chartRep_eq_of_mem I x₀ _ hyU]
      exact dfNorm_nonneg I _ _
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ C₀ * chartRep I x₀ (dfNorm I (f n - f m)) y),
      abs_of_nonneg hnn]
  obtain ⟨Xlp, hXlp⟩ := cauchySeq_tendsto_of_complete hCau
  set X : E → ℝ := fun y ↦ (Xlp : E → ℝ) y with hXdef
  have hXmem : MemLp X 2 (μ.restrict K) := Lp.memLp Xlp
  -- convergence of the components to `X`, in the raw `eLpNorm` form
  have hfX : Tendsto (fun n ↦ (eLpNorm (fun y ↦ compRep I x₀ eb i (f n) y - X y) 2
      (μ.restrict K)).toReal) atTop (𝓝 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.1 hXlp
    refine hnorm.congr (fun n ↦ ?_)
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hD n).toLp (compRep I x₀ eb i (f n))) Xlp,
      (hD n).coeFn_toLp] with y h1 h2
    rw [h1]
    simp [h2, hXdef]
  -- the localised Euclidean theorem: the limit vanishes on the open part
  have hXint0 : IntegrableOn X K μ := hXmem.integrable one_le_two
  have hXint : IntegrableOn X (interior K) μ := hXint0.mono_set interior_subset
  have hzero : ∀ᵐ y ∂μ, y ∈ interior K → X y = 0 :=
    EuclideanClosable.ae_eq_zero_of_tendsto_L2_of_isOpen isOpen_interior interior_subset
      (fun n y hy ↦ differentiableAt_chartRep I x₀ (hcg n).1 (hVsub hy))
      (fun n ↦ (continuousOn_chartRep I x₀ (hcg n).1).mono hVsub)
      (fun n ↦ (continuousOn_fderiv_chartRep I x₀ eb i (hcg n)).mono hVsub)
      hXint.locallyIntegrableOn hA hD hXmem ha0 hfX
  -- hence the components themselves tend to zero on the open part
  refine squeeze_zero (fun n ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hfX
  refine ENNReal.toReal_mono ((hD n).sub hXmem).eLpNorm_lt_top.ne ?_
  have hEq : eLpNorm (compRep I x₀ eb i (f n)) 2 (μ.restrict (interior K))
      = eLpNorm (fun y ↦ compRep I x₀ eb i (f n) y - X y) 2 (μ.restrict (interior K)) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [(ae_restrict_iff' (measurableSet_interior (s := K))).2 hzero] with y hy
    rw [hy, sub_zero]
  rw [hEq]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono interior_subset le_rfl)

/-! ## 14. From `L²` to almost everywhere, and the gradient norm -/

set_option linter.unusedSectionVars false in
/-- the sum of the absolute values of all the components -/
def sumComp (x₀ : M) {ι' : Type*} [Fintype ι'] (eb : Module.Basis ι' ℝ E) (g : M → ℝ) : E → ℝ :=
  fun y ↦ ∑ i, |compRep I x₀ eb i g y|

set_option linter.unusedSectionVars false in
/-- if every component tends to zero in `L²`, so does their sum of absolute values -/
theorem tendsto_eLpNorm_sumComp_zero (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) {ν : Measure E} {f : ℕ → M → ℝ}
    (h : ∀ i, Tendsto (fun n ↦ (eLpNorm (compRep I x₀ eb i (f n)) 2 ν).toReal) atTop (𝓝 0))
    (hfin : ∀ n i, eLpNorm (compRep I x₀ eb i (f n)) 2 ν ≠ ⊤) :
    Tendsto (fun n ↦ (eLpNorm (sumComp I x₀ eb (f n)) 2 ν).toReal) atTop (𝓝 0) := by
  classical
  have hbound : ∀ n, (eLpNorm (sumComp I x₀ eb (f n)) 2 ν).toReal
      ≤ ∑ i, (eLpNorm (compRep I x₀ eb i (f n)) 2 ν).toReal := by
    intro n
    have hmeas : ∀ i ∈ (Finset.univ : Finset ι'),
        AEStronglyMeasurable (fun y ↦ |compRep I x₀ eb i (f n) y|) ν :=
      fun i _ ↦ by
        have hm : Measurable (compRep I x₀ eb i (f n)) := measurable_compRep I x₀ eb i
        exact Continuous.comp_aestronglyMeasurable continuous_abs
          (Measurable.aestronglyMeasurable hm)
    have hsum : eLpNorm (sumComp I x₀ eb (f n)) 2 ν
        ≤ ∑ i, eLpNorm (fun y ↦ |compRep I x₀ eb i (f n) y|) 2 ν := by
      have hEq : sumComp I x₀ eb (f n)
          = ∑ i : ι', fun y ↦ |compRep I x₀ eb i (f n) y| := by
        funext y
        simp [sumComp]
      rw [hEq]
      exact eLpNorm_sum_le (by norm_num)
    have habs : ∀ i : ι', eLpNorm (fun y ↦ |compRep I x₀ eb i (f n) y|) 2 ν
        = eLpNorm (compRep I x₀ eb i (f n)) 2 ν := by
      intro i
      have : (fun y ↦ |compRep I x₀ eb i (f n) y|)
          = fun y ↦ ‖compRep I x₀ eb i (f n) y‖ := by
        funext y; rw [Real.norm_eq_abs]
      rw [this, eLpNorm_norm _ (measurable_compRep I x₀ eb i).aestronglyMeasurable]
    simp only [habs] at hsum
    rw [← ENNReal.toReal_sum (fun i _ ↦ hfin n i)]
    exact ENNReal.toReal_mono (by
      refine ENNReal.sum_ne_top.2 (fun i _ ↦ hfin n i)) hsum
  refine squeeze_zero (fun n ↦ ENNReal.toReal_nonneg) hbound ?_
  have : Tendsto (fun n ↦ ∑ i : ι', (eLpNorm (compRep I x₀ eb i (f n)) 2 ν).toReal) atTop
      (𝓝 (∑ i : ι', (0:ℝ))) := tendsto_finsetSum _ (fun i _ ↦ h i)
  simpa using this

set_option linter.unusedSectionVars false in
/-- **an `L²`-null sequence has an almost everywhere null subsequence** -/
theorem exists_seq_tendsto_ae_zero {ν : Measure E} {g : ℕ → E → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (g n) ν) (hfin : ∀ n, eLpNorm (g n) 2 ν ≠ ⊤)
    (h : Tendsto (fun n ↦ (eLpNorm (g n) 2 ν).toReal) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ y ∂ν, Tendsto (fun k ↦ g (ns k) y) atTop (𝓝 0) := by
  have h' : Tendsto (fun n ↦ eLpNorm (g n) 2 ν) atTop (𝓝 0) := by
    rw [← ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top]
    simpa using h
  have hsub : Tendsto (fun n ↦ eLpNorm (g n - fun _ ↦ (0:ℝ)) 2 ν) atTop (𝓝 0) := by
    refine h'.congr (fun n ↦ ?_)
    refine (eLpNorm_congr_ae ?_).symm
    filter_upwards with y
    simp
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hsub
  obtain ⟨ns, hmono, hae⟩ := hmeasure.exists_seq_tendsto_ae
  exact ⟨ns, hmono, hae⟩

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **at a point where all components vanish in the limit, so does `|dfₙ|_g`** -/
theorem tendsto_dfNorm_zero_of_tendsto_sumComp (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) {f : ℕ → M → ℝ} (hf : ∀ n, MDifferentiable I 𝓘(ℝ, ℝ) (f n))
    {y : E} (hy : y ∈ chartU I x₀)
    (h : Tendsto (fun n ↦ sumComp I x₀ eb (f n) y) atTop (𝓝 0)) :
    Tendsto (fun n ↦ dfNorm I (f n) ((extChartAt I x₀).symm y)) atTop (𝓝 0) := by
  classical
  set p : M := (extChartAt I x₀).symm y with hp
  have hbase : p ∈ (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet := by
    show p ∈ (chartAt H x₀).source
    have := (extChartAt I x₀).map_target (chartU_subset_target I x₀ hy)
    rwa [extChartAt_source] at this
  refine tendsto_norm_of_tendsto_components _ eb hbase (fun i ↦ ?_)
  have hdom : ∀ n, |compRep I x₀ eb i (f n) y| ≤ sumComp I x₀ eb (f n) y := by
    intro n
    exact Finset.single_le_sum (f := fun j ↦ |compRep I x₀ eb j (f n) y|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hzero : Tendsto (fun n ↦ compRep I x₀ eb i (f n) y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun n ↦ abs_nonneg _) hdom h
  refine hzero.congr (fun n ↦ ?_)
  exact compRep_eq I x₀ eb i (hf n) hy

/-! ## 15. The limit vanishes on a chart

Both convergences are packed into one nonnegative sequence, so a single subsequence converges
almost everywhere for both at once: the components vanish there, hence `|dfₙ|_g` does, hence the
limit it also converges to is zero. -/

/-- a general-purpose step, free of manifolds: two `L²`-null sequences add to an `L²`-null one -/
theorem tendsto_eLpNorm_add_zero {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {A B : ℕ → X → ℝ} (hA : ∀ n, Measurable (A n)) (hB : ∀ n, Measurable (B n))
    (hAfin : ∀ n, eLpNorm (A n) 2 ν ≠ ⊤) (hBfin : ∀ n, eLpNorm (B n) 2 ν ≠ ⊤)
    (hAto : Tendsto (fun n ↦ (eLpNorm (A n) 2 ν).toReal) atTop (𝓝 0))
    (hBto : Tendsto (fun n ↦ (eLpNorm (B n) 2 ν).toReal) atTop (𝓝 0)) :
    (∀ n, eLpNorm (fun x ↦ A n x + B n x) 2 ν ≠ ⊤) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ A n x + B n x) 2 ν).toReal) atTop (𝓝 0) := by
  have hle : ∀ n, eLpNorm (fun x ↦ A n x + B n x) 2 ν
      ≤ eLpNorm (A n) 2 ν + eLpNorm (B n) 2 ν := fun n ↦
    eLpNorm_add_le (by norm_num)
  have hfin : ∀ n, eLpNorm (fun x ↦ A n x + B n x) 2 ν ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hAfin n, hBfin n⟩) (hle n)
  refine ⟨hfin, ?_⟩
  refine squeeze_zero (g := fun n ↦ (eLpNorm (A n) 2 ν).toReal + (eLpNorm (B n) 2 ν).toReal)
    (fun n ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) (by simpa using hAto.add hBto)
  rw [← ENNReal.toReal_add (hAfin n) (hBfin n)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hAfin n, hBfin n⟩) (hle n)

set_option linter.unusedSectionVars false in
/-- **The limit of the gradient norms vanishes almost everywhere on a chart.**  The two
convergences are supplied already packed into one nonnegative sequence, and the measure is
arbitrary — in the application it is Lebesgue restricted to a compact piece of the chart. -/
theorem chartRep_limit_eq_zero (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) {V : Set E} (hVsub : V ⊆ chartU I x₀) {ν : Measure E}
    {f : ℕ → M → ℝ} (hf : ∀ n, MDifferentiable I 𝓘(ℝ, ℝ) (f n)) {U : M → ℝ}
    {Z : ℕ → E → ℝ}
    (hZeq : ∀ n y, Z n y = sumComp I x₀ eb (f n) y
      + |chartRep I x₀ (dfNorm I (f n)) y - chartRep I x₀ U y|)
    (hZmeas : ∀ n, Measurable (Z n)) (hZfin : ∀ n, eLpNorm (Z n) 2 ν ≠ ⊤)
    (hZto : Tendsto (fun n ↦ (eLpNorm (Z n) 2 ν).toReal) atTop (𝓝 0)) :
    ∀ᵐ y ∂ν, y ∈ V → chartRep I x₀ U y = 0 := by
  classical
  obtain ⟨ns, hmono, hae⟩ :=
    exists_seq_tendsto_ae_zero (ν := ν)
      (fun n ↦ Measurable.aestronglyMeasurable (hZmeas n)) hZfin hZto
  filter_upwards [hae] with y hy hyV
  have hyU : y ∈ chartU I x₀ := hVsub hyV
  have hAnn : ∀ k, 0 ≤ sumComp I x₀ eb (f (ns k)) y :=
    fun k ↦ Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  have hBnn : ∀ k, (0:ℝ) ≤ |chartRep I x₀ (dfNorm I (f (ns k))) y - chartRep I x₀ U y| :=
    fun k ↦ abs_nonneg _
  have hy' : Tendsto (fun k ↦ sumComp I x₀ eb (f (ns k)) y
      + |chartRep I x₀ (dfNorm I (f (ns k))) y - chartRep I x₀ U y|) atTop (𝓝 0) :=
    hy.congr (fun k ↦ hZeq (ns k) y)
  have hA0 : Tendsto (fun k ↦ sumComp I x₀ eb (f (ns k)) y) atTop (𝓝 0) :=
    squeeze_zero hAnn (fun k ↦ le_add_of_nonneg_right (hBnn k)) hy'
  have hB0 : Tendsto (fun k ↦ |chartRep I x₀ (dfNorm I (f (ns k))) y - chartRep I x₀ U y|)
      atTop (𝓝 0) := squeeze_zero hBnn (fun k ↦ le_add_of_nonneg_left (hAnn k)) hy'
  have hdf0 : Tendsto (fun k ↦ dfNorm I (f (ns k)) ((extChartAt I x₀).symm y)) atTop (𝓝 0) :=
    tendsto_dfNorm_zero_of_tendsto_sumComp I x₀ eb (f := fun k ↦ f (ns k))
      (fun k ↦ hf (ns k)) hyU hA0
  have hdf0' : Tendsto (fun k ↦ chartRep I x₀ (dfNorm I (f (ns k))) y) atTop (𝓝 0) :=
    hdf0.congr (fun k ↦ (chartRep_eq_of_mem I x₀ _ hyU).symm)
  have hlim : Tendsto (fun k ↦ chartRep I x₀ (dfNorm I (f (ns k))) y) atTop
      (𝓝 (chartRep I x₀ U y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hB0.congr (fun k ↦ ?_)
    rw [Real.norm_eq_abs]
  exact tendsto_nhds_unique hlim hdf0'

/-! ## 16. From every chart to the whole manifold -/

set_option linter.unusedSectionVars false in
/-- **the boundary of the model range is null** — so the corners a chart may have cost nothing -/
theorem measure_frontier_range_eq_zero : μ (frontier (range I)) = 0 :=
  _root_.Convex.addHaar_frontier μ (I.convex_range)

set_option linter.unusedSectionVars false in
/-- **a set whose chart image is null in every chart is null on the manifold** -/
theorem ae_eq_zero_of_chart_local {U : M → ℝ} (hUmeas : Measurable U) (w : M → ℝ≥0∞)
    (hloc : ∀ x₀ : M, μ (extChartAt I x₀ '' {z ∈ (chartAt H x₀).source | U z ≠ 0}) = 0) :
    ∀ᵐ z ∂((riemannianMeasure (M := M) I μ b).withDensity w), U z = 0 := by
  classical
  rw [ae_iff]
  refine measure_null_of_locally_null _ (fun x₀ hx₀ ↦ ?_)
  refine ⟨{z | ¬ U z = 0} ∩ (chartAt H x₀).source,
    inter_mem_nhdsWithin _ ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)), ?_⟩
  have hEq : {z | ¬ U z = 0} ∩ (chartAt H x₀).source
      = {z ∈ (chartAt H x₀).source | U z ≠ 0} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  rw [hEq]
  refine withDensity_eq_zero_of_image_null I μ b x₀ w ?_ (fun z hz ↦ hz.1) (hloc x₀)
  exact (chartAt H x₀).open_source.measurableSet.inter (hUmeas (measurableSet_singleton 0)).compl

set_option linter.unusedSectionVars false in
/-- **the chart image splits into the honest part and the boundary**, and the boundary is null, so
vanishing on `chartU` is enough -/
theorem image_null_of_chartU_null (x₀ : M) {U : M → ℝ}
    (h : μ {y ∈ chartU I x₀ | chartRep I x₀ U y ≠ 0} = 0) :
    μ (extChartAt I x₀ '' {z ∈ (chartAt H x₀).source | U z ≠ 0}) = 0 := by
  refine measure_mono_null (t := {y ∈ chartU I x₀ | chartRep I x₀ U y ≠ 0}
    ∪ frontier (range I)) ?_ (measure_union_null h (measure_frontier_range_eq_zero I μ))
  · rintro y ⟨z, ⟨hzs, hzU⟩, rfl⟩
    have hzt : z ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    have hyt : extChartAt I x₀ z ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hzt
    by_cases hyi : extChartAt I x₀ z ∈ interior (range I)
    · left
      refine ⟨⟨hyt, hyi⟩, ?_⟩
      rw [chartRep_eq_of_mem I x₀ U ⟨hyt, hyi⟩, (extChartAt I x₀).left_inv hzt]
      exact hzU
    · right
      have hr : extChartAt I x₀ z ∈ range I := extChartAt_target_subset_range x₀ hyt
      rw [I.isClosed_range.frontier_eq]
      exact ⟨hr, hyi⟩

set_option linter.unusedSectionVars false in
/-- **from every compact piece to the whole chart**: `E` is locally compact, so a point of the bad
set has a compact neighbourhood inside the chart, where the bad set is already known to be null -/
theorem chartU_null_of_compact_null (x₀ : M) {U : M → ℝ}
    (h : ∀ K : Set E, IsCompact K → K ⊆ chartU I x₀ →
      μ {y ∈ interior K | chartRep I x₀ U y ≠ 0} = 0) :
    μ {y ∈ chartU I x₀ | chartRep I x₀ U y ≠ 0} = 0 := by
  refine measure_null_of_locally_null _ (fun y hy ↦ ?_)
  obtain ⟨K, hK, hyK, hKsub⟩ := exists_compact_subset (isOpen_chartU I x₀) hy.1
  refine ⟨{y ∈ chartU I x₀ | chartRep I x₀ U y ≠ 0} ∩ interior K,
    inter_mem_nhdsWithin _ (isOpen_interior.mem_nhds hyK), ?_⟩
  refine measure_mono_null (t := {y ∈ interior K | chartRep I x₀ U y ≠ 0}) ?_ (h K hK hKsub)
  rintro z ⟨⟨-, hz2⟩, hz3⟩
  exact ⟨hz3, hz2⟩

/-! ## 17. Transporting a convergence into the chart -/

set_option linter.unusedSectionVars false in
/-- `chartRep` is linear in the function -/
theorem chartRep_sub (x₀ : M) (g h : M → ℝ) (y : E) :
    chartRep I x₀ g y - chartRep I x₀ h y = chartRep I x₀ (fun z ↦ g z - h z) y := by
  classical
  by_cases hy : y ∈ chartU I x₀
  · rw [chartRep, chartRep, chartRep, Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      Set.indicator_of_mem hy]
  · rw [chartRep, chartRep, chartRep, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy,
      Set.indicator_of_notMem hy, sub_zero]

set_option linter.unusedSectionVars false in
/-- **an `L²`-null sequence on the manifold is `L²`-null in the chart** -/
theorem tendsto_eLpNorm_chartRep_zero (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {g : ℕ → M → ℝ} (hg : ∀ n, Measurable (g n))
    {t : ℝ} (hwm : Measurable (wt rho t)) {c w : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hlow : ∀ y ∈ K, ENNReal.ofReal c ≤ riemannianChartDensity I b x₀ y)
    (hwlow : ∀ y ∈ K, ENNReal.ofReal w ≤ wt rho t ((extChartAt I x₀).symm y))
    (hmem : ∀ n, MemLp (g n) 2
      ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t)))
    (h : Tendsto (fun n ↦ (eLpNorm (g n) 2
      ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (chartRep I x₀ (g n)) 2 (μ.restrict K)).toReal) atTop (𝓝 0) := by
  set A : ℝ≥0∞ := (ENNReal.ofReal c * ENNReal.ofReal w)⁻¹ ^ ((2:ℝ)⁻¹) with hA
  have hAtop : A ≠ ⊤ := by
    refine (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_).ne
    simp [ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le, hw, hc]
  refine squeeze_zero (g := fun n ↦ A.toReal
    * (eLpNorm (g n) 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))).toReal)
    (fun n ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) ?_
  · rw [← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hAtop (hmem n).eLpNorm_lt_top.ne) ?_
    exact eLpNorm_chartRep_le I μ b rho x₀ hK hKsub (hg n) hwm hc hw hlow hwlow
  · simpa using h.const_mul A.toReal

set_option linter.unusedSectionVars false in
/-- the same for a doubly indexed family, in the Cauchy form -/
theorem cauchy_eLpNorm_chartRep (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {g : ℕ → ℕ → M → ℝ} (hg : ∀ n m, Measurable (g n m))
    {t : ℝ} (hwm : Measurable (wt rho t)) {c w : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hlow : ∀ y ∈ K, ENNReal.ofReal c ≤ riemannianChartDensity I b x₀ y)
    (hwlow : ∀ y ∈ K, ENNReal.ofReal w ≤ wt rho t ((extChartAt I x₀).symm y))
    (hmem : ∀ n m, MemLp (g n m) 2
      ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t)))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N, (eLpNorm (g n m) 2
      ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))).toReal < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (eLpNorm (fun y ↦ C₀ * chartRep I x₀ (g n m) y) 2 (μ.restrict K)).toReal < ε := by
  set A : ℝ≥0∞ := (ENNReal.ofReal c * ENNReal.ofReal w)⁻¹ ^ ((2:ℝ)⁻¹) with hA
  have hAtop : A ≠ ⊤ := by
    refine (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_).ne
    simp [ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le, hw, hc]
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / (C₀ + 1) / (A.toReal + 1)) (by positivity)
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have hscal : eLpNorm (fun y ↦ C₀ * chartRep I x₀ (g n m) y) 2 (μ.restrict K)
      = ENNReal.ofReal |C₀| * eLpNorm (chartRep I x₀ (g n m)) 2 (μ.restrict K) := by
    have h1 := eLpNorm_const_smul (c := C₀) (f := chartRep I x₀ (g n m)) (p := 2)
      (μ := μ.restrict K)
    have h2 : (fun y ↦ C₀ * chartRep I x₀ (g n m) y) = C₀ • chartRep I x₀ (g n m) := by
      funext y; simp
    rw [h2]
    simpa [Real.enorm_eq_ofReal_abs] using h1
  have hbase : (eLpNorm (chartRep I x₀ (g n m)) 2 (μ.restrict K)).toReal
      ≤ A.toReal * (eLpNorm (g n m) 2
        ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))).toReal := by
    rw [← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hAtop (hmem n m).eLpNorm_lt_top.ne) ?_
    exact eLpNorm_chartRep_le I μ b rho x₀ hK hKsub (hg n m) hwm hc hw hlow hwlow
  rw [hscal, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg hC₀]
  have hlt := hN n hn m hm
  have hAnn : (0:ℝ) ≤ A.toReal := ENNReal.toReal_nonneg
  have hstep : (eLpNorm (chartRep I x₀ (g n m)) 2 (μ.restrict K)).toReal
      < ε / (C₀ + 1) := by
    refine lt_of_le_of_lt hbase ?_
    calc A.toReal * (eLpNorm (g n m) 2 _).toReal
        ≤ A.toReal * (ε / (C₀ + 1) / (A.toReal + 1)) := by
          refine mul_le_mul_of_nonneg_left hlt.le hAnn
      _ < ε / (C₀ + 1) := by
          rw [mul_div_assoc']
          rw [div_lt_iff₀ (by positivity)]
          have hpos : 0 < ε / (C₀ + 1) := by positivity
          nlinarith
  calc C₀ * (eLpNorm (chartRep I x₀ (g n m)) 2 (μ.restrict K)).toReal
      ≤ C₀ * (ε / (C₀ + 1)) := mul_le_mul_of_nonneg_left hstep.le hC₀
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-! ## 18. The constants a compact piece supplies -/

set_option linter.unusedSectionVars false in
/-- **on a compact piece of a chart, both the Riemannian density and the weight are bounded below
by positive constants** -/
theorem exists_constants (x₀ : M) {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀)
    (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x) (t : ℝ) :
    ∃ c w : ℝ, 0 < c ∧ 0 < w ∧
      (∀ y ∈ K, ENNReal.ofReal c ≤ riemannianChartDensity I b x₀ y) ∧
      (∀ y ∈ K, ENNReal.ofReal w ≤ wt rho t ((extChartAt I x₀).symm y)) := by
  have hKt : K ⊆ (extChartAt I x₀).target := hKsub.trans (chartU_subset_target I x₀)
  obtain ⟨c, hc, hlow⟩ := ChartTransport.exists_pos_density_on_compact I b x₀ hK hKt
  have hKimg : IsCompact ((extChartAt I x₀).symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKt)
  obtain ⟨w, hw, hwlow⟩ := exists_pos_le_wt hrhoc hrhop t hKimg
  exact ⟨c, w, hc, hw, hlow, fun y hy ↦ hwlow _ ⟨y, hy, rfl⟩⟩

/-! ## 19. The bad set is null on every compact piece

Everything meets here.  The constants come from the compact, the memberships and the two
convergences are transported into the chart, the components are killed by the Euclidean theorem,
and the limit is killed by the pointwise argument. -/

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **The limit vanishes almost everywhere on the interior of a compact piece of a chart.** -/
theorem compact_bad_set_null (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀)
    (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x)
    {f : ℕ → M → ℝ} (hcg : ∀ n, HasContGrad I (f n)) (hfmeas : ∀ n, Measurable (f n))
    (hdmeas : ∀ n, Measurable (dfNorm I (f n)))
    (hsubmeas : ∀ n m, Measurable (dfNorm I (f n - f m)))
    {U : M → ℝ} (hUmeas : Measurable U)
    (hmem0 : ∀ n, MemLp (f n) 2 (mu0 I μ b rho δ))
    (hdmem : ∀ n, MemLp (dfNorm I (f n)) 2 (mu1 I μ b rho δ))
    (hmemsub : ∀ n m, MemLp (dfNorm I (f n - f m)) 2 (mu1 I μ b rho δ))
    (hdiffmem : ∀ n, MemLp (fun z ↦ dfNorm I (f n) z - U z) 2 (mu1 I μ b rho δ))
    (ha0 : Tendsto (fun n ↦ (eLpNorm (f n) 2 (mu0 I μ b rho δ)).toReal) atTop (𝓝 0))
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (eLpNorm (dfNorm I (f n - f m)) 2 (mu1 I μ b rho δ)).toReal < ε)
    (hUconv : Tendsto (fun n ↦ (eLpNorm (fun z ↦ dfNorm I (f n) z - U z) 2
      (mu1 I μ b rho δ)).toReal) atTop (𝓝 0)) :
    ∀ᵐ y ∂(μ.restrict (interior K)), y ∈ interior K → chartRep I x₀ U y = 0 := by
  classical
  have hwm0 : Measurable (wt rho (2 * δ)) := measurable_wt hrhoc.measurable _
  have hwm1 : Measurable (wt rho (2 * δ + 2)) := measurable_wt hrhoc.measurable _
  obtain ⟨c0, w0, hc0, hw0, hlow0, hwlow0⟩ :=
    exists_constants I b rho x₀ hK hKsub hrhoc hrhop (2 * δ)
  obtain ⟨c1, w1, hc1, hw1, hlow1, hwlow1⟩ :=
    exists_constants I b rho x₀ hK hKsub hrhoc hrhop (2 * δ + 2)
  have hKt : K ⊆ (extChartAt I x₀).target := hKsub.trans (chartU_subset_target I x₀)
  have hSc : IsCompact ((extChartAt I x₀).symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKt)
  have hSsub : (extChartAt I x₀).symm '' K ⊆ (chartAt H x₀).source := by
    rintro _ ⟨y, hy, rfl⟩
    have := (extChartAt I x₀).map_target (hKt hy)
    rwa [extChartAt_source] at this
  -- the transported facts for the `j = 0` term
  have hA : ∀ n, MemLp (chartRep I x₀ (f n)) 2 (μ.restrict K) := fun n ↦
    memLp_chartRep I μ b rho x₀ hK hKsub (hfmeas n) hwm0 hc0 hw0 (hmem0 n) hlow0 hwlow0
  have ha0' : Tendsto (fun n ↦ (eLpNorm (chartRep I x₀ (f n)) 2 (μ.restrict K)).toReal)
      atTop (𝓝 0) :=
    tendsto_eLpNorm_chartRep_zero I μ b rho x₀ hK hKsub hfmeas hwm0 hc0 hw0 hlow0 hwlow0
      hmem0 ha0
  -- the components tend to zero, one direction at a time
  have hcomp : ∀ i : ι', Tendsto (fun n ↦ (eLpNorm (compRep I x₀ eb i (f n)) 2
      (μ.restrict (interior K))).toReal) atTop (𝓝 0) := by
    intro i
    obtain ⟨C₀, hC₀nn, hC₀⟩ := exists_bound_norm_frame I x₀ eb i hSc hSsub
    have hC₀' : ∀ y ∈ K, ‖frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i
        ((extChartAt I x₀).symm y)‖ ≤ C₀ := fun y hy ↦ hC₀ _ ⟨y, hy, rfl⟩
    have hdom : ∀ n m, MemLp (fun y ↦ C₀ * chartRep I x₀ (dfNorm I (f n - f m)) y) 2
        (μ.restrict K) := fun n m ↦
      (memLp_chartRep I μ b rho x₀ hK hKsub (hsubmeas n m) hwm1 hc1 hw1 (hmemsub n m)
        hlow1 hwlow1).const_mul C₀
    have hD : ∀ n, MemLp (compRep I x₀ eb i (f n)) 2 (μ.restrict K) := fun n ↦
      memLp_compRep I μ x₀ eb i hK hKsub (hcg n).1 hC₀'
        ((memLp_chartRep I μ b rho x₀ hK hKsub (hdmeas n) hwm1 hc1 hw1 (hdmem n)
          hlow1 hwlow1).const_mul C₀)
    exact tendsto_eLpNorm_compRep_zero I μ x₀ eb i hK hKsub hcg hA hD hdom hC₀' ha0'
      (cauchy_eLpNorm_chartRep I μ b rho x₀ hK hKsub hsubmeas hwm1 hc1 hw1 hlow1 hwlow1
        hmemsub hC₀nn hcauchy)
  -- the components are in `L²` of the interior too
  have hDall : ∀ (i : ι') (n : ℕ), MemLp (compRep I x₀ eb i (f n)) 2 (μ.restrict K) := by
    intro i n
    obtain ⟨C₀, hC₀nn, hC₀⟩ := exists_bound_norm_frame I x₀ eb i hSc hSsub
    refine memLp_compRep I μ x₀ eb i hK hKsub (hcg n).1
      (fun y hy ↦ hC₀ _ ⟨y, hy, rfl⟩) ?_
    exact (memLp_chartRep I μ b rho x₀ hK hKsub (hdmeas n) hwm1 hc1 hw1 (hdmem n)
      hlow1 hwlow1).const_mul C₀
  have hcompfin : ∀ (n : ℕ) (i : ι'),
      eLpNorm (compRep I x₀ eb i (f n)) 2 (μ.restrict (interior K)) ≠ ⊤ := fun n i ↦
    ((hDall i n).mono_measure (Measure.restrict_mono interior_subset le_rfl)).eLpNorm_lt_top.ne
  -- the sum of the components
  have hAto := tendsto_eLpNorm_sumComp_zero I x₀ eb (ν := μ.restrict (interior K)) hcomp hcompfin
  have hAmem : ∀ n, MemLp (sumComp I x₀ eb (f n)) 2 (μ.restrict (interior K)) := by
    intro n
    have hEq : sumComp I x₀ eb (f n)
        = ∑ i : ι', fun y ↦ |compRep I x₀ eb i (f n) y| := by
      funext y; simp [sumComp]
    rw [hEq]
    refine memLp_finsetSum' _ (fun i _ ↦ ?_)
    refine MemLp.of_le ((hDall i n).mono_measure (Measure.restrict_mono interior_subset le_rfl))
      ?_ (Filter.Eventually.of_forall (fun y ↦ le_of_eq (by simp)))
    exact Continuous.comp_aestronglyMeasurable continuous_abs
      (Measurable.aestronglyMeasurable (measurable_compRep I x₀ eb i))
  have hAfin : ∀ n, eLpNorm (sumComp I x₀ eb (f n)) 2 (μ.restrict (interior K)) ≠ ⊤ :=
    fun n ↦ (hAmem n).eLpNorm_lt_top.ne
  -- the difference of the gradient norm and the limit
  have hBeq : ∀ n y, |chartRep I x₀ (dfNorm I (f n)) y - chartRep I x₀ U y|
      = |chartRep I x₀ (fun z ↦ dfNorm I (f n) z - U z) y| := fun n y ↦ by
    rw [chartRep_sub]
  have hBmemK : ∀ n, MemLp (chartRep I x₀ (fun z ↦ dfNorm I (f n) z - U z)) 2 (μ.restrict K) :=
    fun n ↦ memLp_chartRep I μ b rho x₀ hK hKsub ((hdmeas n).sub hUmeas) hwm1 hc1 hw1
      (hdiffmem n) hlow1 hwlow1
  have hBmem : ∀ n, MemLp (fun y ↦ |chartRep I x₀ (dfNorm I (f n)) y - chartRep I x₀ U y|) 2
      (μ.restrict (interior K)) := by
    intro n
    refine MemLp.of_le ((hBmemK n).mono_measure (Measure.restrict_mono interior_subset le_rfl))
      ?_ (Filter.Eventually.of_forall (fun y ↦ ?_))
    · exact Continuous.comp_aestronglyMeasurable continuous_abs
        (Measurable.aestronglyMeasurable
          ((measurable_chartRep I x₀ (hdmeas n)).sub (measurable_chartRep I x₀ hUmeas)))
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, hBeq n y]
  have hBfin : ∀ n, eLpNorm (fun y ↦ |chartRep I x₀ (dfNorm I (f n)) y - chartRep I x₀ U y|) 2
      (μ.restrict (interior K)) ≠ ⊤ := fun n ↦ (hBmem n).eLpNorm_lt_top.ne
  have hBto : Tendsto (fun n ↦ (eLpNorm (fun y ↦ |chartRep I x₀ (dfNorm I (f n)) y
      - chartRep I x₀ U y|) 2 (μ.restrict (interior K))).toReal) atTop (𝓝 0) := by
    have hbase := tendsto_eLpNorm_chartRep_zero I μ b rho x₀ hK hKsub
      (fun n ↦ (hdmeas n).sub hUmeas) hwm1 hc1 hw1 hlow1 hwlow1 hdiffmem hUconv
    refine squeeze_zero (fun n ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hbase
    refine ENNReal.toReal_mono (hBmemK n).eLpNorm_lt_top.ne ?_
    have hstep : eLpNorm (fun y ↦ |chartRep I x₀ (dfNorm I (f n)) y - chartRep I x₀ U y|) 2
        (μ.restrict (interior K))
        = eLpNorm (chartRep I x₀ (fun z ↦ dfNorm I (f n) z - U z)) 2
          (μ.restrict (interior K)) := by
      have h1 : (fun y ↦ |chartRep I x₀ (dfNorm I (f n)) y - chartRep I x₀ U y|)
          = fun y ↦ ‖chartRep I x₀ (fun z ↦ dfNorm I (f n) z - U z) y‖ := by
        funext y
        rw [Real.norm_eq_abs, hBeq n y]
      rw [h1, eLpNorm_norm _ ((hBmemK n).mono_measure (Measure.restrict_mono interior_subset le_rfl)).aestronglyMeasurable]
    rw [hstep]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono interior_subset le_rfl)
  -- glue and conclude
  have hAmeas : ∀ n, Measurable (sumComp I x₀ eb (f n)) := by
    intro n
    refine Finset.measurable_sum _ (fun i _ ↦ ?_)
    exact Measurable.comp (Continuous.measurable continuous_abs)
      (measurable_compRep I x₀ eb i)
  have hBmeas : ∀ n, Measurable
      (fun y ↦ |chartRep I x₀ (dfNorm I (f n)) y - chartRep I x₀ U y|) := fun n ↦
    Measurable.comp (Continuous.measurable continuous_abs)
      ((measurable_chartRep I x₀ (hdmeas n)).sub (measurable_chartRep I x₀ hUmeas))
  obtain ⟨hZfin, hZto⟩ := tendsto_eLpNorm_add_zero
    (A := fun n ↦ sumComp I x₀ eb (f n))
    (B := fun n y ↦ |chartRep I x₀ (dfNorm I (f n)) y - chartRep I x₀ U y|)
    hAmeas hBmeas hAfin hBfin hAto hBto
  exact chartRep_limit_eq_zero I x₀ eb (interior_subset.trans hKsub) (fun n ↦ (hcg n).1)
    (Z := fun n y ↦ sumComp I x₀ eb (f n) y
      + |chartRep I x₀ (dfNorm I (f n)) y - chartRep I x₀ U y|)
    (fun n y ↦ rfl) (fun n ↦ (hAmeas n).add (hBmeas n)) hZfin hZto

/-! ## 20. The limit vanishes on the manifold

The chain of §16 turns the compact statement into a global one: every compact piece of every chart,
then the whole chart, then the manifold. -/

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **The limit of the gradient norms is zero.**  This is closability, stated for the limit
produced by `exists_limit_bTerm`. -/
theorem limit_eq_zero {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E)
    (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x)
    {f : ℕ → M → ℝ} (hcg : ∀ n, HasContGrad I (f n)) (hfmeas : ∀ n, Measurable (f n))
    (hdmeas : ∀ n, Measurable (dfNorm I (f n)))
    (hsubmeas : ∀ n m, Measurable (dfNorm I (f n - f m)))
    {U : M → ℝ} (hUmeas : Measurable U)
    (hmem0 : ∀ n, MemLp (f n) 2 (mu0 I μ b rho δ))
    (hdmem : ∀ n, MemLp (dfNorm I (f n)) 2 (mu1 I μ b rho δ))
    (hmemsub : ∀ n m, MemLp (dfNorm I (f n - f m)) 2 (mu1 I μ b rho δ))
    (hdiffmem : ∀ n, MemLp (fun z ↦ dfNorm I (f n) z - U z) 2 (mu1 I μ b rho δ))
    (ha0 : Tendsto (fun n ↦ (eLpNorm (f n) 2 (mu0 I μ b rho δ)).toReal) atTop (𝓝 0))
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (eLpNorm (dfNorm I (f n - f m)) 2 (mu1 I μ b rho δ)).toReal < ε)
    (hUconv : Tendsto (fun n ↦ (eLpNorm (fun z ↦ dfNorm I (f n) z - U z) 2
      (mu1 I μ b rho δ)).toReal) atTop (𝓝 0)) :
    ∀ᵐ z ∂(mu1 I μ b rho δ), U z = 0 := by
  classical
  refine ae_eq_zero_of_chart_local I μ b hUmeas (wt rho (2 * δ + 2)) (fun x₀ ↦ ?_)
  refine image_null_of_chartU_null I μ x₀ ?_
  refine chartU_null_of_compact_null I μ x₀ (fun K hK hKsub ↦ ?_)
  have h := compact_bad_set_null I μ b rho δ x₀ eb hK hKsub hrhoc hrhop hcg hfmeas hdmeas
    hsubmeas hUmeas hmem0 hdmem hmemsub hdiffmem ha0 hcauchy hUconv
  rw [ae_iff] at h
  have hset : {y | ¬ (y ∈ interior K → chartRep I x₀ U y = 0)}
      = {y ∈ interior K | chartRep I x₀ U y ≠ 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, not_imp]
  rw [hset] at h
  have hSmeas : MeasurableSet {y ∈ interior K | chartRep I x₀ U y ≠ 0} :=
    measurableSet_interior.inter (measurable_chartRep I x₀ hUmeas
      (measurableSet_singleton 0)).compl
  rwa [Measure.restrict_apply hSmeas,
    Set.inter_eq_left.2 (fun y hy ↦ hy.1)] at h

/-! ## 21. Closability

The `b`-term of a sequence Cauchy in the seminorm whose `a`-term vanishes must vanish too. -/

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **The gradient is closable on a Riemannian manifold.**  If `fₙ` is Cauchy in the `W^{1,2}`
seminorm and tends to zero in `L²_δ`, then its gradient term tends to zero as well. -/
theorem tendsto_bTerm_zero {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E)
    (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x)
    {f : ℕ → M → ℝ} (hcg : ∀ n, HasContGrad I (f n)) (hfmeas : ∀ n, Measurable (f n))
    (hdmeas : ∀ n, Measurable (dfNorm I (f n)))
    (hsubmeas : ∀ n m, Measurable (dfNorm I (f n - f m)))
    (hmem0 : ∀ n, MemLp (f n) 2 (mu0 I μ b rho δ))
    (hdmem : ∀ n, MemLp (dfNorm I (f n)) 2 (mu1 I μ b rho δ))
    (hmemsub : ∀ n m, MemLp (dfNorm I (f n - f m)) 2 (mu1 I μ b rho δ))
    (ha0 : Tendsto (fun n ↦ (eLpNorm (f n) 2 (mu0 I μ b rho δ)).toReal) atTop (𝓝 0))
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (eLpNorm (dfNorm I (f n - f m)) 2 (mu1 I μ b rho δ)).toReal < ε) :
    Tendsto (fun n ↦ bTerm I μ b rho δ (f n)) atTop (𝓝 0) := by
  classical
  obtain ⟨U, hUlim, hbTerm⟩ :=
    exists_limit_bTerm I μ b rho δ (fun n ↦ (hcg n).1) hdmem hcauchy hmemsub
  -- the limit as a function, honestly measurable
  have hUmeas : Measurable ((U : M → ℝ)) := (Lp.stronglyMeasurable U).measurable
  have hUmem : MemLp ((U : M → ℝ)) 2 (mu1 I μ b rho δ) := Lp.memLp U
  have hdiffmem : ∀ n, MemLp (fun z ↦ dfNorm I (f n) z - (U : M → ℝ) z) 2
      (mu1 I μ b rho δ) := fun n ↦ (hdmem n).sub hUmem
  -- the convergence, in the raw `eLpNorm` form
  have hUconv : Tendsto (fun n ↦ (eLpNorm (fun z ↦ dfNorm I (f n) z - (U : M → ℝ) z) 2
      (mu1 I μ b rho δ)).toReal) atTop (𝓝 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.1 hUlim
    refine hnorm.congr (fun n ↦ ?_)
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hdmem n).toLp (dfNorm I (f n))) U,
      (hdmem n).coeFn_toLp] with z h1 h2
    rw [h1]
    simp [h2]
  -- the limit is zero, hence its norm is
  have hzero := limit_eq_zero I μ b rho δ eb hrhoc hrhop hcg hfmeas hdmeas hsubmeas hUmeas
    hmem0 hdmem hmemsub hdiffmem ha0 hcauchy hUconv
  have hnormzero : ‖U‖ = 0 := by
    rw [Lp.norm_def]
    have hE : eLpNorm ((U : M → ℝ)) 2 (mu1 I μ b rho δ) = 0 := by
      refine (eLpNorm_congr_ae (f := (U : M → ℝ)) (g := fun _ ↦ (0:ℝ)) ?_).trans eLpNorm_zero
      filter_upwards [hzero] with z hz
      exact hz
    rw [hE]
    simp
  rw [hnormzero] at hbTerm
  exact hbTerm

/-! ## 22. `GradClosable`, and hence injectivity

The last step: unpack `CauchySeq` on the carrier, feed everything to §21, and read off the
predicate `SteklovLean.W12Injective` asks for. -/

set_option linter.unusedSectionVars false in
/-- **the `b`-term of a difference is dominated by the distance on the carrier** -/
theorem bTerm_sub_le_dist (v w : C1dT I μ b rho δ) :
    bTerm I μ b rho δ (C1dT.fn I μ b rho δ v - C1dT.fn I μ b rho δ w) ≤ dist v w := by
  rw [dist_eq_norm, norm_C1dT, ← C1dT.fn_sub]
  exact l2pair_le_right (bTerm_nonneg I μ b rho δ _)

set_option linter.unusedSectionVars false in
/-- **`CauchySeq`, unpacked** into the epsilon statement §21 consumes -/
theorem eLpNorm_dfNorm_sub_lt_of_cauchySeq {v : ℕ → C1dT I μ b rho δ} (hv : CauchySeq v) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (eLpNorm (dfNorm I (C1dT.fn I μ b rho δ (v n) - C1dT.fn I μ b rho δ (v m))) 2
        (mu1 I μ b rho δ)).toReal < ε := by
  rw [Metric.cauchySeq_iff] at hv
  intro ε hε
  obtain ⟨N, hN⟩ := hv ε hε
  exact ⟨N, fun n hn m hm ↦
    lt_of_le_of_lt (bTerm_sub_le_dist I μ b rho δ (v n) (v m)) (hN n hn m hm)⟩

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **The gradient is closable**, in the form `SteklovLean.W12Injective` asks for. -/
theorem gradClosable {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E)
    (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    GradClosable I μ b rho δ := by
  classical
  intro v hv ha0
  set f : ℕ → M → ℝ := fun n ↦ C1dT.fn I μ b rho δ (v n) with hf
  have hcg : ∀ n, HasContGrad I (f n) := fun n ↦ C1dT.hasContGrad I μ b rho δ (v n)
  have hsubcg : ∀ n m, HasContGrad I (f n - f m) := by
    intro n m
    have := C1dT.hasContGrad I μ b rho δ (v n - v m)
    rwa [C1dT.fn_sub] at this
  have hfmeas : ∀ n, Measurable (f n) := fun n ↦ (hcg n).1.continuous.measurable
  have hdmeas : ∀ n, Measurable (dfNorm I (f n)) := fun n ↦ (hcg n).measurable_dfNorm I
  have hsubmeas : ∀ n m, Measurable (dfNorm I (f n - f m)) := fun n m ↦
    (hsubcg n m).measurable_dfNorm I
  have hmem0 : ∀ n, MemLp (f n) 2 (mu0 I μ b rho δ) := fun n ↦
    (C1dT.memW12 I μ b rho δ (v n)).1
  have hdmem : ∀ n, MemLp (dfNorm I (f n)) 2 (mu1 I μ b rho δ) := fun n ↦
    (C1dT.memW12 I μ b rho δ (v n)).2
  have hmemsub : ∀ n m, MemLp (dfNorm I (f n - f m)) 2 (mu1 I μ b rho δ) := by
    intro n m
    have := (C1dT.memW12 I μ b rho δ (v n - v m)).2
    rwa [C1dT.fn_sub] at this
  exact tendsto_bTerm_zero I μ b rho δ eb hrhoc hrhop hcg hfmeas hdmeas hsubmeas hmem0 hdmem
    hmemsub ha0 (eLpNorm_dfNorm_sub_lt_of_cauchySeq I μ b rho δ hv)

open SteklovLean.MS in
set_option linter.unusedSectionVars false in
/-- **The Sobolev completion consists of honest functions.**  The inclusion
`W^{1,2}_δ → L²_δ` is injective on any Riemannian manifold with a continuous strictly positive
weight — the point `SteklovLean.SobolevW12` recorded as open, and the reason the space it builds
is a space of functions rather than of formal limits. -/
theorem injective_inclusionW12 {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    Function.Injective (inclusionW12 I μ b rho δ) :=
  (injective_inclusionW12_iff_gradClosable I μ b rho δ).2
    (gradClosable I μ b rho δ eb hrhoc hrhop)

end SteklovLean.ClosableManifold

section AxiomCheck
/-- info: 'SteklovLean.ClosableManifold.abs_dfNorm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.abs_dfNorm_sub_le
/-- info: 'SteklovLean.ClosableManifold.cauchySeq_toLp_dfNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.cauchySeq_toLp_dfNorm
/-- info: 'SteklovLean.ClosableManifold.exists_limit_bTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.exists_limit_bTerm
/-- info: 'SteklovLean.ClosableManifold.continuousOn_component_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.continuousOn_component_manifold
/-- info: 'SteklovLean.ClosableManifold.fderivWithin_chart_eq_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.fderivWithin_chart_eq_component
/-- info: 'SteklovLean.ClosableManifold.isOpen_chartU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.isOpen_chartU
/-- info: 'SteklovLean.ClosableManifold.differentiableAt_comp_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.differentiableAt_comp_chart
/-- info: 'SteklovLean.ClosableManifold.continuousOn_fderiv_comp_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.continuousOn_fderiv_comp_chart
/-- info: 'SteklovLean.ClosableManifold.abs_component_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.abs_component_le
/-- info: 'SteklovLean.ClosableManifold.measurable_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.measurable_chartRep
/-- info: 'SteklovLean.ClosableManifold.differentiableAt_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.differentiableAt_chartRep
/-- info: 'SteklovLean.ClosableManifold.continuousOn_fderiv_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.continuousOn_fderiv_chartRep
/-- info: 'SteklovLean.ClosableManifold.lintegral_sq_chartRep_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.lintegral_sq_chartRep_le
/-- info: 'SteklovLean.ClosableManifold.eLpNorm_chartRep_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.eLpNorm_chartRep_le
/-- info: 'SteklovLean.ClosableManifold.abs_integral_chartRep_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.abs_integral_chartRep_mul_le
/-- info: 'SteklovLean.ClosableManifold.abs_component_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.abs_component_sub_le
/-- info: 'SteklovLean.ClosableManifold.cauchySeq_of_eLpNorm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.cauchySeq_of_eLpNorm_bound
/-- info: 'SteklovLean.ClosableManifold.exists_pos_le_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.exists_pos_le_wt
/-- info: 'SteklovLean.ClosableManifold.withDensity_eq_zero_of_image_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.withDensity_eq_zero_of_image_null
/-- info: 'SteklovLean.ClosableManifold.compRep_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.compRep_eq
/-- info: 'SteklovLean.ClosableManifold.abs_compRep_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.abs_compRep_sub_le
/-- info: 'SteklovLean.ClosableManifold.memLp_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.memLp_chartRep
/-- info: 'SteklovLean.ClosableManifold.memLp_compRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.memLp_compRep
/-- info: 'SteklovLean.ClosableManifold.tendsto_eLpNorm_compRep_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.tendsto_eLpNorm_compRep_zero
/-- info: 'SteklovLean.ClosableManifold.tendsto_eLpNorm_sumComp_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.tendsto_eLpNorm_sumComp_zero
/-- info: 'SteklovLean.ClosableManifold.exists_seq_tendsto_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.exists_seq_tendsto_ae_zero
/-- info: 'SteklovLean.ClosableManifold.tendsto_dfNorm_zero_of_tendsto_sumComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.tendsto_dfNorm_zero_of_tendsto_sumComp
/-- info: 'SteklovLean.ClosableManifold.tendsto_eLpNorm_add_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.tendsto_eLpNorm_add_zero
/-- info: 'SteklovLean.ClosableManifold.chartRep_limit_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.chartRep_limit_eq_zero
/-- info: 'SteklovLean.ClosableManifold.ae_eq_zero_of_chart_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.ae_eq_zero_of_chart_local
/-- info: 'SteklovLean.ClosableManifold.image_null_of_chartU_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.image_null_of_chartU_null
/-- info: 'SteklovLean.ClosableManifold.chartU_null_of_compact_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.chartU_null_of_compact_null
/-- info: 'SteklovLean.ClosableManifold.tendsto_eLpNorm_chartRep_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.tendsto_eLpNorm_chartRep_zero
/-- info: 'SteklovLean.ClosableManifold.cauchy_eLpNorm_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.cauchy_eLpNorm_chartRep
/-- info: 'SteklovLean.ClosableManifold.exists_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.exists_constants
/-- info: 'SteklovLean.ClosableManifold.compact_bad_set_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.compact_bad_set_null
/-- info: 'SteklovLean.ClosableManifold.limit_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.limit_eq_zero
/-- info: 'SteklovLean.ClosableManifold.tendsto_bTerm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.tendsto_bTerm_zero
/-- info: 'SteklovLean.ClosableManifold.eLpNorm_dfNorm_sub_lt_of_cauchySeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.eLpNorm_dfNorm_sub_lt_of_cauchySeq
/-- info: 'SteklovLean.ClosableManifold.gradClosable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.gradClosable
/-- info: 'SteklovLean.ClosableManifold.injective_inclusionW12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosableManifold.injective_inclusionW12
end AxiomCheck
