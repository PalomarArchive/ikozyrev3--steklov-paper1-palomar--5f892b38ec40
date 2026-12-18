module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidLiteralRegularEndDatum
public import SteklovLean.CurvedCollarGeometry
public import SteklovLean.ExteriorGraphCoordinateKernelWitness
public import SteklovLean.IntrinsicHessianTrace

@[expose] public section

/-!
# The literal minimal catenoid is a minimal immersion, and its coordinate carrier fields

## Scope and limitations (read before the results)

The companion modules built the literal minimal-catenoid exterior graph immersion
`catenoidLiteralImmersion : x ↦ (x, arccosh‖x‖)` over the neck-free exterior base
`positiveExteriorBase R = {R < ‖x‖ ∧ 1 < ‖x‖}` (`R > 1`), and its concrete
`C2RegularGraphEndDatum` with honest nonzero catenoidal constants
(`CatenoidLiteralRegularEndDatum`).  What was missing — the "global-minimality wall" named in that
module's docstring — is a proof that this immersion is a genuine **minimal** immersion, i.e. that
its mean-curvature vector vanishes at every point of the base.  Unlike the flat plane (whose second
fundamental form vanishes identically, `II = 0`), the catenoid has `II = O(r⁻²) ≠ 0`; only the
**trace** of `II` vanishes.  Proving that trace-vanishing is the minimal-surface-equation reduction
for the radial graph `z = arccosh‖x‖`.

The base is **neck-free**: every point has `‖x‖ > R > 1`, so on the whole base the neck-cutoff
height equals the literal catenoid `arccosh‖·‖`, which is genuinely minimal there.  No minimality
is faked on the neck; the neck is simply not part of the manifold.

## What is proved here

* `mse_arcosh` — the **minimal-surface-equation reduction**: for the scalar radial profile the
  metric-trace of the graph Hessian, `2·ρ'(s) + (4·ρ''(s)·s² + 2·ρ'(s)·s)/(s + 4·ρ'(s)²·s²)`,
  vanishes for `ρ(s) = arccosh√s`, `s = ‖x‖² > 1`.  This is the catenoid `div(x/‖x‖²) = 0`.
* `catPullbackInner_eq` — the induced metric of the exterior graph is `⟪v,w⟫ + Df(v)·Df(w)`.
* `catenoid_pointwiseSecondFundamentalForm_coe` — the pointwise second fundamental form of the
  graph immersion, coerced to ambient space, is the scalar graph Hessian times a fixed normal
  vector `ν = normalComponent (Lce (0,1))`.
* `catenoidGraph_isMinimalImmersion` — **the literal minimal-catenoid immersion is minimal**.
* `catenoidCoordinateKernelPackage`, `catenoidCoordinateCarrierFields`,
  `catenoidCoordinateCarrierFields_lap_xco_eq_zero` — the resulting Paper-1 coordinate carrier
  fields (ledger field 1 `lap` and field 13 `xco`) of the **catenoidal** surface, with the
  Laplacian annihilating each carrier coordinate, mirroring `flatCoordinateCarrierFields` but on
  genuinely curved geometry with `|II| = O(r⁻²) ≠ 0`.

No ledger row is promoted: fields 1/13 are already `proved`; this replaces the *flat* witness of the
carrier interface with a genuinely *catenoidal* one.
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold RealInnerProductSpace InnerProductSpace

noncomputable section

namespace SteklovLean.CatenoidGraphMinimal

open SteklovLean
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionLeviCivita
open SteklovLean.ImmersionMinimalCoordinates
open SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionPointwiseSecondFundamentalForm
open SteklovLean.ImmersionSecondFundamentalFormSymmetry
open SteklovLean.ImmersionGaussFormula
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.MinimalCoordinateTrace
open SteklovLean.IntrinsicHessianTrace
open SteklovLean.CurvedCollarGeometry
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndSmoothParametrization
open SteklovLean.ExteriorGraphImmersionWitness
open SteklovLean.ExteriorGraphLiteralEndWitness
open SteklovLean.CatenoidLiteralWitness
open SteklovLean.CatenoidLiteralRegularEndDatum
open SteklovLean.CatenoidArccoshAsymptotics
open SteklovLean.RegularEndCoordinateGlobalAssembly
open SteklovLean.RegularEndCoordinateAutomaticAssembly
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.RegularEndGraphTransportConstructor
open SteklovLean.RegularEndGraphTransitionVolume
open SteklovLean.ExteriorGraphEndIdentificationWitness
open SteklovLean.SecondOrderPre
open SteklovLean.Paper1CoordinateCarrierAdapter

set_option linter.style.haveILetI false

/-- The planar base `ℝ²` with its `L²` inner-product norm. -/
abbrev Base := WithLp 2 (ℝ × ℝ)

/-! ## Section 1. The scalar radial profile `ρ(s) = arccosh √s` and the minimal-surface equation -/

/-- The scalar radial profile: `ρ(s) = arccosh √s`, so that `arccosh ‖x‖ = ρ(‖x‖²)`. -/
def arcoshSqrt (s : ℝ) : ℝ := Real.arcosh (Real.sqrt s)

/-- The first derivative `ρ'(s) = 1/(2√(s²−s))`. -/
def arcoshD1 (s : ℝ) : ℝ := (2 * Real.sqrt (s ^ 2 - s))⁻¹

/-- The second derivative `ρ''(s) = −(2s−1)/(4(s²−s)√(s²−s))`. -/
def arcoshD2 (s : ℝ) : ℝ := -(2 * s - 1) / (4 * (s ^ 2 - s) * Real.sqrt (s ^ 2 - s))

theorem sqSub_pos {s : ℝ} (hs : 1 < s) : 0 < s ^ 2 - s := by nlinarith

theorem arcoshD1_pos {s : ℝ} (hs : 1 < s) : 0 < arcoshD1 s := by
  have := sqSub_pos hs
  rw [arcoshD1]; positivity

/-- `ρ = arccosh √·` has derivative `ρ'(s) = arcoshD1 s` on `s > 1`. -/
theorem hasDerivAt_arcoshSqrt {s : ℝ} (hs : 1 < s) :
    HasDerivAt arcoshSqrt (arcoshD1 s) s := by
  have hs0 : 0 < s := lt_trans one_pos hs
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s :=
    Real.hasDerivAt_sqrt (ne_of_gt hs0)
  have hsq1 : 1 < Real.sqrt s := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) hs
  have harc : HasDerivAt Real.arcosh ((Real.sqrt ((Real.sqrt s) ^ 2 - 1))⁻¹) (Real.sqrt s) :=
    Real.hasDerivAt_arcosh (Set.mem_Ioi.mpr hsq1)
  have hc := harc.comp s hsqrt
  have hval : (Real.sqrt ((Real.sqrt s) ^ 2 - 1))⁻¹ * (1 / (2 * Real.sqrt s)) = arcoshD1 s := by
    rw [Real.sq_sqrt hs0.le, arcoshD1]
    have hfac : s ^ 2 - s = (s - 1) * s := by ring
    rw [hfac, Real.sqrt_mul (by nlinarith : (0 : ℝ) ≤ s - 1) s]
    have h1 : 0 < Real.sqrt (s - 1) := Real.sqrt_pos.mpr (by linarith)
    have h2 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    field_simp
  exact hval ▸ hc

/-- `ρ'` has derivative `ρ''(s) = arcoshD2 s` on `s > 1`. -/
theorem hasDerivAt_arcoshD1 {s : ℝ} (hs : 1 < s) :
    HasDerivAt arcoshD1 (arcoshD2 s) s := by
  have hs0 : 0 < s := lt_trans one_pos hs
  have husqpos : 0 < s ^ 2 - s := sqSub_pos hs
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have h2 : HasDerivAt (fun t : ℝ => t) (1 : ℝ) s := hasDerivAt_id s
  have hu : HasDerivAt (fun t : ℝ => t ^ 2 - t) (2 * s - 1) s := h1.sub h2
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 - t))
      ((2 * s - 1) / (2 * Real.sqrt (s ^ 2 - s))) s := hu.sqrt (ne_of_gt husqpos)
  have hg := hsqrt.const_mul (2 : ℝ)
  have hgne : (2 * Real.sqrt (s ^ 2 - s)) ≠ 0 := by positivity
  have hinv := hg.inv hgne
  have hq : (0 : ℝ) < Real.sqrt (s ^ 2 - s) := Real.sqrt_pos.mpr husqpos
  have hq2 : Real.sqrt (s ^ 2 - s) ^ 2 = s ^ 2 - s := Real.sq_sqrt husqpos.le
  set q := Real.sqrt (s ^ 2 - s) with hqdef
  have hqne : q ≠ 0 := ne_of_gt hq
  have hDeq : -(2 * ((2 * s - 1) / (2 * q))) / (2 * q) ^ 2 = arcoshD2 s := by
    rw [arcoshD2, ← hqdef, show s ^ 2 - s = q ^ 2 from hq2.symm]
    field_simp
    ring
  rw [← hDeq]
  exact hinv

/-- **The minimal-surface equation of the catenoid graph.**  The metric-trace of the graph Hessian
at `s = ‖x‖² > 1`,
`2·ρ'(s) + (4·ρ''(s)·s² + 2·ρ'(s)·s)/(s + 4·ρ'(s)²·s²)`, vanishes for `ρ = arccosh√·`.
This is the catenoid's `div(x/‖x‖²) = 0`. -/
theorem mse_arcosh {s : ℝ} (hs : 1 < s) :
    2 * arcoshD1 s +
      (4 * arcoshD2 s * s ^ 2 + 2 * arcoshD1 s * s) /
        (s + 4 * arcoshD1 s ^ 2 * s ^ 2) = 0 := by
  have hs0 : 0 < s := lt_trans one_pos hs
  have husqpos : 0 < s ^ 2 - s := sqSub_pos hs
  set q := Real.sqrt (s ^ 2 - s) with hqdef
  have hq : 0 < q := Real.sqrt_pos.mpr husqpos
  have hq2 : q ^ 2 = s ^ 2 - s := Real.sq_sqrt husqpos.le
  have hD1 : arcoshD1 s = (2 * q)⁻¹ := by rw [arcoshD1, ← hqdef]
  have hD2 : arcoshD2 s = -(2 * s - 1) / (4 * q ^ 2 * q) := by
    rw [arcoshD2, ← hqdef, hq2]
  have hNne : s + 4 * (2 * q)⁻¹ ^ 2 * s ^ 2 ≠ 0 := by
    have : 0 < s + 4 * (2 * q)⁻¹ ^ 2 * s ^ 2 := by positivity
    exact ne_of_gt this
  rw [hD1, hD2]
  have hsq2 : s * q ^ 2 + s ^ 2 ≠ 0 := by positivity
  field_simp
  nlinarith [hq2, hq, hs0, husqpos]

/-! ## Section 2. The induced metric of the exterior graph immersion -/

/-- The differential of the open-subtype inclusion is the identity. -/
theorem mfderiv_positiveExteriorBase_val_eq_id {R : ℝ} (x : positiveExteriorBase R) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    mfderiv positiveExteriorGraphModel positiveExteriorGraphModel
        (Subtype.val : positiveExteriorBase R → Base) x
      = ContinuousLinearMap.id ℝ (TangentSpace positiveExteriorGraphModel x) := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : positiveExteriorGraphModel.Boundaryless :=
    inferInstanceAs (modelWithCornersSelf ℝ Base).Boundaryless
  have hmdiff : MDifferentiableAt positiveExteriorGraphModel positiveExteriorGraphModel
      (Subtype.val : positiveExteriorBase R → Base) x :=
    (positiveExteriorBaseSubtypePartialDiffeomorph R).mdifferentiableAt (by norm_num)
      (Set.mem_univ x)
  rw [hmdiff.mfderiv]
  set c := extChartAt positiveExteriorGraphModel x x with hc
  have hpt : ∀ z ∈ (extChartAt positiveExteriorGraphModel x).target,
      writtenInExtChartAt positiveExteriorGraphModel positiveExteriorGraphModel x
        (Subtype.val : positiveExteriorBase R → Base) z = z := by
    intro z hz
    show ((extChartAt positiveExteriorGraphModel x).symm z : Base) = z
    have := (extChartAt positiveExteriorGraphModel x).right_inv hz
    simpa [positiveExteriorGraphModel] using this
  have htarget : (extChartAt positiveExteriorGraphModel x).target ∈ nhds c :=
    extChartAt_target_mem_nhds x
  have hwritten : writtenInExtChartAt positiveExteriorGraphModel positiveExteriorGraphModel x
      (Subtype.val : positiveExteriorBase R → Base)
        =ᶠ[nhdsWithin c (range positiveExteriorGraphModel)] (id : Base → Base) :=
    Filter.eventuallyEq_of_mem (Filter.mem_inf_of_left htarget) (fun z hz => hpt z hz)
  have hxpt : writtenInExtChartAt positiveExteriorGraphModel positiveExteriorGraphModel x
      (Subtype.val : positiveExteriorBase R → Base) c = id c :=
    hpt c (mem_extChartAt_target x)
  rw [Filter.EventuallyEq.fderivWithin_eq hwritten hxpt]
  rw [fderivWithin_id (positiveExteriorGraphModel.uniqueDiffOn _ (by
    simp [positiveExteriorGraphModel]))]
  rfl

/-- **The induced metric of the exterior graph immersion** is the graph pullback metric
`⟪v,w⟫ + Df(v)·Df(w)`. -/
theorem catPullbackInner_eq {R : ℝ} {f : Base → ℝ} (hf : ContDiff ℝ 2 f)
    (x : positiveExteriorBase R)
    (v w : letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
      TangentSpace positiveExteriorGraphModel x) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    pullbackInner (exteriorGraphC2Immersion hf) x v w
      = graphPullbackMetric (fderiv ℝ f x.1) v w := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  have hΘ : ∀ u : TangentSpace positiveExteriorGraphModel x,
      ((tangentToPositiveExteriorGraphBase x.1).comp
        (mfderiv positiveExteriorGraphModel positiveExteriorGraphModel
          (Subtype.val : positiveExteriorBase R → Base) x)) u = (u : Base) := by
    intro u
    rw [ContinuousLinearMap.comp_apply, mfderiv_positiveExteriorBase_val_eq_id x]
    rfl
  rw [show pullbackInner (exteriorGraphC2Immersion hf) x v w
      = firstFundamentalForm (exteriorGraphC2Immersion hf) x v w from rfl]
  rw [SteklovLean.CurvedCollarGeometry.firstFundamentalForm_exteriorGraph hf x v w]
  rw [hΘ v, hΘ w]

/-! ## Section 3. The second fundamental form of the graph as `Hessian · ν` -/

/-- The fixed-chart representative of the graph immersion is `z ↦ Lce (z, f z)` near the chart
centre. -/
theorem graph_immersionInChart_eventuallyEq {R : ℝ} {f : Base → ℝ} (hf : ContDiff ℝ 2 f)
    (c : positiveExteriorBase R) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    immersionInChart (exteriorGraphC2Immersion hf) c
      =ᶠ[nhds (extChartAt positiveExteriorGraphModel c c)] (fun z : Base => Lce (z, f z)) := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : positiveExteriorGraphModel.Boundaryless :=
    inferInstanceAs (modelWithCornersSelf ℝ Base).Boundaryless
  have htarget : (extChartAt positiveExteriorGraphModel c).target ∈
      nhds (extChartAt positiveExteriorGraphModel c c) := extChartAt_target_mem_nhds c
  filter_upwards [htarget] with z hz
  have hval : (((extChartAt positiveExteriorGraphModel c).symm z : positiveExteriorBase R) :
      Base) = z := by
    have hright := (extChartAt positiveExteriorGraphModel c).right_inv hz
    simpa [positiveExteriorGraphModel] using hright
  show (exteriorGraphC2Immersion hf).toFun ((extChartAt positiveExteriorGraphModel c).symm z)
      = Lce (z, f z)
  change positiveExteriorGraphAmbient3 f
      ((extChartAt positiveExteriorGraphModel c).symm z) = Lce (z, f z)
  rw [positiveExteriorGraphAmbient3_eq_Lce, hval]

/-- The derivative of the graph map `y ↦ Lce (y, f y)`. -/
theorem hasFDerivAt_graphLce {f : Base → ℝ} (hf : ContDiff ℝ 2 f) (z : Base) :
    HasFDerivAt (fun y : Base => Lce (y, f y))
      ((Lce : (Base × ℝ) →L[ℝ] Ambient3).comp
        ((ContinuousLinearMap.id ℝ Base).prod (fderiv ℝ f z))) z := by
  have hfz : HasFDerivAt f (fderiv ℝ f z) z :=
    (hf.differentiable (by norm_num) z).hasFDerivAt
  have hpair : HasFDerivAt (fun y : Base => (y, f y))
      ((ContinuousLinearMap.id ℝ Base).prod (fderiv ℝ f z)) z :=
    (hasFDerivAt_id z).prodMk hfz
  exact (Lce : (Base × ℝ) →L[ℝ] Ambient3).hasFDerivAt.comp z hpair

/-- The range of the self-model is everything. -/
theorem range_model_eq_univ :
    Set.range positiveExteriorGraphModel = (Set.univ : Set Base) := by
  simp [positiveExteriorGraphModel]

/-- **The Hessian slice of the graph immersion.**  The second chart-derivative slice entering the
pointwise second fundamental form is the ambient image `Lce (0, D²f)` of the scalar Hessian. -/
theorem graph_sndFDeriv_slice {R : ℝ} {f : Base → ℝ} (hf : ContDiff ℝ 2 f)
    (c : positiveExteriorBase R) (Y X : Base) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    fderivWithin ℝ
        (fun z => fderivWithin ℝ (immersionInChart (exteriorGraphC2Immersion hf) c)
          (Set.range positiveExteriorGraphModel) z Y)
        (Set.range positiveExteriorGraphModel) (extChartAt positiveExteriorGraphModel c c) X
      = Lce (0, iteratedFDeriv ℝ 2 f (extChartAt positiveExteriorGraphModel c c) ![X, Y]) := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : positiveExteriorGraphModel.Boundaryless :=
    inferInstanceAs (modelWithCornersSelf ℝ Base).Boundaryless
  set x₀ := extChartAt positiveExteriorGraphModel c c with hx₀
  rw [range_model_eq_univ]
  simp only [fderivWithin_univ]
  -- the fixed-chart map agrees with the graph map near `x₀`
  have hEq := graph_immersionInChart_eventuallyEq hf c
  -- differentiate through the eventual equality
  have hfderiv : (fun z => fderiv ℝ (immersionInChart (exteriorGraphC2Immersion hf) c) z Y)
      =ᶠ[nhds x₀] (fun z => fderiv ℝ (fun y : Base => Lce (y, f y)) z Y) := by
    filter_upwards [hEq.eventuallyEq_nhds] with z hz
    rw [Filter.EventuallyEq.fderiv_eq hz]
  rw [Filter.EventuallyEq.fderiv_eq hfderiv]
  -- the graph-map first derivative in the direction `Y`
  have hHf : (fun z => fderiv ℝ (fun y : Base => Lce (y, f y)) z Y)
      = (fun z => Lce (Y, fderiv ℝ f z Y)) := by
    funext z
    rw [(hasFDerivAt_graphLce hf z).fderiv]
    rfl
  rw [hHf]
  -- differentiate `z ↦ Lce (Y, fderiv f z Y)`
  have hslice_diff : DifferentiableAt ℝ (fun z : Base => fderiv ℝ f z Y) x₀ := by
    have hc : DifferentiableAt ℝ (fderiv ℝ f) x₀ :=
      (hf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact hc.clm_apply (differentiableAt_const _)
  have hpair2 : HasFDerivAt (fun z : Base => (Y, fderiv ℝ f z Y))
      ((0 : Base →L[ℝ] Base).prod (fderiv ℝ (fun z : Base => fderiv ℝ f z Y) x₀)) x₀ := by
    have h0 : HasFDerivAt (fun _ : Base => Y) (0 : Base →L[ℝ] Base) x₀ :=
      (hasFDerivAt_const Y x₀)
    exact h0.prodMk hslice_diff.hasFDerivAt
  have hcomp : HasFDerivAt (fun z : Base => Lce (Y, fderiv ℝ f z Y))
      ((Lce : (Base × ℝ) →L[ℝ] Ambient3).comp
        ((0 : Base →L[ℝ] Base).prod (fderiv ℝ (fun z : Base => fderiv ℝ f z Y) x₀))) x₀ :=
    (Lce : (Base × ℝ) →L[ℝ] Ambient3).hasFDerivAt.comp x₀ hpair2
  rw [hcomp.fderiv]
  -- unfold the application and identify the slice with `iteratedFDeriv`
  have hIt : fderiv ℝ (fun z : Base => fderiv ℝ f z Y) x₀ X
      = iteratedFDeriv ℝ 2 f x₀ ![X, Y] := by
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    exact fderiv_fderiv_flip hf.contDiffAt
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply]
  rw [hIt]
  rfl

/-- The fixed normal vector `ν = normalComponent (Lce (0,1))` of the graph immersion. -/
def graphNormalVector {R : ℝ} {f : Base → ℝ} (hf : ContDiff ℝ 2 f) (c : positiveExteriorBase R) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    Ambient3 :=
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  normalComponent (exteriorGraphC2Immersion hf) c (Lce (0, 1))

/-- **The pointwise second fundamental form of the graph immersion, in ambient space, is the scalar
Hessian times the fixed normal vector.** -/
theorem catenoid_pointwiseSecondFundamentalForm_coe {R : ℝ} {f : Base → ℝ} (hf : ContDiff ℝ 2 f)
    (p : positiveExteriorBase R)
    (Y X : letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
      TangentSpace positiveExteriorGraphModel p) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    ((pointwiseSecondFundamentalForm (exteriorGraphC2Immersion hf) p Y X : Ambient3))
      = (iteratedFDeriv ℝ 2 f (extChartAt positiveExteriorGraphModel p p) ![X, Y]) •
          graphNormalVector hf p := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  haveI : IsManifold positiveExteriorGraphModel 2 (positiveExteriorBase R) := by infer_instance
  haveI : IsManifold positiveExteriorGraphModel 1 (positiveExteriorBase R) := by infer_instance
  rw [pointwiseSecondFundamentalForm_apply, pointwiseSecondFundamentalFormNormalRaw_coe]
  unfold pointwiseSecondFundamentalFormRaw SteklovLean.ImmersionGaussFormula.secondFundamentalForm
  change (normalComponent (exteriorGraphC2Immersion hf) p)
    (ambientPushforwardDifferential (exteriorGraphC2Immersion hf) (tangentExtension p Y) p X) = _
  rw [ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv (exteriorGraphC2Immersion hf) p Y]
  refine (congrArg (normalComponent (exteriorGraphC2Immersion hf) p)
    (graph_sndFDeriv_slice hf p Y X)).trans ?_
  rw [show (Lce (0, iteratedFDeriv ℝ 2 f (extChartAt positiveExteriorGraphModel p p) ![X, Y]))
      = (iteratedFDeriv ℝ 2 f (extChartAt positiveExteriorGraphModel p p) ![X, Y]) • Lce (0, 1) from by
    rw [← map_smul]; congr 1; simp [Prod.smul_mk]]
  rw [map_smul]
  rfl

/-! ## Section 4. The metric trace of the graph Hessian and minimality -/

/-- A `90°` rotation on the planar base. -/
def rot90 (v : Base) : Base :=
  WithLp.toLp 2 (-(WithLp.ofLp v).2, (WithLp.ofLp v).1)

theorem inner_rot90_self (v : Base) : ⟪v, rot90 v⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply]
  simp only [rot90, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  ring

theorem norm_rot90 (v : Base) : ‖rot90 v‖ = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (rot90 v)), ← Real.sqrt_sq (norm_nonneg v)]
  congr 1
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [rot90, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  ring

/-- The Euclidean inner product of the base as a genuine `ℝ`-bilinear continuous map. -/
def euclB : Base →L[ℝ] Base →L[ℝ] ℝ := innerSL ℝ

@[simp] theorem euclB_apply (v w : Base) : euclB v w = ⟪v, w⟫_ℝ := rfl

/-- The scalar Hessian bilinear form of the radial catenoid profile at a base point. -/
def sform (x0 : Base) (s : ℝ) : Base →L[ℝ] Base →L[ℝ] ℝ :=
  (4 * arcoshD2 s) • (innerSL ℝ x0).smulRight (innerSL ℝ x0) + (2 * arcoshD1 s) • euclB

theorem sform_apply (x0 : Base) (s : ℝ) (v w : Base) :
    sform x0 s v w = 4 * arcoshD2 s * (⟪x0, v⟫_ℝ * ⟪x0, w⟫_ℝ) + 2 * arcoshD1 s * ⟪v, w⟫_ℝ := by
  simp only [sform, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, euclB_apply, smul_eq_mul]

/-- The catenoid height is eventually the radial profile of the squared norm. -/
theorem catenoidHeight_eventuallyEq {R : ℝ} (hR : 1 < R) (p : positiveExteriorBase R) :
    catenoidLiteralHeight R =ᶠ[nhds (p : Base)] (fun z : Base => arcoshSqrt (‖z‖ ^ 2)) := by
  have hset : {z : Base | R < ‖z‖} ∈ nhds (p : Base) :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds p.2.1
  filter_upwards [hset] with z hz
  rw [catenoidLiteralHeight_eq_of_lt hR hz, arcoshSqrt, Real.sqrt_sq (norm_nonneg z)]

/-- **The gradient of the catenoid height.** `Df(v) = 2·ρ'(‖x‖²)·⟪x, v⟫`. -/
theorem catFDeriv_apply {R : ℝ} (hR : 1 < R) (p : positiveExteriorBase R) (v : Base) :
    fderiv ℝ (catenoidLiteralHeight R) (p : Base) v
      = 2 * arcoshD1 (‖(p : Base)‖ ^ 2) * ⟪(p : Base), v⟫_ℝ := by
  have hp1 : 1 < ‖(p : Base)‖ := lt_trans hR p.2.1
  have hs1 : 1 < ‖(p : Base)‖ ^ 2 := by nlinarith [hp1, norm_nonneg (p : Base)]
  rw [(catenoidHeight_eventuallyEq hR p).fderiv_eq]
  rw [(hasFDerivAt_comp_normSq (hasDerivAt_arcoshSqrt hs1)).fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- **The diagonal graph Hessian is the scalar bilinear form `sform`.** -/
theorem catenoid_iteratedFDeriv_eq_sform {R : ℝ} (hR : 1 < R) (p : positiveExteriorBase R)
    (v w : Base) :
    iteratedFDeriv ℝ 2 (catenoidLiteralHeight R) (p : Base) ![v, w]
      = sform (p : Base) (‖(p : Base)‖ ^ 2) v w := by
  have hp1 : 1 < ‖(p : Base)‖ := lt_trans hR p.2.1
  have hs1 : 1 < ‖(p : Base)‖ ^ 2 := by nlinarith [hp1, norm_nonneg (p : Base)]
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (catenoidHeight_eventuallyEq hR p) 2).eq_of_nhds]
  have hC2 : ContDiffAt ℝ 2 (fun z : Base => arcoshSqrt (‖z‖ ^ 2)) (p : Base) := by
    have hfun : (fun z : Base => arcoshSqrt (‖z‖ ^ 2)) = (fun z : Base => Real.arcosh ‖z‖) := by
      funext z; rw [arcoshSqrt, Real.sqrt_sq (norm_nonneg z)]
    rw [hfun]
    exact (contDiffOn_arcosh_norm (E := Base)).contDiffAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hp1)
  have hρ : ∀ᶠ y in nhds (p : Base), HasDerivAt arcoshSqrt (arcoshD1 (‖y‖ ^ 2)) (‖y‖ ^ 2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp1] with y hy
    exact hasDerivAt_arcoshSqrt (by nlinarith [hy, norm_nonneg y] : 1 < ‖y‖ ^ 2)
  have hD1 : HasDerivAt arcoshD1 (arcoshD2 (‖(p : Base)‖ ^ 2)) (‖(p : Base)‖ ^ 2) :=
    hasDerivAt_arcoshD1 hs1
  rw [iteratedFDeriv_two_comp_normSq hC2 hρ hD1 ![v, w], sform_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-! ## Section 5. Minimality of the literal catenoid immersion -/

set_option maxHeartbeats 4000000 in
/-- **The literal minimal-catenoid immersion is a minimal immersion.**  Its mean-curvature vector
vanishes at every point of the neck-free exterior base: the trace of its second fundamental form
is the minimal-surface equation of the radial graph `z = arccosh‖x‖`, which vanishes. -/
theorem catenoidGraph_isMinimalImmersion {R : ℝ} (hR : 1 < R) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    IsMinimalImmersion (catenoidLiteralImmersion hR) finrank_graphBase := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  haveI : IsManifold positiveExteriorGraphModel 2 (positiveExteriorBase R) :=
    (positiveExteriorBase_isManifold R).of_le (by norm_num)
  haveI : IsManifold positiveExteriorGraphModel 1 (positiveExteriorBase R) :=
    (positiveExteriorBase_isManifold R).of_le (by norm_num)
  intro p
  have hf : ContDiff ℝ 2 (catenoidLiteralHeight R) := contDiff_catenoidLiteralHeight hR
  show pointwiseMeanCurvature (exteriorGraphC2Immersion hf) finrank_graphBase p = 0
  let gg := pullbackContMDiffRiemannianMetric (exteriorGraphC2Immersion (R := R) hf)
  letI : RiemannianBundle
      (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
    ⟨gg.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Base
      (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
    ⟨gg.inner, gg.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : FiniteDimensional ℝ (TangentSpace positiveExteriorGraphModel p) :=
    VectorBundle.finiteDimensional ℝ Base (TangentSpace positiveExteriorGraphModel) p
  letI : CompleteSpace (TangentSpace positiveExteriorGraphModel p) :=
    FiniteDimensional.complete ℝ (TangentSpace positiveExteriorGraphModel p)
  set s : ℝ := ‖(p : Base)‖ ^ 2 with hsdef
  set β := SecondOrderPre.pointwiseOrthonormalBasisFin2 positiveExteriorGraphModel
    finrank_graphBase p with hβdef
  -- the euclidean Hessian form rebundled as a genuine tangent-space bilinear map
  let idTB : TangentSpace positiveExteriorGraphModel p →L[ℝ] Base :=
    LinearMap.toContinuousLinearMap
      (LinearMap.id : TangentSpace positiveExteriorGraphModel p →ₗ[ℝ] Base)
  have hidTB : ∀ v : TangentSpace positiveExteriorGraphModel p, idTB v = (v : Base) := fun _ => rfl
  have hp1 : 1 < ‖(p : Base)‖ := lt_trans hR p.2.1
  have hx0pos : (0 : ℝ) < ‖(p : Base)‖ := lt_trans one_pos hp1
  have hs1 : 1 < s := by rw [hsdef]; nlinarith [hp1, norm_nonneg (p : Base)]
  have hs0 : (0 : ℝ) < s := lt_trans one_pos hs1
  have hx0x0 : ⟪(p : Base), (p : Base)⟫_ℝ = s := by rw [hsdef, real_inner_self_eq_norm_sq]
  have hbridge : ∀ (a b : TangentSpace positiveExteriorGraphModel p),
      inner ℝ a b = pullbackInner (exteriorGraphC2Immersion hf) p a b := fun _ _ => rfl
  -- the graph metric read through the euclidean data
  have hPB : ∀ (v w : Base), pullbackInner (exteriorGraphC2Immersion hf) p v w
      = ⟪v, w⟫_ℝ + fderiv ℝ (catenoidLiteralHeight R) (p : Base) v
          * fderiv ℝ (catenoidLiteralHeight R) (p : Base) w := by
    intro v w
    rw [catPullbackInner_eq hf p v w, graphPullbackMetric_apply]
  -- bilinearity helpers (proved through the euclidean route to avoid tangent/base smul clashes)
  have hscale : ∀ (a b : ℝ) (v w : Base),
      pullbackInner (exteriorGraphC2Immersion hf) p (a • v) (b • w)
        = a * b * pullbackInner (exteriorGraphC2Immersion hf) p v w := by
    intro a b v w
    rw [hPB, hPB, real_inner_smul_left, real_inner_smul_right,
      catFDeriv_apply hR p (a • v), catFDeriv_apply hR p (b • w), catFDeriv_apply hR p v,
      catFDeriv_apply hR p w, real_inner_smul_right, real_inner_smul_right]
    ring
  have hsform_smul : ∀ (a b : ℝ) (v w : Base),
      sform (p : Base) s (a • v) (b • w) = a * b * sform (p : Base) s v w := by
    intro a b v w
    rw [sform_apply, sform_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
    ring
  -- the graph metric at the base point
  have hNeq : pullbackInner (exteriorGraphC2Immersion hf) p (p : Base) (p : Base)
      = s + 4 * arcoshD1 s ^ 2 * s ^ 2 := by
    rw [catPullbackInner_eq hf p (p : Base) (p : Base), graphPullbackMetric_apply, hx0x0,
      catFDeriv_apply hR p (p : Base), hx0x0, ← hsdef]; ring
  set N : ℝ := s + 4 * arcoshD1 s ^ 2 * s ^ 2 with hNdef
  have hNpos : 0 < N := by have := arcoshD1_pos hs1; positivity
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  -- rotated vector facts
  have hrot_inner : ⟪(p : Base), rot90 (p : Base)⟫_ℝ = 0 := inner_rot90_self (p : Base)
  have hrot_inner2 : ⟪rot90 (p : Base), (p : Base)⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hrot_inner
  have hrot_self : ⟪rot90 (p : Base), rot90 (p : Base)⟫_ℝ = s := by
    rw [real_inner_self_eq_norm_sq, norm_rot90, ← hsdef]
  have hPBrot : pullbackInner (exteriorGraphC2Immersion hf) p (rot90 (p : Base)) (rot90 (p : Base))
      = s := by
    rw [catPullbackInner_eq hf p (rot90 (p : Base)) (rot90 (p : Base)), graphPullbackMetric_apply,
      hrot_self, catFDeriv_apply hR p (rot90 (p : Base)), hrot_inner]; ring
  have hPBcross : pullbackInner (exteriorGraphC2Immersion hf) p (p : Base) (rot90 (p : Base)) = 0 := by
    rw [catPullbackInner_eq hf p (p : Base) (rot90 (p : Base)), graphPullbackMetric_apply,
      catFDeriv_apply hR p (p : Base), catFDeriv_apply hR p (rot90 (p : Base)), hrot_inner]; ring
  have hPBcross2 : pullbackInner (exteriorGraphC2Immersion hf) p (rot90 (p : Base)) (p : Base) = 0 := by
    rw [hPB (rot90 (p : Base)) (p : Base), hrot_inner2,
      catFDeriv_apply hR p (rot90 (p : Base)), hrot_inner]; ring
  -- frame vectors
  set er : Base := (Real.sqrt N)⁻¹ • (p : Base) with herdef
  set tv : Base := ‖(p : Base)‖⁻¹ • rot90 (p : Base) with htvdef
  have herer : pullbackInner (exteriorGraphC2Immersion hf) p er er = 1 := by
    rw [herdef, hscale (Real.sqrt N)⁻¹ (Real.sqrt N)⁻¹ (p : Base) (p : Base), hNeq,
      show (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * N = N / Real.sqrt N ^ 2 by ring, hsqN,
      div_self (ne_of_gt hNpos)]
  have htvtv : pullbackInner (exteriorGraphC2Immersion hf) p tv tv = 1 := by
    rw [htvdef, hscale ‖(p : Base)‖⁻¹ ‖(p : Base)‖⁻¹ (rot90 (p : Base)) (rot90 (p : Base)), hPBrot,
      show ‖(p : Base)‖⁻¹ * ‖(p : Base)‖⁻¹ * s = s / ‖(p : Base)‖ ^ 2 by ring, ← hsdef,
      div_self (ne_of_gt hs0)]
  have hertv : pullbackInner (exteriorGraphC2Immersion hf) p er tv = 0 := by
    rw [herdef, htvdef, hscale (Real.sqrt N)⁻¹ ‖(p : Base)‖⁻¹ (p : Base) (rot90 (p : Base)),
      hPBcross, mul_zero]
  have htver : pullbackInner (exteriorGraphC2Immersion hf) p tv er = 0 := by
    rw [htvdef, herdef,
      hscale ‖(p : Base)‖⁻¹ (Real.sqrt N)⁻¹ (rot90 (p : Base)) (p : Base), hPBcross2, mul_zero]
  -- orthonormality of the frame
  have hon : Orthonormal ℝ (![er, tv] : Fin 2 → TangentSpace positiveExteriorGraphModel p) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hbridge,
        Fin.isValue, Fin.mk.injEq, if_true, if_false, reduceCtorEq]
    · exact herer
    · exact hertv
    · exact htver
    · exact htvtv
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace positiveExteriorGraphModel p) := by
    rw [Fintype.card_fin]; exact finrank_graphBase.symm
  let onb : OrthonormalBasis (Fin 2) ℝ (TangentSpace positiveExteriorGraphModel p) :=
    (basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent hcard).toOrthonormalBasis
      (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact hon)
  have honb_coe : ⇑onb = (![er, tv] : Fin 2 → TangentSpace positiveExteriorGraphModel p) := by
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  clear_value onb
  -- the two frame values of the Hessian form
  have hsf_er : sform (p : Base) s er er = (4 * arcoshD2 s * s ^ 2 + 2 * arcoshD1 s * s) / N := by
    rw [herdef, hsform_smul (Real.sqrt N)⁻¹ (Real.sqrt N)⁻¹ (p : Base) (p : Base), sform_apply,
      hx0x0, show (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = N⁻¹ from by
        rw [← mul_inv, Real.mul_self_sqrt hNpos.le]]
    rw [eq_div_iff (ne_of_gt hNpos)]; field_simp
  have hsf_tv : sform (p : Base) s tv tv = 2 * arcoshD1 s := by
    rw [htvdef, hsform_smul ‖(p : Base)‖⁻¹ ‖(p : Base)‖⁻¹ (rot90 (p : Base)) (rot90 (p : Base)),
      sform_apply, hrot_inner, hrot_self,
      show ‖(p : Base)‖⁻¹ * ‖(p : Base)‖⁻¹ = s⁻¹ from by
        rw [← mul_inv]; rw [show ‖(p : Base)‖ * ‖(p : Base)‖ = s from by
          rw [hsdef]; ring]]
    simp only [mul_zero, zero_add]
    rw [inv_mul_eq_div, mul_div_assoc, div_self (ne_of_gt hs0), mul_one]
  -- the metric trace vanishes
  have hsumzero : ∑ a, sform (p : Base) s (β a) (β a) = 0 := by
    have hsformT : ∀ v w : TangentSpace positiveExteriorGraphModel p,
        (ContinuousLinearMap.bilinearComp (sform (p : Base) s) idTB idTB) v w
          = sform (p : Base) s (v : Base) (w : Base) := fun _ _ => rfl
    have hsd0 := sum_diagonal_eq_sum_diagonal
      (ContinuousLinearMap.bilinearComp (sform (p : Base) s) idTB idTB) β onb
    have hsd : (∑ a, sform (p : Base) s (β a) (β a))
        = ∑ a, sform (p : Base) s (onb a) (onb a) := by
      simpa only [hsformT] using hsd0
    rw [hsd, Fin.sum_univ_two, honb_coe]
    have e0 : (![er, tv] : Fin 2 → TangentSpace positiveExteriorGraphModel p) 0 = er := rfl
    have e1 : (![er, tv] : Fin 2 → TangentSpace positiveExteriorGraphModel p) 1 = tv := rfl
    rw [e0, e1, hsf_er, hsf_tv]
    have hmse := mse_arcosh hs1
    rw [← hNdef] at hmse
    linarith
  -- assemble the mean curvature
  have hx0chart : extChartAt positiveExteriorGraphModel p p = (p : Base) := rfl
  have hterm : ∀ a, ambientPointwiseSecondFundamentalForm (exteriorGraphC2Immersion hf) p (β a) (β a)
      = sform (p : Base) s (β a) (β a) • graphNormalVector hf p := by
    intro a
    rw [ambientPointwiseSecondFundamentalForm_apply,
      catenoid_pointwiseSecondFundamentalForm_coe hf p (β a) (β a), hx0chart,
      catenoid_iteratedFDeriv_eq_sform hR p (β a) (β a), ← hsdef]
  have htraceII :
      traceII β (ambientPointwiseSecondFundamentalForm (exteriorGraphC2Immersion hf) p) = 0 := by
    rw [traceII]
    rw [show (∑ a, ambientPointwiseSecondFundamentalForm (exteriorGraphC2Immersion hf) p (β a) (β a))
        = (∑ a, sform (p : Base) s (β a) (β a)) • graphNormalVector hf p from by
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl (fun a _ => hterm a)]
    rw [hsumzero, zero_smul]
  show pointwiseMeanCurvature (exteriorGraphC2Immersion hf) finrank_graphBase p = 0
  rw [show pointwiseMeanCurvature (exteriorGraphC2Immersion hf) finrank_graphBase p
      = (1 / 2 : ℝ) • traceII β
        (ambientPointwiseSecondFundamentalForm (exteriorGraphC2Immersion hf) p) from rfl,
    htraceII, smul_zero]

/-! ## Section 6. The catenoidal Paper-1 coordinate carrier fields (ledger fields 1 and 13) -/

/-- **The concrete coordinate kernel package of the literal minimal catenoid.**  For every `R > 1`
the minimal catenoidal immersion, its concrete `C2RegularGraphEndDatum` (honest nonzero
`|II| = O(r⁻²)`), and the one-end/empty-core cover produce the global strong coordinate kernel
package.  Minimality (`catenoidGraph_isMinimalImmersion`) supplies the harmonicity kernel equations;
the finite-end weighted `L²` estimates are automatic. -/
def catenoidCoordinateKernelPackage {R : ℝ} (hR : 1 < R) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    let F := catenoidLiteralImmersion hR
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Base
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle positiveExteriorGraphModel 1 Base
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    CoordinateKernelPackage positiveExteriorGraphModel (volume : Measure Base)
      polarCoordinateOrthonormalBasis.toBasis
      (rho := immersionPlanarRadius F) (δ := (-5 : ℝ) / 2)
      (inducedLeviConnection F) finrank_graphBase
      (inducedLeviConnection_contMDiff_zero F) F := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  have hR0 : (0 : ℝ) < R := lt_trans one_pos hR
  refine coordinateKernelPackageOfFiniteC2RegularGraphEnds
    positiveExteriorGraphModel (catenoidLiteralImmersion hR)
    finrank_graphBase (catenoidGraph_isMinimalImmersion hR)
    (δ := (-5 : ℝ) / 2) (κ := Unit)
    (fun _ => catenoidLiteralC2RegularGraphEndDatum hR)
    isCompact_empty ?_ ?_ ?_
  · rw [Set.empty_union]
    apply Set.eq_univ_of_forall
    intro q
    simp only [Set.mem_iUnion]
    exact ⟨(), Set.mem_univ q⟩
  · intro q hq
    exact hq.elim
  · constructor <;> norm_num

/-- **The catenoidal Paper-1 coordinate carrier fields.**  Its `lap` field is the completed strong
coordinate-Laplacian (ledger field 1) and its `xco` field is the triple of coordinate kernel
elements (ledger field 13), for the genuinely curved minimal catenoid `|II| = O(r⁻²) ≠ 0`. -/
def catenoidCoordinateCarrierFields {R : ℝ} (hR : 1 < R) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    let F := catenoidLiteralImmersion hR
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Base
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Paper1CoordinateCarrierFields
      (StrongPaperW2 (I := positiveExteriorGraphModel) (μ := (volume : Measure Base))
        (b := polarCoordinateOrthonormalBasis.toBasis) (immersionPlanarRadius F)
        ((-5 : ℝ) / 2) (inducedLeviConnection F) finrank_graphBase
        (inducedLeviConnection_contMDiff_zero F))
      (StrongPaperW0 (I := positiveExteriorGraphModel) (μ := (volume : Measure Base))
        (b := polarCoordinateOrthonormalBasis.toBasis) (immersionPlanarRadius F)
        ((-5 : ℝ) / 2)) := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  haveI : IsManifold positiveExteriorGraphModel 2 (positiveExteriorBase R) :=
    (positiveExteriorBase_isManifold R).of_le (by norm_num)
  let F := catenoidLiteralImmersion hR
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle
      (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Base
      (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  exact coordinateKernelPackageToPaper1CoordinateCarrierFields
    positiveExteriorGraphModel (volume : Measure Base)
    polarCoordinateOrthonormalBasis.toBasis
    (inducedLeviConnection F) finrank_graphBase
    (inducedLeviConnection_contMDiff_zero F) F
    (catenoidCoordinateKernelPackage hR)

/-- **Ledger fields 1/13, kernel equation, on the catenoid.**  The completed strong coordinate
Laplacian annihilates every carrier coordinate of the literal minimal catenoid. -/
theorem catenoidCoordinateCarrierFields_lap_xco_eq_zero {R : ℝ} (hR : 1 < R) (i : Fin 3) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    (catenoidCoordinateCarrierFields hR).lap ((catenoidCoordinateCarrierFields hR).xco i) = 0 :=
  ((catenoidCoordinateCarrierFields hR).xco i).2

end SteklovLean.CatenoidGraphMinimal

section AxiomCheck

open SteklovLean.CatenoidGraphMinimal

/-- info: 'SteklovLean.CatenoidGraphMinimal.hasDerivAt_arcoshSqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.hasDerivAt_arcoshSqrt

/-- info: 'SteklovLean.CatenoidGraphMinimal.hasDerivAt_arcoshD1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.hasDerivAt_arcoshD1

/-- info: 'SteklovLean.CatenoidGraphMinimal.mse_arcosh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.mse_arcosh

/-- info: 'SteklovLean.CatenoidGraphMinimal.mfderiv_positiveExteriorBase_val_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.mfderiv_positiveExteriorBase_val_eq_id

/-- info: 'SteklovLean.CatenoidGraphMinimal.catPullbackInner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.catPullbackInner_eq

/-- info: 'SteklovLean.CatenoidGraphMinimal.graph_immersionInChart_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.graph_immersionInChart_eventuallyEq

/-- info: 'SteklovLean.CatenoidGraphMinimal.graph_sndFDeriv_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.graph_sndFDeriv_slice

/-- info: 'SteklovLean.CatenoidGraphMinimal.catenoid_pointwiseSecondFundamentalForm_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.catenoid_pointwiseSecondFundamentalForm_coe

/-- info: 'SteklovLean.CatenoidGraphMinimal.inner_rot90_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.inner_rot90_self

/-- info: 'SteklovLean.CatenoidGraphMinimal.norm_rot90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.norm_rot90

/-- info: 'SteklovLean.CatenoidGraphMinimal.sform_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.sform_apply

/-- info: 'SteklovLean.CatenoidGraphMinimal.catFDeriv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.catFDeriv_apply

/-- info: 'SteklovLean.CatenoidGraphMinimal.catenoid_iteratedFDeriv_eq_sform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.catenoid_iteratedFDeriv_eq_sform

/-- info: 'SteklovLean.CatenoidGraphMinimal.catenoidGraph_isMinimalImmersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.catenoidGraph_isMinimalImmersion

/-- info: 'SteklovLean.CatenoidGraphMinimal.catenoidCoordinateKernelPackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.catenoidCoordinateKernelPackage

/-- info: 'SteklovLean.CatenoidGraphMinimal.catenoidCoordinateCarrierFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.catenoidCoordinateCarrierFields

/-- info: 'SteklovLean.CatenoidGraphMinimal.catenoidCoordinateCarrierFields_lap_xco_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidGraphMinimal.catenoidCoordinateCarrierFields_lap_xco_eq_zero

end AxiomCheck
