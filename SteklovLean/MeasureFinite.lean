module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.SobolevW12

@[expose] public section

/-!
# Local finiteness of the weighted Riemannian measure

This file closes the measure-theoretic premise used by
`SteklovLean.ContGrad.mem_C1d_of_contMDiff`.

For a second-countable, finite-dimensional `C¹` manifold with corners and a continuous Riemannian
metric, the named `riemannianMeasure` is locally finite and therefore finite on compact sets.  The
proof takes an open chart neighbourhood whose image lies in a closed ball, bounds `√det g` there,
and uses that the model Haar measure is finite on the compact ball.  A continuous strictly positive
weight remains locally finite after any real power, including a negative one.

## Limitations

The weighted theorem requires `ρ` to be continuous and strictly positive.  Without positivity, a
negative power of `ENNReal.ofReal ρ` can be `⊤`, so local finiteness would be false.  These results
construct no Paper 1 surface and prove no Sobolev, trace, or elliptic theorem; they only discharge
the local-finiteness premise for the measure already constructed in
`SteklovLean.RiemannianVolume`.
-/

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold

noncomputable section

namespace SteklovLean

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- **The Riemannian volume is locally finite.**

LIMITATION: this proves a property of the already constructed measure; it does not construct the
metric or manifold required by the statement. -/
theorem isLocallyFiniteMeasure_riemannianMeasure :
    IsLocallyFiniteMeasure (riemannianMeasure (M := M) I μ b) := by
  refine ⟨fun p ↦ ?_⟩
  let e := extChartAt I p
  let y := e p
  let d := riemannianChartDensity I b p
  let g : E → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (Real.sqrt (chartGram I b p ((extChartAt I p).symm z)).det)
  have hp_src : p ∈ e.source := mem_extChartAt_source p
  have hy_tgt : y ∈ e.target := e.map_source hp_src
  have hdeq : ∀ z ∈ e.target, d z = g z := by
    intro z hz
    change riemannianChartDensity I b p z = _
    rw [riemannianChartDensity_of_mem I b p (by simpa [e] using hz)]
  have hdy : d y ≠ ∞ := by
    rw [hdeq y hy_tgt]
    exact ENNReal.ofReal_ne_top
  have hgy : g y ≠ ∞ := by
    rw [← hdeq y hy_tgt]
    exact hdy
  have hcont : ContinuousWithinAt g e.target y :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_sqrt_det_chartGram I b p)) y (by simpa [e] using hy_tgt)
  have hevent : ∀ᶠ z in 𝓝[e.target] y, g z ≤ g y + 1 :=
    hcont.tendsto.eventually_le_const (ENNReal.lt_add_right hgy one_ne_zero)
  have hevent' : {z | g z ≤ g y + 1} ∈ 𝓝[e.target] y := hevent
  obtain ⟨o, ho, hoo⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hevent'
  obtain ⟨r, hr, hro⟩ := Metric.mem_nhds_iff.mp ho
  let s : Set M := e.source ∩ e ⁻¹' Metric.ball y r
  have hs_open : IsOpen s := isOpen_extChartAt_preimage' p Metric.isOpen_ball
  have hps : p ∈ s := by
    refine ⟨hp_src, ?_⟩
    change e p ∈ Metric.ball y r
    simpa [y] using hr
  have hs_meas : MeasurableSet s := hs_open.measurableSet
  have hs_sub : s ⊆ (chartAt H p).source := by
    intro z hz
    simpa [e, extChartAt_source] using hz.1
  have himage_sub : e '' s ⊆ Metric.closedBall y r := by
    rintro z ⟨w, hw, rfl⟩
    exact Metric.ball_subset_closedBall hw.2
  have hμball : μ (Metric.closedBall y r) ≠ ∞ :=
    (isCompact_closedBall y r).measure_ne_top
  have hμimage : μ (e '' s) ≠ ∞ :=
    ne_top_of_le_ne_top hμball (measure_mono himage_sub)
  have hbound : ∀ z ∈ e '' s, d z ≤ ↑(d y + 1).toNNReal := by
    intro z hz
    have hzt : z ∈ e.target := by
      rcases hz with ⟨w, hw, rfl⟩
      exact e.map_source hw.1
    have hzb : z ∈ Metric.ball y r := by
      rcases hz with ⟨w, hw, rfl⟩
      exact hw.2
    have hle : g z ≤ g y + 1 := hoo ⟨hro hzb, hzt⟩
    rw [← hdeq z hzt, ← hdeq y hy_tgt] at hle
    rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hdy, ENNReal.one_ne_top⟩)]
    exact hle
  have hint : ∫⁻ z in e '' s, d z ∂μ < ∞ :=
    setLIntegral_lt_top_of_le_nnreal hμimage ⟨(d y + 1).toNNReal, hbound⟩
  refine ⟨s, hs_open.mem_nhds hps, ?_⟩
  rw [riemannianMeasure_apply I μ b p hs_meas hs_sub]
  simpa [e, d] using hint

/-- On a boundaryless manifold, the constructed Riemannian measure is positive on every
nonempty open set.

The boundaryless premise is essential here: the proof obtains an honest Euclidean open
neighborhood inside the image of a manifold chart.  For a model with corners, that image is only
a relative neighborhood in `range I`; this theorem deliberately makes no claim in that case.
This is a support property of the already constructed measure, not a construction of Paper 1's
surface or of its `W^(2,2)` domain. -/
theorem isOpenPosMeasure_riemannianMeasure [I.Boundaryless] :
    Measure.IsOpenPosMeasure (riemannianMeasure (M := M) I μ b) := by
  refine ⟨?_ ⟩
  intro U hU hUne hzero
  obtain ⟨p, hpU⟩ := hUne
  let e := extChartAt I p
  let s : Set M := (chartAt H p).source ∩ U
  have hs_open : IsOpen s := (chartAt H p).open_source.inter hU
  have hps : p ∈ s := ⟨mem_chart_source H p, hpU⟩
  have hs_mem : s ∈ nhds p := hs_open.mem_nhds hps
  have hs_meas : MeasurableSet s := hs_open.measurableSet
  have hs_sub : s ⊆ (chartAt H p).source := inter_subset_left
  have hsU : s ⊆ U := inter_subset_right
  have hzero_s : riemannianMeasure (M := M) I μ b s = 0 :=
    measure_mono_null hsU hzero
  have hzero_density : (μ.withDensity (riemannianChartDensity I b p)) (e '' s) = 0 := by
    rw [withDensity_apply _ (measurableSet_extChartAt_image (I := I) p hs_meas hs_sub)]
    simpa [e] using (show ∫⁻ y in e '' s, riemannianChartDensity I b p y ∂μ = 0 from by
      rw [← riemannianMeasure_apply I μ b p hs_meas hs_sub]
      exact hzero_s)
  have hzero_support : μ ({y | riemannianChartDensity I b p y ≠ 0} ∩ e '' s) = 0 :=
    (MeasureTheory.withDensity_apply_eq_zero
      (measurable_riemannianChartDensity I b p)).mp hzero_density
  have himage_nhds : e '' s ∈ nhds (e p) := by
    simpa [e] using
      (extChartAt_image_nhds_mem_nhds_of_boundaryless (I := I) (x := p) hs_mem)
  obtain ⟨V, hVsub, hVopen, hepV⟩ := mem_nhds_iff.mp himage_nhds
  have hV_support : V ⊆ {y | riemannianChartDensity I b p y ≠ 0} ∩ e '' s := by
    intro y hy
    refine ⟨?_, hVsub hy⟩
    exact ne_of_gt (riemannianChartDensity_pos I b p (by
      rcases hVsub hy with ⟨z, hz, rfl⟩
      exact (extChartAt I p).map_source (by simpa [e, extChartAt_source] using hs_sub hz)))
  exact hVopen.measure_ne_zero μ ⟨e p, hepV⟩ (measure_mono_null hV_support hzero_support)

/-- The constructed Riemannian measure is positive on every nonempty open set, including at
boundary and corner points.

Unlike `isOpenPosMeasure_riemannianMeasure`, this proof uses the model-with-corners fact that the
extended-chart target is the closure of its interior.  A relative chart neighbourhood of a boundary
point therefore contains a nonempty honest Euclidean open subset of that interior.  This remains
a fact about the constructed measure only; it does not supply the paper's boundary Sobolev or trace
theory. -/
theorem isOpenPosMeasure_riemannianMeasure_of_manifold :
    Measure.IsOpenPosMeasure (riemannianMeasure (M := M) I μ b) := by
  refine ⟨?_ ⟩
  intro U hU hUne hzero
  obtain ⟨p, hpU⟩ := hUne
  let e := extChartAt I p
  let s : Set M := (chartAt H p).source ∩ U
  have hs_open : IsOpen s := (chartAt H p).open_source.inter hU
  have hps : p ∈ s := ⟨mem_chart_source H p, hpU⟩
  have hs_mem : s ∈ nhds p := hs_open.mem_nhds hps
  have hs_meas : MeasurableSet s := hs_open.measurableSet
  have hs_sub : s ⊆ (chartAt H p).source := inter_subset_left
  have hsU : s ⊆ U := inter_subset_right
  have hzero_s : riemannianMeasure (M := M) I μ b s = 0 :=
    measure_mono_null hsU hzero
  have hzero_density : (μ.withDensity (riemannianChartDensity I b p)) (e '' s) = 0 := by
    rw [withDensity_apply _ (measurableSet_extChartAt_image (I := I) p hs_meas hs_sub)]
    simpa [e] using (show ∫⁻ y in e '' s, riemannianChartDensity I b p y ∂μ = 0 from by
      rw [← riemannianMeasure_apply I μ b p hs_meas hs_sub]
      exact hzero_s)
  have hzero_support : μ ({y | riemannianChartDensity I b p y ≠ 0} ∩ e '' s) = 0 :=
    (MeasureTheory.withDensity_apply_eq_zero
      (measurable_riemannianChartDensity I b p)).mp hzero_density
  have himage_nhds : e '' s ∈ nhdsWithin (e p) (range I) := by
    rw [← map_extChartAt_nhds (I := I) p, Filter.mem_map]
    exact Filter.mem_of_superset hs_mem (subset_preimage_image e s)
  obtain ⟨o, ho, hoo⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp himage_nhds
  obtain ⟨V, hVo, hVopen, hepV⟩ := mem_nhds_iff.mp ho
  have hep_closure : e p ∈ closure (interior e.target) :=
    extChartAt_target_subset_closure_interior (mem_extChartAt_target (I := I) p)
  obtain ⟨z, hzV, hzint⟩ :=
    (mem_closure_iff_nhds.mp hep_closure) V (hVopen.mem_nhds hepV)
  have hWopen : IsOpen (V ∩ interior e.target) := hVopen.inter isOpen_interior
  have hWne : (V ∩ interior e.target).Nonempty := ⟨z, hzV, hzint⟩
  have hW_support : V ∩ interior e.target ⊆
      {y | riemannianChartDensity I b p y ≠ 0} ∩ e '' s := by
    intro y hy
    refine ⟨ne_of_gt (riemannianChartDensity_pos I b p (interior_subset hy.2)), ?_⟩
    exact hoo ⟨hVo hy.1, extChartAt_target_subset_range p (interior_subset hy.2)⟩
  exact hWopen.measure_ne_zero μ hWne (measure_mono_null hW_support hzero_support)

set_option linter.style.haveILetI false in
/-- A continuous strictly positive real weight, raised to any real power, preserves full support
of the constructed Riemannian measure.

At exponents `2δ`, `2δ + 2`, and `2δ + 4` this is exactly the support fact for the three weighted
slots used by the strong second-order graph carrier.  It does not construct a weak Sobolev space
or identify any supplied connection with Levi--Civita. -/
theorem isOpenPosMeasure_riemannianMeasure_withDensity_wt
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) (s : ℝ) :
    Measure.IsOpenPosMeasure
      ((riemannianMeasure (M := M) I μ b).withDensity (Pointwise.wt rho s)) := by
  letI : Measure.IsOpenPosMeasure (riemannianMeasure (M := M) I μ b) :=
    isOpenPosMeasure_riemannianMeasure_of_manifold I μ b
  refine ⟨?_ ⟩
  intro U hU hUne hzero
  have hzero' : riemannianMeasure (M := M) I μ b
      ({x | Pointwise.wt rho s x ≠ 0} ∩ U) = 0 :=
    (MeasureTheory.withDensity_apply_eq_zero
      (Pointwise.measurable_wt hrho.measurable s)).mp hzero
  have hsupport : {x | Pointwise.wt rho s x ≠ 0} ∩ U = U := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_iff_right_of_imp fun _ ↦ ne_of_gt (Pointwise.wt_pos (hrhop x) s)
  rw [hsupport] at hzero'
  exact hU.measure_ne_zero (riemannianMeasure (M := M) I μ b) hUne hzero'

set_option linter.style.haveILetI false in
/-- **The Riemannian volume is finite on every compact set.**

LIMITATION: this is a measure theorem under the displayed manifold and metric typeclasses; it
does not construct those structures for the Paper 1 surface. -/
theorem isFiniteMeasureOnCompacts_riemannianMeasure :
    IsFiniteMeasureOnCompacts (riemannianMeasure (M := M) I μ b) := by
  letI := isLocallyFiniteMeasure_riemannianMeasure (M := M) I μ b
  infer_instance

set_option linter.style.haveILetI false in
/-- A continuous strictly positive real weight, raised to any real exponent, preserves local
finiteness of the Riemannian volume.

LIMITATION: strict positivity is load-bearing for negative exponents; this theorem intentionally
does not cover arbitrary measurable or extended-valued densities. -/
theorem isLocallyFiniteMeasure_riemannianMeasure_withDensity_wt
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) (s : ℝ) :
    IsLocallyFiniteMeasure
      ((riemannianMeasure (M := M) I μ b).withDensity (Pointwise.wt rho s)) := by
  letI : IsLocallyFiniteMeasure (riemannianMeasure (M := M) I μ b) :=
    isLocallyFiniteMeasure_riemannianMeasure (M := M) I μ b
  have hrpow : Continuous (fun x ↦ rho x ^ s) :=
    hrho.rpow continuous_const fun x ↦ Or.inl (hrhop x).ne'
  have hwt : Pointwise.wt rho s = fun x ↦ ENNReal.ofReal (rho x ^ s) := by
    ext x
    exact Pointwise.wt_eq_ofReal_rpow (hrhop x) s
  rw [hwt]
  exact IsLocallyFiniteMeasure.withDensity_ofReal hrpow

set_option linter.style.haveILetI false in
/-- **The weighted Riemannian volume is finite on every compact set.**

This is the exact class required for compactly supported functions to inhabit the weighted
`W^{1,2}` carrier.  LIMITATION: it asserts only compact-set finiteness, not finite total mass on a
noncompact manifold. -/
theorem isFiniteMeasureOnCompacts_riemannianMeasure_withDensity_wt
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) (s : ℝ) :
    IsFiniteMeasureOnCompacts
      ((riemannianMeasure (M := M) I μ b).withDensity (Pointwise.wt rho s)) := by
  letI := isLocallyFiniteMeasure_riemannianMeasure_withDensity_wt
    (M := M) I μ b hrho hrhop s
  infer_instance

end SteklovLean

namespace SteklovLean.MS

open SteklovLean SteklovLean.Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)

/-- The `j = 0` weighted measure of `W^{1,2}_δ` is finite on compact sets.

LIMITATION: continuity and strict positivity of the weight are explicit premises. -/
theorem isFiniteMeasureOnCompacts_mu0 (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    IsFiniteMeasureOnCompacts (mu0 I μ b rho δ) :=
  isFiniteMeasureOnCompacts_riemannianMeasure_withDensity_wt
    I μ b hrho hrhop (2 * δ)

/-- A strictly positive paper weight does not lose full support: whenever the underlying
Riemannian measure is positive on nonempty open sets, so is the exact zeroth weighted measure.
This isolates the density part of the strong-graph norm separation question; establishing the
corresponding full-support fact for the constructed Riemannian measure remains separate. -/
theorem isOpenPosMeasure_mu0_of_riemannianMeasure
    [Measure.IsOpenPosMeasure (riemannianMeasure (M := M) I μ b)]
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    Measure.IsOpenPosMeasure (mu0 I μ b rho δ) := by
  refine ⟨?_⟩
  intro U hU hne hzero
  have hzero' : riemannianMeasure (M := M) I μ b
      ({x | wt rho (2 * δ) x ≠ 0} ∩ U) = 0 :=
    (MeasureTheory.withDensity_apply_eq_zero
      (measurable_wt hrho.measurable (2 * δ))).mp hzero
  have hsupport : {x | wt rho (2 * δ) x ≠ 0} ∩ U = U := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_iff_right_of_imp fun _ ↦ ne_of_gt (wt_pos (hrhop x) (2 * δ))
  rw [hsupport] at hzero'
  exact hU.measure_ne_zero (riemannianMeasure (M := M) I μ b) hne hzero'

/-- The `j = 1` weighted measure, with the paper's exponent `2δ + 2`, is finite on compact sets.

LIMITATION: this is compact-set finiteness only; it does not assert finite total mass. -/
theorem isFiniteMeasureOnCompacts_mu1 (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    IsFiniteMeasureOnCompacts (mu1 I μ b rho δ) :=
  isFiniteMeasureOnCompacts_riemannianMeasure_withDensity_wt
    I μ b hrho hrhop (2 * δ + 2)

/-- The `j = 2` weighted measure required for the Hessian slot of a future `W^{2,2}_δ`
carrier is finite on compact sets.  Its exponent is exactly `2δ + 4`; equivalently it is
the `W^{0,2}` measure at shifted parameter `δ + 2`. -/
theorem isFiniteMeasureOnCompacts_mu2 (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    IsFiniteMeasureOnCompacts (mu2 I μ b rho δ) :=
  isFiniteMeasureOnCompacts_riemannianMeasure_withDensity_wt
    I μ b hrho hrhop (2 * δ + 4)

set_option linter.style.haveILetI false in
/-- **The compact-measure prerequisite for Paper 1's three `W^(2,2)_δ` slots.**

For every compact `K`, the unweighted Riemannian volume and the three weighted measures with
paper exponents `2δ`, `2δ + 2`, and `2δ + 4` all have finite mass.  The hypotheses are weaker
than the paper's weight construction at lines 240--258: smoothness is used only through
continuity, and `rho ≥ 1` only through strict positivity.

LIMITATION: this closes only the compact-measure prerequisite inside field 1 of
`Paper1AnalyticInput`.  It constructs neither `W^(2,2)_δ` nor the Laplace--Beltrami map. -/
theorem paper1_compact_weighted_slots_lt_top
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) {K : Set M} (hK : IsCompact K) :
    riemannianMeasure (M := M) I μ b K < ∞ ∧
      mu0 I μ b rho δ K < ∞ ∧ mu1 I μ b rho δ K < ∞ ∧ mu2 I μ b rho δ K < ∞ := by
  have hvol : riemannianMeasure (M := M) I μ b K < ∞ := by
    letI : IsFiniteMeasureOnCompacts (riemannianMeasure (M := M) I μ b) :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I μ b
    exact hK.measure_lt_top
  have h0 : mu0 I μ b rho δ K < ∞ := by
    letI : IsFiniteMeasureOnCompacts (mu0 I μ b rho δ) :=
      isFiniteMeasureOnCompacts_mu0 I μ b rho δ hrho hrhop
    exact hK.measure_lt_top
  have h1 : mu1 I μ b rho δ K < ∞ := by
    letI : IsFiniteMeasureOnCompacts (mu1 I μ b rho δ) :=
      isFiniteMeasureOnCompacts_mu1 I μ b rho δ hrho hrhop
    exact hK.measure_lt_top
  have h2 : mu2 I μ b rho δ K < ∞ := by
    letI : IsFiniteMeasureOnCompacts (mu2 I μ b rho δ) :=
      isFiniteMeasureOnCompacts_mu2 I μ b rho δ hrho hrhop
    exact hK.measure_lt_top
  exact ⟨hvol, h0, h1, h2⟩

end SteklovLean.MS

section AxiomCheck
/-- info: 'SteklovLean.isLocallyFiniteMeasure_riemannianMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.isLocallyFiniteMeasure_riemannianMeasure
/-- info: 'SteklovLean.isOpenPosMeasure_riemannianMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.isOpenPosMeasure_riemannianMeasure
/-- info: 'SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold
/-- info: 'SteklovLean.isOpenPosMeasure_riemannianMeasure_withDensity_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.isOpenPosMeasure_riemannianMeasure_withDensity_wt
/-- info: 'SteklovLean.isFiniteMeasureOnCompacts_riemannianMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.isFiniteMeasureOnCompacts_riemannianMeasure
/-- info: 'SteklovLean.isLocallyFiniteMeasure_riemannianMeasure_withDensity_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.isLocallyFiniteMeasure_riemannianMeasure_withDensity_wt
/-- info: 'SteklovLean.isFiniteMeasureOnCompacts_riemannianMeasure_withDensity_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.isFiniteMeasureOnCompacts_riemannianMeasure_withDensity_wt
/-- info: 'SteklovLean.MS.isFiniteMeasureOnCompacts_mu0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.isFiniteMeasureOnCompacts_mu0
/-- info: 'SteklovLean.MS.isOpenPosMeasure_mu0_of_riemannianMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.isOpenPosMeasure_mu0_of_riemannianMeasure
/-- info: 'SteklovLean.MS.isFiniteMeasureOnCompacts_mu1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.isFiniteMeasureOnCompacts_mu1
/-- info: 'SteklovLean.MS.isFiniteMeasureOnCompacts_mu2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.isFiniteMeasureOnCompacts_mu2
/-- info: 'SteklovLean.MS.paper1_compact_weighted_slots_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.paper1_compact_weighted_slots_lt_top
end AxiomCheck
