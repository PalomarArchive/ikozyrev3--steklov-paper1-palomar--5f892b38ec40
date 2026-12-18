module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
/-
# The capstone: gluing chart-local weighted measures into a measure on a manifold

## WHAT IS ACHIEVED

This file joins the two halves that already exist in `SteklovLean`:

* **Half A** (`SteklovLean.ChartOverlap`): two densities on the MODEL SPACE `E` related by the
  Jacobian cocycle on a chart overlap push forward to the same weighted measure — pairwise
  compatibility, entirely on the model space.
* **Half B** (`SteklovLean.MeasureGluing`): a family of LOCAL MEASURES ON `M` that agree on
  chart-source overlaps glues to a unique global measure on `M`.

The missing link was the *pullback of a chart-image measure to the manifold*.  It is supplied
here as `SteklovLean.chartPullback`, and the capstone

    SteklovLean.existsUnique_measure_of_cocycle

says: given a `C^n` manifold `M` (`n ≥ 1`, second countable, modelled on `(E, H)` **with corners
allowed**), a Haar measure `μ` on `E`, and a family of densities `ρ : M → E → ℝ≥0∞` satisfying the
Jacobian cocycle on every chart overlap, there is EXACTLY ONE measure on `M` whose restriction to
each chart source is the pullback of `μ.withDensity (ρ x)`.

## WHAT IS ASSUMED, AND WHAT WAS CHANGED FROM THE BRIEF

Two adjustments to the target shape, both forced, both explained:

1. **"Pullback" means `Measure.map (extChartAt I x).symm`, not `Measure.comap (extChartAt I x)`.**
   `Measure.comap f` is a `dite` on `Function.Injective f ∧ …`, and returns the ZERO measure when
   that fails (`MeasureTheory.Measure.comap_undef`).  `⇑(extChartAt I x) : M → E` is a *total*
   function which is junk off `(extChartAt I x).source`, hence not globally injective, so the
   comap route collapses to `0`.  Mathlib offers no `PartialHomeomorph → MeasurableEmbedding`
   lemma to rescue it.  The `map`-route needs only `AEMeasurable` w.r.t. the SOURCE measure, and
   the source measure here is already restricted to `(extChartAt I x).target`, exactly where
   `(extChartAt I x).symm` is continuous.

2. **`[BorelSpace M]` is assumed**, strictly stronger than Half B's own `[OpensMeasurableSpace M]`.
   This is mathematically necessary, not a Mathlib artefact: every route from continuity to
   measurability of a map whose CODOMAIN is `M` (`ContinuousOn.aemeasurable`,
   `ContinuousOn.measurable_piecewise`, `Continuous.aemeasurable`, `measurable_of_isOpen`) needs
   the σ-algebra of `M` to be ≤ Borel, whereas `OpensMeasurableSpace` asserts Borel ≤ σ-algebra.
   Mathlib has no class for the `≤ borel` direction alone.  `[BorelSpace E]` and
   `[FiniteDimensional ℝ E]` are Half A's own hypotheses; `∀ x, Measurable (ρ x)` is demanded by
   `map_withDensity_ext_coord_change_of_cocycle`.  `H` needs no measurable structure at all.

Internally every proof pushes forward the globally measurable piecewise representative
`SteklovLean.chartPull` (continuous on the target, constant off it) so that
`Measure.restrict_map` and `Measure.restrict_restrict` fire; `Measure.map_congr` converts back to
the honest `(extChartAt I x).symm` in the final statements.

Manifolds WITH CORNERS are covered: nothing here uses `[I.Boundaryless]`, and every set involved
is handled as a `MeasurableSet` (`open-preimage ∩ range I`), never as an open set.

NO `sorry`, NO `admit`.  Axioms of every theorem are printed at the end of the file.
-/

public import SteklovLean.ChartOverlap
public import SteklovLean.MeasureGluing
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

namespace SteklovLean

/-! ## 0. Set-theoretic preliminaries on extended chart targets -/

section Sets

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- With corners the extended chart target is `I.symm ⁻¹' (open) ∩ range I`, hence NOT open;
but it is measurable.  (`isOpen_extChartAt_target` exists in Mathlib but is gated on
`[I.Boundaryless]`, so it is unavailable here.)  This is the companion of
`SteklovLean.measurableSet_ext_coord_change_source`. -/
theorem measurableSet_extChartAt_target [MeasurableSpace E] [OpensMeasurableSpace E] (x : M) :
    MeasurableSet (extChartAt I x).target := by
  rw [extChartAt_target]
  exact ((chartAt H x).open_target.preimage I.continuous_symm).measurableSet.inter
    I.isClosed_range.measurableSet

theorem ext_coord_change_target_eq (x x' : M) :
    ((extChartAt I x').symm.trans (extChartAt I x)).target
      = (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (extChartAt I x').source := by
  simp [PartialEquiv.trans_target]

theorem ext_coord_change_source_eq' (x x' : M) :
    ((extChartAt I x').symm.trans (extChartAt I x)).source
      = (extChartAt I x').target ∩ (extChartAt I x').symm ⁻¹' (extChartAt I x).source := by
  simp [PartialEquiv.trans_source]

/-- **The hinge.**  The two chart overlaps, read in the two different charts, are exchanged by
swapping `source` and `target`.  This is what makes the `(x, x')` and `(x', x)` instances of
Step 1 below meet in the middle. -/
theorem ext_coord_change_source_eq_target (x x' : M) :
    ((extChartAt I x').symm.trans (extChartAt I x)).source
      = ((extChartAt I x).symm.trans (extChartAt I x')).target := by
  rw [ext_coord_change_source_eq', ext_coord_change_target_eq]

/-- Measurability of the overlap read in the *other* chart. -/
theorem measurableSet_ext_coord_change_target [MeasurableSpace E] [OpensMeasurableSpace E]
    (x x' : M) : MeasurableSet ((extChartAt I x').symm.trans (extChartAt I x)).target := by
  rw [← ext_coord_change_source_eq_target x' x]
  exact measurableSet_ext_coord_change_source (I := I) x' x

theorem ext_coord_change_target_subset (x x' : M) :
    ((extChartAt I x').symm.trans (extChartAt I x)).target ⊆ (extChartAt I x).target := by
  rw [ext_coord_change_target_eq]; exact inter_subset_left

end Sets

/-! ## 1. The chart pullback measure  (step (a))

`(extChartAt I x).symm` is only continuous on `(extChartAt I x).target`, so it is not globally
measurable.  We push forward instead its piecewise extension `chartPull I x`, which IS globally
measurable, and record that the two give the same pushforward of the restricted measure. -/

section Pull

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

open scoped Classical in
/-- The chart inverse, extended off the chart target by the constant `x`.  Unlike
`(extChartAt I x).symm` this is a globally `Measurable` function `E → M`. -/
def chartPull (I : ModelWithCorners ℝ E H) (x : M) : E → M :=
  (extChartAt I x).target.piecewise (extChartAt I x).symm (fun _ => x)

theorem measurable_chartPull (x : M) : Measurable (chartPull I x) := by
  classical
  exact (continuousOn_extChartAt_symm x).measurable_piecewise
    continuousOn_const (measurableSet_extChartAt_target x)

omit [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace M] [BorelSpace M] in
theorem chartPull_eqOn (x : M) :
    EqOn (chartPull I x) (extChartAt I x).symm (extChartAt I x).target := fun _ hy => by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hy

omit [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The chart image of a subset of the chart source is a preimage under the globally
measurable representative `chartPull`. -/
theorem chartPull_preimage_eq_image (x : M) {s : Set M} (hsub : s ⊆ (chartAt H x).source) :
    chartPull I x ⁻¹' s ∩ (extChartAt I x).target = extChartAt I x '' s := by
  have hsub' : s ⊆ (extChartAt I x).source := by rwa [extChartAt_source]
  rw [(extChartAt I x).image_eq_target_inter_inv_preimage hsub']
  ext y
  constructor
  · rintro ⟨hy1, hy2⟩
    exact ⟨hy2, by rw [mem_preimage, ← chartPull_eqOn x hy2]; exact hy1⟩
  · rintro ⟨hy2, hy1⟩
    exact ⟨by rw [mem_preimage, chartPull_eqOn x hy2]; exact hy1, hy2⟩

/-- **Chart images of measurable subsets of a chart source are measurable.**  Not available in
Mathlib (charts are not known to be measurable embeddings); it falls out of the piecewise
representative. -/
theorem measurableSet_extChartAt_image (x : M) {s : Set M} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt H x).source) : MeasurableSet (extChartAt I x '' s) := by
  rw [← chartPull_preimage_eq_image x hsub]
  exact ((measurable_chartPull x) hs).inter (measurableSet_extChartAt_target x)

/-- **The chart pullback measure.**  Push the chart-local measure `ν` on the model space `E`,
restricted to the chart target, forward to the manifold along the chart inverse. -/
def chartPullback (I : ModelWithCorners ℝ E H) (x : M) (ν : Measure E) : Measure M :=
  Measure.map (chartPull I x) (ν.restrict (extChartAt I x).target)

omit [BorelSpace M] in
/-- The chart pullback is what it is meant to be: the pushforward along the honest chart
inverse `(extChartAt I x).symm`.  The piecewise representative is only a device to obtain
global measurability. -/
theorem chartPullback_eq (x : M) (ν : Measure E) :
    chartPullback I x ν
      = Measure.map (extChartAt I x).symm (ν.restrict (extChartAt I x).target) := by
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target (I := I) x)] with y hy
  exact chartPull_eqOn x hy

/-- **The defining property of the chart pullback (step (a)).**  On a measurable subset of the
chart source it is the `ν`-measure of the chart image. -/
theorem chartPullback_apply (x : M) (ν : Measure E) {s : Set M} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt H x).source) :
    chartPullback I x ν s = ν (extChartAt I x '' s) := by
  rw [chartPullback, Measure.map_apply (measurable_chartPull x) hs,
    Measure.restrict_apply ((measurable_chartPull x) hs), chartPull_preimage_eq_image x hsub]

/-- The chart pullback lives on the chart source: it gives no mass outside it. -/
theorem chartPullback_apply_compl (x : M) (ν : Measure E) {s : Set M} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt H x).sourceᶜ) :
    chartPullback I x ν s = 0 := by
  classical
  have hpre : chartPull I x ⁻¹' s ∩ (extChartAt I x).target = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
    intro hy1 hy2
    have h1 : chartPull I x y = (extChartAt I x).symm y := chartPull_eqOn x hy2
    have h2 : (extChartAt I x).symm y ∈ (extChartAt I x).source := (extChartAt I x).map_target hy2
    rw [extChartAt_source] at h2
    exact (hsub (h1 ▸ hy1)) (h1 ▸ h2)
  rw [chartPullback, Measure.map_apply (measurable_chartPull x) hs,
    Measure.restrict_apply ((measurable_chartPull x) hs), hpre, measure_empty]

/-- **Step 1 of the join.**  Restricting the chart pullback to a chart-source overlap lands
exactly on Half A's trans-target — the set on which Half A speaks. -/
theorem restrict_chartPullback (x x' : M) (ν : Measure E) :
    (chartPullback I x ν).restrict ((chartAt H x).source ∩ (chartAt H x').source)
      = Measure.map (extChartAt I x).symm
          (ν.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
  have hms : MeasurableSet ((chartAt H x).source ∩ (chartAt H x').source) :=
    ((chartAt H x).open_source.inter (chartAt H x').open_source).measurableSet
  have hpre : chartPull I x ⁻¹' ((chartAt H x).source ∩ (chartAt H x').source)
      ∩ (extChartAt I x).target
        = ((extChartAt I x').symm.trans (extChartAt I x)).target := by
    rw [ext_coord_change_target_eq]
    ext y
    constructor
    · rintro ⟨hy2, hy⟩
      have h1 : chartPull I x y = (extChartAt I x).symm y := chartPull_eqOn x hy
      rw [mem_preimage, h1] at hy2
      exact ⟨hy, by rw [mem_preimage, extChartAt_source]; exact hy2.2⟩
    · rintro ⟨hy, hy2⟩
      have h1 : chartPull I x y = (extChartAt I x).symm y := chartPull_eqOn x hy
      have h2 : (extChartAt I x).symm y ∈ (extChartAt I x).source :=
        (extChartAt I x).map_target hy
      rw [extChartAt_source] at h2
      rw [mem_preimage, extChartAt_source] at hy2
      exact ⟨by rw [mem_preimage, h1]; exact ⟨h2, hy2⟩, hy⟩
  rw [chartPullback, Measure.restrict_map (measurable_chartPull x) hms,
    Measure.restrict_restrict ((measurable_chartPull x) hms), hpre]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_ext_coord_change_target (I := I) x x')] with y hy
  exact chartPull_eqOn x (ext_coord_change_target_subset x x' hy)

end Pull

/-! ## 2. Two chart pullbacks agree on the overlap  (step (b)) -/

section Compat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M]

/-- **Step 2 of the join.**  Half A's identity, pushed forward by the chart inverse, turns the
`x`-side pullback into the `x'`-side pullback. -/
theorem map_symm_comp_ext_coord_change (x x' : M) (ν ν' : Measure E)
    (hHalfA : Measure.map (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        (ν'.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source)
      = ν.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) :
    Measure.map (extChartAt I x).symm
        (ν.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      = Measure.map (extChartAt I x').symm
          (ν'.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  have hmsS : MeasurableSet ((extChartAt I x').symm.trans (extChartAt I x)).source :=
    measurableSet_ext_coord_change_source x x'
  have hmsT : MeasurableSet ((extChartAt I x').symm.trans (extChartAt I x)).target :=
    measurableSet_ext_coord_change_target x x'
  -- continuity of the transition map needs only the charted-space structure, not smoothness
  have hsub : ((extChartAt I x').symm.trans (extChartAt I x)).source
      ⊆ (extChartAt I x').target := fun y hy => by
    rw [ext_coord_change_source_eq'] at hy; exact hy.1
  have hmaps : Set.MapsTo (extChartAt I x').symm
      ((extChartAt I x').symm.trans (extChartAt I x)).source (extChartAt I x).source :=
    fun y hy => by rw [ext_coord_change_source_eq'] at hy; exact hy.2
  have hf : AEMeasurable (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      (ν'.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source) :=
    ((continuousOn_extChartAt x).comp
      ((continuousOn_extChartAt_symm x').mono hsub) hmaps).aemeasurable hmsS
  have hg : AEMeasurable (extChartAt I x).symm
      (ν.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) :=
    ((continuousOn_extChartAt_symm x).mono
      (ext_coord_change_target_subset x x')).aemeasurable hmsT
  rw [← hHalfA, AEMeasurable.map_map_of_aemeasurable (hHalfA ▸ hg) hf]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem hmsS] with y hy
  have hy' : (extChartAt I x').symm y ∈ (extChartAt I x).source := by
    rw [ext_coord_change_source_eq'] at hy; exact hy.2
  exact (extChartAt I x).left_inv hy'

variable [FiniteDimensional ℝ E]

/-- The Jacobian cocycle, for a whole family of densities, in exactly the form Half A consumes:
the density in the `x'`-chart on the left, the density in the `x`-chart on the right, with `y`
ranging over the trans-SOURCE, which lives in `x'`-coordinates. -/
def CocycleFamily (I : ModelWithCorners ℝ E H) (ρ : M → E → ℝ≥0∞) : Prop :=
  ∀ x x' : M, ∀ y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source,
    ρ x' y = ENNReal.ofReal
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|
      * ρ x ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Half A, applied to a cocycle family. -/
theorem halfA_of_family (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : M → E → ℝ≥0∞}
    (hρ : ∀ x, Measurable (ρ x)) (hcoc : CocycleFamily (M := M) I ρ) (x x' : M) :
    Measure.map (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((μ.withDensity (ρ x')).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).source)
      = (μ.withDensity (ρ x)).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).target :=
  map_withDensity_ext_coord_change_of_cocycle (n := n) hn μ x x' (hρ x) (hcoc x x')

/-- **Step (b): the two chart pullbacks agree on the chart-source overlap.**

This is the compatibility hypothesis that Half B (`Measure.existsUnique_of_chartAt`) consumes,
and the whole content of the join: Half A speaks only on the model space `E`, Half B only on the
manifold `M`, and this is the bridge. -/
theorem chartPullback_compat (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : M → E → ℝ≥0∞} (hρ : ∀ x, Measurable (ρ x)) (hcoc : CocycleFamily (M := M) I ρ)
    (x x' : M) :
    (chartPullback I x (μ.withDensity (ρ x))).restrict
        ((chartAt H x).source ∩ (chartAt H x').source)
      = (chartPullback I x' (μ.withDensity (ρ x'))).restrict
        ((chartAt H x).source ∩ (chartAt H x').source) := by
  -- LHS: Step 1 at `(x, x')`.
  rw [restrict_chartPullback x x']
  -- RHS: Step 1 at `(x', x)`, after commuting the intersection, then the hinge.
  rw [inter_comm, restrict_chartPullback x' x, ← ext_coord_change_source_eq_target x x']
  -- The two now differ exactly by Step 2, fed with Half A.
  exact map_symm_comp_ext_coord_change x x' _ _
    (halfA_of_family (n := n) hn μ hρ hcoc x x')

end Compat

/-! ## 3. The capstone  (step (c)) -/

section Capstone

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M]

/-- **CAPSTONE.  A cocycle family of densities on the model space defines a unique measure on
the manifold.**

Let `M` be a second-countable `C^n` manifold, `n ≥ 1`, modelled on `(E, H)` **with corners
allowed**, let `μ` be a Haar measure on `E`, and let `ρ : M → E → ℝ≥0∞` be a family of
measurable densities — one per chart — satisfying the Jacobian cocycle on every chart overlap.
Then there is EXACTLY ONE measure `ν` on `M` whose restriction to each chart source is the
pullback, along that chart, of `μ.withDensity (ρ x)`.

"Pullback" is `Measure.map (extChartAt I x).symm` applied to the restriction to
`(extChartAt I x).target` — see the file header for why `Measure.comap` cannot be used.

This is the general construction of a measure on a manifold from a coordinate density, with no
boundarylessness assumption.  It is *not* yet the Riemannian volume measure: producing a
`CocycleFamily` from a metric requires expressing `√(det g)` of a chart-induced frame as a
function on the model space, and that bridge is the obstruction recorded in
`SteklovLean.ChartOverlap` §2 — Mathlib's `RiemannianMetric` carries its regularity on the
bundle and has no lemma of that shape. -/
theorem existsUnique_measure_of_cocycle (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (ρ : M → E → ℝ≥0∞) (hρ : ∀ x, Measurable (ρ x)) (hcoc : CocycleFamily (M := M) I ρ) :
    ∃! ν : Measure M, ∀ x : M,
      ν.restrict (chartAt H x).source
        = (Measure.map (extChartAt I x).symm
            ((μ.withDensity (ρ x)).restrict (extChartAt I x).target)).restrict
          (chartAt H x).source := by
  have h := MeasureTheory.Measure.existsUnique_of_chartAt
    (μ := fun x : M => chartPullback I x (μ.withDensity (ρ x)))
    (fun x x' => chartPullback_compat (n := n) hn μ hρ hcoc x x')
  simpa only [chartPullback_eq] using h

/-- The same statement, phrased with the named `chartPullback`. -/
theorem existsUnique_measure_of_cocycle' (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (ρ : M → E → ℝ≥0∞) (hρ : ∀ x, Measurable (ρ x)) (hcoc : CocycleFamily (M := M) I ρ) :
    ∃! ν : Measure M, ∀ x : M,
      ν.restrict (chartAt H x).source
        = (chartPullback I x (μ.withDensity (ρ x))).restrict (chartAt H x).source :=
  MeasureTheory.Measure.existsUnique_of_chartAt
    (fun x x' => chartPullback_compat (n := n) hn μ hρ hcoc x x')

/-- **The glued measure computes in charts.**  The unique measure of the capstone assigns to a
measurable subset of a chart source the `μ.withDensity (ρ x)`-measure of its chart image — i.e.
the coordinate integral `∫ ρ x dμ` over the image.  This is the formula one actually uses. -/
theorem exists_measure_apply_of_cocycle (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (ρ : M → E → ℝ≥0∞) (hρ : ∀ x, Measurable (ρ x)) (hcoc : CocycleFamily (M := M) I ρ) :
    ∃ ν : Measure M, (∀ x : M, ν.restrict (chartAt H x).source
        = (chartPullback I x (μ.withDensity (ρ x))).restrict (chartAt H x).source)
      ∧ ∀ (x : M) (s : Set M), MeasurableSet s → s ⊆ (chartAt H x).source →
        ν s = ∫⁻ y in extChartAt I x '' s, ρ x y ∂μ := by
  obtain ⟨ν, hν, -⟩ := existsUnique_measure_of_cocycle' (n := n) hn μ ρ hρ hcoc
  refine ⟨ν, hν, fun x s hs hsub => ?_⟩
  have h1 : ν s = (ν.restrict (chartAt H x).source) s := by
    rw [Measure.restrict_apply hs, inter_eq_self_of_subset_left hsub]
  rw [h1, hν x, Measure.restrict_apply hs, inter_eq_self_of_subset_left hsub,
    chartPullback_apply x _ hs hsub,
    withDensity_apply _ (measurableSet_extChartAt_image x hs hsub)]

end Capstone

end SteklovLean

/-! ## 4. Non-vacuity on a manifold WITH boundary and two DISTINCT charts

The obvious witnesses prove nothing: the zero density is degenerate, and `E` with the identity
model has `chartAt E x` equal to the identity chart for EVERY `x`, so no transition map is ever
non-trivial and the cocycle hypothesis is never exercised.

Below the capstone is instantiated instead on `M = Set.Icc (0:ℝ) 1`, modelled on `EuclideanHalfSpace 1`
with corners, whose atlas has two distinct charts (`SteklovLean.charts_ne`), with the CONSTANT
density `1` — and the resulting measure is shown to be NONZERO. -/

open scoped Manifold

namespace RefIcc

abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev MI := SteklovLean.MIcc

def e1 : E1 := WithLp.toLp 2 (fun _ => (1 : ℝ))

theorem extL (x : MI) (h : (x : ℝ) < 1) (p : MI) :
    extChartAt (𝓡∂ 1) x p = WithLp.toLp 2 (fun _ => (p : ℝ)) := by
  rw [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    Icc_chartedSpaceChartAt_of_le_top h]
  ext i
  have : i = 0 := Subsingleton.elim i 0
  subst this
  simp [IccLeftChart_apply, modelWithCornersEuclideanHalfSpace]

theorem extR (x : MI) (h : (1 : ℝ) ≤ (x : ℝ)) (p : MI) :
    extChartAt (𝓡∂ 1) x p = WithLp.toLp 2 (fun _ => 1 - (p : ℝ)) := by
  rw [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    Icc_chartedSpaceChartAt_of_top_le h]
  ext i
  have : i = 0 := Subsingleton.elim i 0
  subst this
  simp [IccRightChart_apply, modelWithCornersEuclideanHalfSpace]

theorem ext_reflect (x x' : MI) (h : (1 : ℝ) ≤ (x : ℝ)) (h' : (x' : ℝ) < 1) (p : MI) :
    extChartAt (𝓡∂ 1) x p = e1 - extChartAt (𝓡∂ 1) x' p := by
  rw [extR x h p, extL x' h' p]; ext i; simp [e1]

theorem ext_reflect' (x x' : MI) (h : (x : ℝ) < 1) (h' : (1 : ℝ) ≤ (x' : ℝ)) (p : MI) :
    extChartAt (𝓡∂ 1) x p = e1 - extChartAt (𝓡∂ 1) x' p := by
  rw [extL x h p, extR x' h' p]; ext i; simp [e1]

theorem ext_eq_of_chart_eq (x x' : MI)
    (h : chartAt (EuclideanHalfSpace 1) x = chartAt (EuclideanHalfSpace 1) x') :
    extChartAt (𝓡∂ 1) x = extChartAt (𝓡∂ 1) x' := by
  rw [extChartAt, extChartAt, h]

/-! ## determinants -/

theorem det_id : (ContinuousLinearMap.id ℝ E1).det = 1 := by
  simp [ContinuousLinearMap.det]

theorem det_neg_id : (-ContinuousLinearMap.id ℝ E1).det = -1 := by
  have h : (-ContinuousLinearMap.id ℝ E1).toLinearMap = (-1 : ℝ) • LinearMap.id := by
    ext v; simp
  rw [ContinuousLinearMap.det, h, LinearMap.det_smul, LinearMap.det_id,
    finrank_euclideanSpace_fin]
  norm_num

/-! ## the transition map on the overlap -/

/-- abbreviation for the overlap of the two extended charts -/
def S (x x' : MI) : Set E1 :=
  ((extChartAt (𝓡∂ 1) x').symm.trans (extChartAt (𝓡∂ 1) x)).source

theorem S_subset_target (x x' : MI) : S x x' ⊆ (extChartAt (𝓡∂ 1) x').target := by
  intro v hv
  rw [S, PartialEquiv.trans_source, PartialEquiv.symm_source] at hv
  exact hv.1

/-- the transition map is the identity on the overlap when the two charts coincide -/
theorem trans_eqOn_id (x x' : MI)
    (h : chartAt (EuclideanHalfSpace 1) x = chartAt (EuclideanHalfSpace 1) x') :
    EqOn (↑(extChartAt (𝓡∂ 1) x) ∘ ↑(extChartAt (𝓡∂ 1) x').symm) id (S x x') := by
  intro v hv
  have hv' : v ∈ (extChartAt (𝓡∂ 1) x').target := S_subset_target x x' hv
  simp only [Function.comp_apply, id_eq, ext_eq_of_chart_eq x x' h]
  exact (extChartAt (𝓡∂ 1) x').right_inv hv'

/-- the transition map is the reflection on the overlap when the charts are opposite -/
theorem trans_eqOn_reflect (x x' : MI)
    (hrefl : ∀ p : MI, extChartAt (𝓡∂ 1) x p = e1 - extChartAt (𝓡∂ 1) x' p) :
    EqOn (↑(extChartAt (𝓡∂ 1) x) ∘ ↑(extChartAt (𝓡∂ 1) x').symm)
      (fun v => e1 - v) (S x x') := by
  intro v hv
  have hv' : v ∈ (extChartAt (𝓡∂ 1) x').target := S_subset_target x x' hv
  simp only [Function.comp_apply]
  rw [hrefl ((extChartAt (𝓡∂ 1) x').symm v), (extChartAt (𝓡∂ 1) x').right_inv hv']


theorem uniqueDiff (x x' : MI) {y : E1} (hy : y ∈ S x x') :
    UniqueDiffWithinAt ℝ (S x x') y :=
  SteklovLean.uniqueDiffOn_ext_coord_change_source (I := 𝓡∂ 1) x x' y hy

theorem fderiv_id_case (x x' : MI)
    (h : chartAt (EuclideanHalfSpace 1) x = chartAt (EuclideanHalfSpace 1) x')
    {y : E1} (hy : y ∈ S x x') :
    fderivWithin ℝ (↑(extChartAt (𝓡∂ 1) x) ∘ ↑(extChartAt (𝓡∂ 1) x').symm) (S x x') y
      = ContinuousLinearMap.id ℝ E1 := by
  have heq := trans_eqOn_id x x' h
  rw [fderivWithin_congr heq (heq hy)]
  exact fderivWithin_id (uniqueDiff x x' hy)

theorem fderiv_refl_case (x x' : MI)
    (hrefl : ∀ p : MI, extChartAt (𝓡∂ 1) x p = e1 - extChartAt (𝓡∂ 1) x' p)
    {y : E1} (hy : y ∈ S x x') :
    fderivWithin ℝ (↑(extChartAt (𝓡∂ 1) x) ∘ ↑(extChartAt (𝓡∂ 1) x').symm) (S x x') y
      = -ContinuousLinearMap.id ℝ E1 := by
  have heq := trans_eqOn_reflect x x' hrefl
  rw [fderivWithin_congr heq (heq hy)]
  have : (fun v : E1 => e1 - v) = fun v : E1 => e1 - id v := rfl
  rw [this, fderivWithin_const_sub (uniqueDiff x x' hy), fderivWithin_id (uniqueDiff x x' hy)]

/-- **The Jacobian factor of every Icc-chart transition has absolute determinant 1.** -/
theorem jac_eq_one (x x' : MI) {y : E1} (hy : y ∈ S x x') :
    |(fderivWithin ℝ (↑(extChartAt (𝓡∂ 1) x) ∘ ↑(extChartAt (𝓡∂ 1) x').symm)
        (S x x') y).det| = 1 := by
  by_cases hx : (x : ℝ) < 1 <;> by_cases hx' : (x' : ℝ) < 1
  · rw [fderiv_id_case x x' (by
      rw [Icc_chartedSpaceChartAt_of_le_top hx, Icc_chartedSpaceChartAt_of_le_top hx']) hy,
      det_id]
    norm_num
  · rw [fderiv_refl_case x x' (ext_reflect' x x' hx (not_lt.mp hx')) hy, det_neg_id]
    norm_num
  · rw [fderiv_refl_case x x' (ext_reflect x x' (not_lt.mp hx) hx') hy, det_neg_id]
    norm_num
  · rw [fderiv_id_case x x' (by
      rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.mp hx),
        Icc_chartedSpaceChartAt_of_top_le (not_lt.mp hx')]) hy,
      det_id]
    norm_num

/-! ## step 4: the constant density 1 IS a cocycle family on the Icc manifold -/

/-- restated with the raw overlap set (defeq to `S x x'`) -/
theorem jac_eq_one' (x x' : MI) {y : E1}
    (hy : y ∈ ((extChartAt (𝓡∂ 1) x').symm.trans (extChartAt (𝓡∂ 1) x)).source) :
    |(fderivWithin ℝ (↑(extChartAt (𝓡∂ 1) x) ∘ ↑(extChartAt (𝓡∂ 1) x').symm)
        ((extChartAt (𝓡∂ 1) x').symm.trans (extChartAt (𝓡∂ 1) x)).source y).det| = 1 :=
  jac_eq_one x x' hy

/-- **A NONZERO cocycle family on a manifold with boundary and two distinct charts.** -/
theorem cocycleFamily_icc_one :
    SteklovLean.CocycleFamily (M := MI) (𝓡∂ 1) (fun _ => fun _ => (1 : ℝ≥0∞)) := by
  intro x x' y hy
  rw [jac_eq_one' x x' hy]
  simp

/-- **The capstone fires on `Icc 0 1`.** -/
theorem icc_existsUnique :
    ∃! ν : Measure MI, ∀ x : MI,
      ν.restrict (chartAt (EuclideanHalfSpace 1) x).source
        = (Measure.map (extChartAt (𝓡∂ 1) x).symm
            (((volume : Measure E1).withDensity (fun _ => (1 : ℝ≥0∞))).restrict
              (extChartAt (𝓡∂ 1) x).target)).restrict
          (chartAt (EuclideanHalfSpace 1) x).source :=
  SteklovLean.existsUnique_measure_of_cocycle (I := 𝓡∂ 1) (M := MI) (n := 2) (by norm_num)
    (volume : Measure E1) _ (fun _ => measurable_const) cocycleFamily_icc_one

/-! ## step 5: is the measure it produces actually NONZERO? -/

/-- the left chart source, as a subset of the manifold -/
def Lsrc : Set MI := (chartAt (EuclideanHalfSpace 1) (⊥ : MI)).source

theorem isOpen_Lsrc : IsOpen Lsrc := (chartAt (EuclideanHalfSpace 1) (⊥ : MI)).open_source

/-- the chart image of the left chart source contains the open strip `0 < v 0 < 1` -/
theorem Sopen_subset_image : SteklovLean.Sopen ⊆ extChartAt (𝓡∂ 1) (⊥ : MI) '' Lsrc := by
  rintro v ⟨hv0, hv1⟩
  have hp : (⟨v 0, ⟨hv0.le, hv1.le⟩⟩ : MI) ∈ Lsrc := by
    rw [Lsrc, SteklovLean.chart_bot]; exact hv1
  refine ⟨⟨v 0, ⟨hv0.le, hv1.le⟩⟩, hp, ?_⟩
  rw [extL (⊥ : MI) (by norm_num) _]
  ext i
  have : i = 0 := Subsingleton.elim i 0
  subst this
  rfl

/-- **The glued measure on `Icc 0 1` has strictly positive total mass.**  So the capstone's
conclusion is NOT satisfied by the zero measure: the produced measure genuinely depends on the
density. -/
theorem icc_measure_pos :
    ∃ ν : Measure MI,
      (∀ x : MI, ν.restrict (chartAt (EuclideanHalfSpace 1) x).source
        = (SteklovLean.chartPullback (𝓡∂ 1) x
            ((volume : Measure E1).withDensity (fun _ => (1 : ℝ≥0∞)))).restrict
          (chartAt (EuclideanHalfSpace 1) x).source)
      ∧ 0 < ν univ := by
  obtain ⟨ν, hrestr, happly⟩ :=
    SteklovLean.exists_measure_apply_of_cocycle (I := 𝓡∂ 1) (M := MI) (n := 2) (by norm_num)
      (volume : Measure E1) _ (fun _ => measurable_const) cocycleFamily_icc_one
  refine ⟨ν, hrestr, ?_⟩
  have hL := happly (⊥ : MI) Lsrc isOpen_Lsrc.measurableSet (subset_refl _)
  have h1 : ν Lsrc = volume (extChartAt (𝓡∂ 1) (⊥ : MI) '' Lsrc) := by
    rw [hL, setLIntegral_one]
  have h2 : 0 < volume (extChartAt (𝓡∂ 1) (⊥ : MI) '' Lsrc) :=
    lt_of_lt_of_le
      (SteklovLean.isOpen_Sopen.measure_pos volume SteklovLean.Sopen_nonempty)
      (measure_mono Sopen_subset_image)
  exact lt_of_lt_of_le (h1 ▸ h2) (measure_mono (subset_univ _))

/-! ## step 6: with the ZERO density the unique measure is ZERO — so the conclusion really
does depend on `ρ`, and is not an identity that any measure satisfies. -/

theorem icc_zero_density :
    (∀ x : MI, (0 : Measure MI).restrict (chartAt (EuclideanHalfSpace 1) x).source
      = (SteklovLean.chartPullback (𝓡∂ 1) x
          ((volume : Measure E1).withDensity (fun _ => (0 : ℝ≥0∞)))).restrict
        (chartAt (EuclideanHalfSpace 1) x).source) := by
  intro x
  rw [show ((fun _ => (0 : ℝ≥0∞)) : E1 → ℝ≥0∞) = 0 from rfl, withDensity_zero,
    SteklovLean.chartPullback]
  simp

/-! ## step 7: IS THE COCYCLE HYPOTHESIS LOAD-BEARING?

If the `∃!` conclusion held for an arbitrary family `ρ`, the theorem would be worthless.  It
does not: below is an explicit NON-cocycle family on `Icc 0 1` (density `1` in the left chart,
density `0` in the right chart) for which NO measure at all satisfies the conclusion. -/

/-- density `1` in the left chart, `0` in the right chart — NOT a cocycle family -/
def rhoBad : MI → E1 → ℝ≥0∞ := fun x _ => if (x : ℝ) < 1 then 1 else 0

def Rsrc : Set MI := (chartAt (EuclideanHalfSpace 1) (⊤ : MI)).source
def W : Set MI := Lsrc ∩ Rsrc

theorem measurableSet_W : MeasurableSet W :=
  (isOpen_Lsrc.inter (chartAt (EuclideanHalfSpace 1) (⊤ : MI)).open_source).measurableSet

theorem W_sub_L : W ⊆ (chartAt (EuclideanHalfSpace 1) (⊥ : MI)).source := inter_subset_left
theorem W_sub_R : W ⊆ (chartAt (EuclideanHalfSpace 1) (⊤ : MI)).source := inter_subset_right

theorem Sopen_subset_image_W : SteklovLean.Sopen ⊆ extChartAt (𝓡∂ 1) (⊥ : MI) '' W := by
  rintro v ⟨hv0, hv1⟩
  have hpL : (⟨v 0, ⟨hv0.le, hv1.le⟩⟩ : MI) ∈ Lsrc := by
    rw [Lsrc, SteklovLean.chart_bot]; exact hv1
  have hpR : (⟨v 0, ⟨hv0.le, hv1.le⟩⟩ : MI) ∈ Rsrc := by
    rw [Rsrc, SteklovLean.chart_top]; exact hv0
  refine ⟨⟨v 0, ⟨hv0.le, hv1.le⟩⟩, ⟨hpL, hpR⟩, ?_⟩
  rw [extL (⊥ : MI) (by norm_num) _]
  ext i
  have : i = 0 := Subsingleton.elim i 0
  subst this
  rfl

theorem rhoBad_bot : rhoBad (⊥ : MI) = 1 := by
  funext y; rw [rhoBad]; norm_num

theorem rhoBad_top : rhoBad (⊤ : MI) = 0 := by
  funext y; rw [rhoBad]; norm_num

/-- **The cocycle hypothesis cannot be dropped.**  For `rhoBad` the conclusion of the capstone
is satisfied by NO measure whatsoever. -/
theorem icc_no_measure_for_rhoBad :
    ¬ ∃ ν : Measure MI, ∀ x : MI,
      ν.restrict (chartAt (EuclideanHalfSpace 1) x).source
        = (SteklovLean.chartPullback (𝓡∂ 1) x
            ((volume : Measure E1).withDensity (rhoBad x))).restrict
          (chartAt (EuclideanHalfSpace 1) x).source := by
  rintro ⟨ν, hν⟩
  have key : ∀ x : MI, W ⊆ (chartAt (EuclideanHalfSpace 1) x).source →
      ν W = ((volume : Measure E1).withDensity (rhoBad x)) (extChartAt (𝓡∂ 1) x '' W) := by
    intro x hsub
    have h := congrArg (fun m : Measure MI => m W) (hν x)
    simp only [Measure.restrict_apply measurableSet_W,
      inter_eq_self_of_subset_left hsub] at h
    rw [h, SteklovLean.chartPullback_apply x _ measurableSet_W hsub]
  have hL := key (⊥ : MI) W_sub_L
  have hR := key (⊤ : MI) W_sub_R
  rw [rhoBad_bot, withDensity_one] at hL
  rw [rhoBad_top, withDensity_zero] at hR
  have hpos : 0 < volume (extChartAt (𝓡∂ 1) (⊥ : MI) '' W) :=
    lt_of_lt_of_le
      (SteklovLean.isOpen_Sopen.measure_pos volume SteklovLean.Sopen_nonempty)
      (measure_mono Sopen_subset_image_W)
  rw [hL] at hR
  exact absurd hR (ne_of_gt hpos)

/-! ## step 8: the chart pullback is already supported on the chart source, so the extra
`.restrict (chartAt H x).source` on the right-hand side of the capstone is NOT a weakening —
the statement really is "restriction to the chart source = the pullback". -/

theorem chartPullback_restrict_self {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace H]
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] (x : M) (ν : Measure E) :
    (SteklovLean.chartPullback I x ν).restrict (chartAt H x).source
      = SteklovLean.chartPullback I x ν := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  exact SteklovLean.chartPullback_apply_compl x ν
    (chartAt H x).open_source.measurableSet.compl (subset_refl _)


end RefIcc



section AxiomCheck
/-- info: 'SteklovLean.measurableSet_extChartAt_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.measurableSet_extChartAt_target
/-- info: 'SteklovLean.ext_coord_change_source_eq_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ext_coord_change_source_eq_target
/-- info: 'SteklovLean.measurableSet_ext_coord_change_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.measurableSet_ext_coord_change_target
/-- info: 'SteklovLean.measurable_chartPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.measurable_chartPull
/-- info: 'SteklovLean.chartPullback_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.chartPullback_eq
/-- info: 'SteklovLean.chartPullback_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.chartPullback_apply
/-- info: 'SteklovLean.chartPullback_apply_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.chartPullback_apply_compl
/-- info: 'SteklovLean.restrict_chartPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.restrict_chartPullback
/-- info: 'SteklovLean.map_symm_comp_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.map_symm_comp_ext_coord_change
/-- info: 'SteklovLean.halfA_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.halfA_of_family
/-- info: 'SteklovLean.chartPullback_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.chartPullback_compat
/-- info: 'SteklovLean.existsUnique_measure_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.existsUnique_measure_of_cocycle
/-- info: 'SteklovLean.existsUnique_measure_of_cocycle'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.existsUnique_measure_of_cocycle'
/-- info: 'SteklovLean.exists_measure_apply_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_measure_apply_of_cocycle
/-- info: 'RefIcc.jac_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefIcc.jac_eq_one
/-- info: 'RefIcc.cocycleFamily_icc_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefIcc.cocycleFamily_icc_one
/-- info: 'RefIcc.icc_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefIcc.icc_existsUnique
/-- info: 'RefIcc.icc_measure_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefIcc.icc_measure_pos
/-- info: 'RefIcc.icc_no_measure_for_rhoBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefIcc.icc_no_measure_for_rhoBad
end AxiomCheck
