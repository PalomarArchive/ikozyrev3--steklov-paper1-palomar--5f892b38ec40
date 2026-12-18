module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ClosableManifold

@[expose] public section

/-!
# Pushing a chart-local function back to the manifold

`SteklovLean.ClosableManifold.chartRep` reads a function on `M` inside a chart.  This file is the
other direction: a function `w` on the model space `E`, compactly supported inside the honest part
`chartU I x₀` of the chart target, is carried back to a function on `M`.

The transport is smooth.  Two open sets cover `M`: the chart source, where the transport is
literally `w ∘ extChartAt`, and the complement of the compact set `(extChartAt I x₀).symm ''
tsupport w`, where it vanishes identically.  Hausdorffness is what makes the second set open, and
it is genuinely needed: on the line with two origins the transport of a bump at `0` is
discontinuous at the second origin.
-/

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold ContDiff

noncomputable section

namespace SteklovLean.ChartPush

open SteklovLean SteklovLean.ClosableManifold

section Basic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-! ## 1. The definition -/

/-- **The transport of a chart-local function back to the manifold**: `w` read through the chart
on the chart source, and `0` off it.  This is `Set.indicator` of
`fun z ↦ w (extChartAt I x₀ z)`, i.e. literally
`fun z ↦ if z ∈ (chartAt H x₀).source then w (extChartAt I x₀ z) else 0`. -/
def chartPush (x₀ : M) (w : E → ℝ) : M → ℝ :=
  Set.indicator (chartAt H x₀).source (fun z ↦ w (extChartAt I x₀ z))

open scoped Classical in
/-- the definition, in the `if … then … else` form -/
theorem chartPush_def (x₀ : M) (w : E → ℝ) (z : M) :
    chartPush I x₀ w z =
      if z ∈ (chartAt H x₀).source then w (extChartAt I x₀ z) else 0 :=
  Set.indicator_apply _ _ _

/-- **(1)** on the chart source the transport is `w` read through the chart -/
theorem chartPush_eq_of_mem (x₀ : M) (w : E → ℝ) {z : M} (hz : z ∈ (chartAt H x₀).source) :
    chartPush I x₀ w z = w (extChartAt I x₀ z) :=
  Set.indicator_of_mem hz _

/-- **(2)** off the chart source the transport vanishes -/
theorem chartPush_eq_zero (x₀ : M) (w : E → ℝ) {z : M} (hz : z ∉ (chartAt H x₀).source) :
    chartPush I x₀ w z = 0 :=
  Set.indicator_of_notMem hz _

/-! ## 2. Where the transport lives

Everything is controlled by the compact set `chartSupp = (extChartAt I x₀).symm '' tsupport w`. -/

/-- the chart image of the support of `w`: the set outside which the transport vanishes -/
def chartSupp (x₀ : M) (w : E → ℝ) : Set M := (extChartAt I x₀).symm '' (tsupport w)

theorem chartSupp_subset_source {x₀ : M} {w : E → ℝ}
    (hsub : tsupport w ⊆ (extChartAt I x₀).target) :
    chartSupp I x₀ w ⊆ (chartAt H x₀).source := by
  rintro _ ⟨y, hy, rfl⟩
  have := (extChartAt I x₀).map_target (hsub hy)
  rwa [extChartAt_source] at this

/-- the transport vanishes off `chartSupp` -/
theorem chartPush_eq_zero_of_notMem_chartSupp (x₀ : M) {w : E → ℝ} {z : M}
    (hz : z ∉ chartSupp I x₀ w) : chartPush I x₀ w z = 0 := by
  by_cases hzs : z ∈ (chartAt H x₀).source
  · rw [chartPush_eq_of_mem I x₀ w hzs]
    by_contra hne
    refine hz ⟨extChartAt I x₀ z, subset_tsupport w hne, ?_⟩
    exact (extChartAt I x₀).left_inv (by rwa [extChartAt_source])
  · exact chartPush_eq_zero I x₀ w hzs

theorem support_chartPush_subset (x₀ : M) (w : E → ℝ) :
    Function.support (chartPush I x₀ w) ⊆ chartSupp I x₀ w := by
  intro z hz
  by_contra h
  exact hz (chartPush_eq_zero_of_notMem_chartSupp I x₀ h)

/-- `chartSupp` is compact: the continuous image of a compact set under the chart inverse -/
theorem isCompact_chartSupp {x₀ : M} {w : E → ℝ} (hcs : HasCompactSupport w)
    (hsub : tsupport w ⊆ (extChartAt I x₀).target) : IsCompact (chartSupp I x₀ w) :=
  hcs.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hsub)

/-! ## 3. Compact support -/

/-- **(4)** the transport has compact support -/
theorem hasCompactSupport_chartPush [T2Space M] {x₀ : M} {w : E → ℝ} (hcs : HasCompactSupport w)
    (hsub : tsupport w ⊆ (extChartAt I x₀).target) :
    HasCompactSupport (chartPush I x₀ w) := by
  have hK : IsCompact (chartSupp I x₀ w) := isCompact_chartSupp I hcs hsub
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal (support_chartPush_subset I x₀ w) hK.isClosed)

/-- If the model support lies in the chart target, the full topological support of its push lies
inside the chart source. -/
theorem tsupport_chartPush_subset_source [T2Space M] {x₀ : M} {w : E → ℝ}
    (hcs : HasCompactSupport w) (hsub : tsupport w ⊆ (extChartAt I x₀).target) :
    tsupport (chartPush I x₀ w) ⊆ (chartAt H x₀).source := by
  have hK : IsCompact (chartSupp I x₀ w) := isCompact_chartSupp I hcs hsub
  exact (closure_minimal (support_chartPush_subset I x₀ w) hK.isClosed).trans
    (chartSupp_subset_source I hsub)

/-! ## 4. Smoothness — the crux -/

/-- **(3) The transport is `C^n`.**  On the open chart source it is `w ∘ extChartAt`, a composite
of `C^n` maps; on the open complement of the compact set `chartSupp` it is identically `0`; and
the two sets cover `M`, since `chartSupp` is contained in the chart source. -/
theorem contMDiff_chartPush [T2Space M] {n : WithTop ℕ∞} [IsManifold I n M] (x₀ : M) {w : E → ℝ}
    (hw : ContDiff ℝ n w) (hcs : HasCompactSupport w)
    (hsub : tsupport w ⊆ (extChartAt I x₀).target) :
    ContMDiff I 𝓘(ℝ, ℝ) n (chartPush I x₀ w) := by
  have hK : IsCompact (chartSupp I x₀ w) := isCompact_chartSupp I hcs hsub
  intro z
  by_cases hz : z ∈ (chartAt H x₀).source
  · -- on the open chart source the transport IS `w ∘ extChartAt`
    have hEq : chartPush I x₀ w =ᶠ[𝓝 z] (w ∘ (extChartAt I x₀)) := by
      filter_upwards [(chartAt H x₀).open_source.mem_nhds hz] with y hy
      exact chartPush_eq_of_mem I x₀ w hy
    exact ContMDiffAt.congr_of_eventuallyEq
      ((hw.contMDiff.contMDiffAt).comp z (contMDiffAt_extChartAt' hz)) hEq
  · -- off the chart source the transport is locally `0`
    have hzK : z ∉ chartSupp I x₀ w := fun h ↦ hz (chartSupp_subset_source I hsub h)
    have hnhds : (chartSupp I x₀ w)ᶜ ∈ 𝓝 z := hK.isClosed.compl_mem_nhds hzK
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun _ : M ↦ (0 : ℝ))
      (contMDiffAt_const (c := (0 : ℝ))) ?_
    filter_upwards [hnhds] with y hy
    exact chartPush_eq_zero_of_notMem_chartSupp I x₀ hy

end Basic

/-! ## 5. The `chartU` form, and the round trip

`chartU I x₀ = (extChartAt I x₀).target ∩ interior (range I)` is the honest, open part of the chart
target that `SteklovLean.ClosableManifold` works on, so this is the form an application meets. -/

section ChartU

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

theorem chartU_subset_target' (x₀ : M) : chartU I x₀ ⊆ (extChartAt I x₀).target :=
  fun _ hy ↦ hy.1

/-- **(3′) smoothness, with the support inside `chartU`** -/
theorem contMDiff_chartPush_of_chartU [T2Space M] {n : WithTop ℕ∞} [IsManifold I n M] (x₀ : M)
    {w : E → ℝ} (hw : ContDiff ℝ n w) (hcs : HasCompactSupport w)
    (hsub : tsupport w ⊆ chartU I x₀) :
    ContMDiff I 𝓘(ℝ, ℝ) n (chartPush I x₀ w) :=
  contMDiff_chartPush I x₀ hw hcs (hsub.trans (chartU_subset_target' I x₀))

/-- **(4′) compact support, with the support inside `chartU`** -/
theorem hasCompactSupport_chartPush_of_chartU [T2Space M] {x₀ : M} {w : E → ℝ}
    (hcs : HasCompactSupport w) (hsub : tsupport w ⊆ chartU I x₀) :
    HasCompactSupport (chartPush I x₀ w) :=
  hasCompactSupport_chartPush I hcs (hsub.trans (chartU_subset_target' I x₀))

/-- **(5) the round trip**: reading the transport back inside the chart returns `w`. -/
theorem chartRep_chartPush (x₀ : M) (w : E → ℝ) {y : E} (hy : y ∈ chartU I x₀) :
    chartRep I x₀ (chartPush I x₀ w) y = w y := by
  have hyt : y ∈ (extChartAt I x₀).target := hy.1
  have hzs : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    have := (extChartAt I x₀).map_target hyt
    rwa [extChartAt_source] at this
  rw [chartRep, Set.indicator_of_mem hy, chartPull_eqOn x₀ hyt,
    chartPush_eq_of_mem I x₀ w hzs, (extChartAt I x₀).right_inv hyt]

end ChartU

/-! ## 6. Non-vacuity

The hypotheses are satisfiable: on the model manifold `M = E = H = ℝ` the honest part of the chart
is all of `ℝ`, so *every* compactly supported smooth function is transported. -/

section Witness

example {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hcs : HasCompactSupport w) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (chartPush (M := ℝ) 𝓘(ℝ, ℝ) 0 w) := by
  refine contMDiff_chartPush_of_chartU 𝓘(ℝ, ℝ) 0 hw hcs ?_
  have h : chartU (M := ℝ) 𝓘(ℝ, ℝ) 0 = Set.univ := by
    simp [chartU, chartAt_self_eq]
  rw [h]
  exact Set.subset_univ _

example (w : ℝ → ℝ) {y : ℝ} : chartRep (M := ℝ) 𝓘(ℝ, ℝ) 0 (chartPush 𝓘(ℝ, ℝ) 0 w) y = w y := by
  refine chartRep_chartPush 𝓘(ℝ, ℝ) 0 w ?_
  simp [chartU, chartAt_self_eq]

end Witness

section AxiomCheck

/-- info: 'SteklovLean.ChartPush.tsupport_chartPush_subset_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartPush.tsupport_chartPush_subset_source

end AxiomCheck

end SteklovLean.ChartPush
