module

public import SteklovLean.ChartPush
public import SteklovLean.FullChartBoundaryCutoff

@[expose] public section

/-! # Compact smooth chart push preserving physical boundary values
Only the support inside the closed model range must remain in the chart.
An ambient smooth function may cross the model boundary and have a nonzero
physical boundary value. Its push is the original chart-source zero extension.
-/
noncomputable section
open Manifold MeasureTheory Set Filter Function
open scoped Topology Manifold ContDiff
namespace SteklovLean.FullChartCompactPush
open ChartPush

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] (c : M)
  {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
  {w : E → ℝ} (hs : tsupport w ∩ range I ⊆ K)

include hs in
/-- Only the actual model part of the ambient support is used by the push. -/
theorem support_push_subset :
    support (chartPush I c w) ⊆ (extChartAt I c).symm '' K := by
  intro p hp
  have hpS : p ∈ (chartAt H c).source := by
    by_contra hn
    exact hp (chartPush_eq_zero I c w hn)
  have hpS' : p ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hpS
  have hv : w (extChartAt I c p) ≠ 0 := by
    simpa only [mem_support, chartPush_eq_of_mem I c w hpS] using hp
  refine ⟨extChartAt I c p, hs ⟨subset_tsupport w hv,
    extChartAt_target_subset_range c ((extChartAt I c).map_source hpS')⟩,
    (extChartAt I c).left_inv hpS'⟩

include hK hKT hs in
/-- A compact relative model buffer gives a compact physical support. -/
theorem tsupport_push_subset [T2Space M] :
    tsupport (chartPush I c w) ⊆ (extChartAt I c).symm '' K :=
  closure_minimal (support_push_subset I c hs)
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)).isClosed

include hK hKT hs in
/-- The full chart push has compact support even when the ambient support
crosses the boundary of the closed model. -/
theorem compact_push [T2Space M] : HasCompactSupport (chartPush I c w) :=
  (hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_push_subset I c hK hKT hs)

include hK hKT hs in
/-- The topological support remains in the source of the physical chart. -/
theorem tsupport_push_subset_source [T2Space M] :
    tsupport (chartPush I c w) ⊆ (chartAt H c).source := by
  intro p hp
  obtain ⟨y, hy, rfl⟩ := tsupport_push_subset I c hK hKT hs hp
  simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)

/-- The original chart push literally agrees with composition near every
point of the open chart source, including physical boundary points. -/
theorem push_eventually_eq {p : M} (hp : p ∈ (chartAt H c).source) :
    chartPush I c w =ᶠ[𝓝 p] w ∘ extChartAt I c := by
  filter_upwards [(chartAt H c).open_source.mem_nhds hp] with q hq
  exact chartPush_eq_of_mem I c w hq

include hK hKT hs in
/-- Ambient continuity descends through the full chart push.  The compact
relative support makes the zero extension continuous at the chart edge. -/
theorem continuous_push [T2Space M] (hw : Continuous w) :
    Continuous (chartPush I c w) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ (chartAt H c).source
  · have hp' : p ∈ (extChartAt I c).source := by
      simpa only [extChartAt_source] using hp
    have hchart : ContinuousAt (extChartAt I c) p :=
      (continuousOn_extChartAt c).continuousAt
        ((isOpen_extChartAt_source c).mem_nhds hp')
    exact (hw.continuousAt.comp hchart).congr_of_eventuallyEq
      (push_eventually_eq I c hp)
  · have hn : p ∉ tsupport (chartPush I c w) := fun h ↦ hp
      (tsupport_push_subset_source I c hK hKT hs h)
    exact continuousAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hn)

include hK hKT hs in
/-- Ambient smoothness descends to the whole manifold with boundary.
The compact relative support justifies zero extension at the chart edge. -/
theorem smooth_push [T2Space M] {n : WithTop ℕ∞} [IsManifold I n M]
    (hw : ContDiff ℝ n w) : ContMDiff I 𝓘(ℝ, ℝ) n (chartPush I c w) := by
  intro p
  by_cases hp : p ∈ (chartAt H c).source
  · exact ((hw.contMDiff.contMDiffAt).comp p (contMDiffAt_extChartAt' hp)).congr_of_eventuallyEq
      (push_eventually_eq I c hp)
  · have hn : p ∉ tsupport (chartPush I c w) := fun h ↦ hp
      (tsupport_push_subset_source I c hK hKT hs h)
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hn)

/-- Reading the pushed function back at any full chart target point returns
the original scalar, with no interior or zero-boundary restriction. -/
theorem push_inverse {y : E} (hy : y ∈ (extChartAt I c).target) :
    chartPush I c w ((extChartAt I c).symm y) = w y := by
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy
  rw [chartPush_eq_of_mem I c w hp, (extChartAt I c).right_inv hy]

/-- On the physical chart source the actual differential is the chain rule
covector of the ambient function and the original extended chart. -/
theorem mfderiv_push [IsManifold I 1 M] (hw : Differentiable ℝ w)
    {p : M} (hp : p ∈ (chartAt H c).source) :
    mfderiv I 𝓘(ℝ, ℝ) (chartPush I c w) p =
      (fderiv ℝ w (extChartAt I c p)).comp (mfderiv I 𝓘(ℝ, E) (extChartAt I c) p) := by
  rw [(push_eventually_eq I c hp).mfderiv_eq]
  rw [mfderiv_comp p (hw.mdifferentiable.mdifferentiableAt) ((contMDiffAt_extChartAt' (n := 1) hp).mdifferentiableAt (by simp))]
  rw [mfderiv_eq_fderiv]
  rfl

/-- Geometry produces a compact smooth push equal to one near any chart
source point. In particular, physical boundary points do not force zero trace. -/
theorem exists_push_one_near [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    {p : M} (hp : p ∈ (chartAt H c).source) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ (chartPush I c v) ∧
      HasCompactSupport (chartPush I c v) ∧ chartPush I c v =ᶠ[𝓝 p] 1 := by
  have hp' : p ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hp
  obtain ⟨L, v, hL, hLT, hv, _, hone, hs, _⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff I c ((extChartAt I c).map_source hp')
  refine ⟨v, hv, smooth_push I c hL hLT hs hv, compact_push I c hL hLT hs, ?_⟩
  have he : v ∘ extChartAt I c =ᶠ[𝓝 p] 1 :=
    hone.comp_tendsto ((contMDiffAt_extChartAt' (n := ∞) hp).continuousAt)
  exact (push_eventually_eq I c hp).trans he

end SteklovLean.FullChartCompactPush

/-- info: 'SteklovLean.FullChartCompactPush.support_push_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPush.support_push_subset

/-- info: 'SteklovLean.FullChartCompactPush.tsupport_push_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPush.tsupport_push_subset

/-- info: 'SteklovLean.FullChartCompactPush.compact_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPush.compact_push

/-- info: 'SteklovLean.FullChartCompactPush.tsupport_push_subset_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPush.tsupport_push_subset_source

/-- info: 'SteklovLean.FullChartCompactPush.push_eventually_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPush.push_eventually_eq

/-- info: 'SteklovLean.FullChartCompactPush.continuous_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPush.continuous_push

/-- info: 'SteklovLean.FullChartCompactPush.smooth_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPush.smooth_push

/-- info: 'SteklovLean.FullChartCompactPush.push_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPush.push_inverse

/-- info: 'SteklovLean.FullChartCompactPush.mfderiv_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPush.mfderiv_push

/-- info: 'SteklovLean.FullChartCompactPush.exists_push_one_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPush.exists_push_one_near
