module

public import SteklovLean.OriginalHessianPhysicalL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Module Filter
open scoped ContDiff Topology Manifold
namespace SteklovLean.CompactInteriorChartNeighbourhood
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- A chart-centred interior point has a compact model neighbourhood inside
the weak domain whose physical image lies in any prescribed open neighbourhood. -/
theorem exists_compact (c : M) (hc : c ∈ I.interior M)
    {S : Set E} (hS : IsOpen S) (hcS : extChartAt I c c ∈ S)
    {U : Set M} (hU : IsOpen U) (hcU : c ∈ U) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ S ∧ K ⊆ ClosableManifold.chartU I c ∧
      (∀ y ∈ K, (extChartAt I c).symm y ∈ U) ∧
      ∃ V : Set M, IsOpen V ∧ c ∈ V ∧ V ⊆ (extChartAt I c).symm '' K := by
  have hz : extChartAt I c c ∈ ClosableManifold.chartU I c :=
    (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I c c (mem_extChartAt_source c)).mpr hc
  have htarget : (extChartAt I c).target ∈ 𝓝 (extChartAt I c c) :=
    Filter.mem_of_superset ((ClosableManifold.isOpen_chartU I c).mem_nhds hz) inter_subset_left
  have hcont := (continuousOn_extChartAt_symm c).continuousAt htarget
  have hinv : (extChartAt I c).symm (extChartAt I c c) = c :=
    (extChartAt I c).left_inv (mem_extChartAt_source c)
  have hpre : (extChartAt I c).symm ⁻¹' U ∈ 𝓝 (extChartAt I c c) :=
    hcont.preimage_mem_nhds (by simpa only [hinv] using hU.mem_nhds hcU)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hS.mem_nhds hcS)
      ((ClosableManifold.isOpen_chartU I c).mem_nhds hz)) hpre)
  let K := Metric.closedBall (extChartAt I c c) r
  let V := (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' Metric.ball (extChartAt I c c) r
  refine ⟨K, isCompact_closedBall _ _, (fun y hy ↦ (hball hy).1.1),
    (fun y hy ↦ (hball hy).1.2), (fun y hy ↦ (hball hy).2), V, ?_, ?_, ?_⟩
  · exact (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c)
      Metric.isOpen_ball
  · exact ⟨mem_extChartAt_source c, Metric.mem_ball_self hr⟩
  · intro p hp
    exact ⟨extChartAt I c p, Metric.ball_subset_closedBall hp.2, (extChartAt I c).left_inv hp.1⟩

end SteklovLean.CompactInteriorChartNeighbourhood

/-- info: 'SteklovLean.CompactInteriorChartNeighbourhood.exists_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactInteriorChartNeighbourhood.exists_compact
