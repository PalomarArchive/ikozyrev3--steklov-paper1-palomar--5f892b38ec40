module

public import SteklovLean.BoundaryInteriorAtlas
public import SteklovLean.FullChartBoundaryCutoff

@[expose] public section

/-!
# Finite physical boundary covers with genuine chart buffers and cutoffs

Every boundary point receives a full chart from the existing countable atlas,
a smooth ambient cutoff, and an open neighborhood with compact closure inside
that chart. The cutoff equals one near every point of the compact core.
Compactness of the actual manifold boundary then supplies a finite subcover.
-/

noncomputable section

open Manifold Set Filter Function Metric
open scoped Manifold Topology ContDiff

namespace SteklovLean.FullChartFiniteBoundaryCover

open BoundaryInteriorAtlas FullChartBoundaryCutoff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  (C : CountableChartCover (M := M) I)

/-- Geometric chart data, with an open covering region inside a compact
core on which the actual ambient cutoff is locally one. No analytic trace
operator or compatibility identity is part of this record. -/
structure Patch where
  chartIndex : ℕ
  anchor : I.boundary M
  buffer : Set E
  compact_buffer : IsCompact buffer
  buffer_subset_target : buffer ⊆ (extChartAt I (C.centres chartIndex)).target
  cutoff : E → ℝ
  smooth_cutoff : ContDiff ℝ ∞ cutoff
  compact_cutoff : HasCompactSupport cutoff
  support_range : tsupport cutoff ∩ range I ⊆ buffer
  support_interior : tsupport cutoff ∩ interior (range I) ⊆ interior buffer
  region : Set M
  core : Set M
  open_region : IsOpen region
  compact_core : IsCompact core
  anchor_mem_region : anchor.val ∈ region
  region_subset_core : region ⊆ core
  core_subset_source : core ⊆ (extChartAt I (C.centres chartIndex)).source
  cutoff_one_on_core : ∀ p ∈ core, cutoff =ᶠ[𝓝 (extChartAt I (C.centres chartIndex) p)] 1

namespace Patch

omit [FiniteDimensional ℝ E]
variable {I C} (P : Patch I C)

/-- The model center is the actual reading of the selected physical boundary point. -/
def modelPoint : E := extChartAt I (C.centres P.chartIndex) P.anchor.val

theorem modelPoint_mem_target : P.modelPoint ∈ (extChartAt I (C.centres P.chartIndex)).target :=
  (extChartAt I (C.centres P.chartIndex)).map_source
    (P.core_subset_source (P.region_subset_core P.anchor_mem_region))

/-- The selected model center is on the physical model boundary in this chart. -/
theorem modelPoint_mem_frontier [IsManifold I ∞ M] : P.modelPoint ∈ frontier (range I) :=
  chart_boundary_image_subset I (C.centres P.chartIndex)
    ⟨P.anchor.val, ⟨P.anchor.property, P.core_subset_source (P.region_subset_core P.anchor_mem_region)⟩, rfl⟩

/-- The compact physical core reads inside the actual model buffer. -/
theorem model_image_core_subset_buffer : extChartAt I (C.centres P.chartIndex) '' P.core ⊆ P.buffer := by
  rintro _ ⟨p, hp, rfl⟩
  have hχ : P.cutoff (extChartAt I (C.centres P.chartIndex) p) = 1 :=
    (P.cutoff_one_on_core p hp).self_of_nhds
  apply P.support_range
  refine ⟨subset_closure (by change P.cutoff _ ≠ 0; rw [hχ]; exact one_ne_zero), ?_⟩
  exact extChartAt_target_subset_range _
    ((extChartAt I (C.centres P.chartIndex)).map_source (P.core_subset_source hp))

/-- The open covering region has compact closure inside its selected core. -/
theorem closure_region_subset_core [T2Space M] : closure P.region ⊆ P.core :=
  closure_minimal P.region_subset_core P.compact_core.isClosed

/-- Every point of the closure still has a neighborhood where the cutoff is one. -/
theorem cutoff_one_near_closure [T2Space M] {p : M} (hp : p ∈ closure P.region) :
    P.cutoff =ᶠ[𝓝 (extChartAt I (C.centres P.chartIndex) p)] 1 :=
  P.cutoff_one_on_core p (P.closure_region_subset_core hp)

end Patch

/-- Full chart geometry constructs all patch data at an actual boundary
point. The compact core is an inverse-chart image of a genuine relative ball. -/
theorem exists_patch_at {p : M} (hp : p ∈ I.boundary M) :
    ∃ P : Patch I C, P.anchor.val = p := by
  obtain ⟨n, hpn⟩ := C.cover p
  let e := extChartAt I (C.centres n)
  let z := e p
  have hz : z ∈ e.target := e.map_source hpn
  obtain ⟨K, χ, hK, hKT, hχ, hχc, hχone, hsupp, hcut⟩ := exists_boundary_cutoff I (C.centres n) hz
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.mp hχone
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hzV)
  let J : Set E := closedBall z (ε / 2) ∩ range I
  have hJV : J ⊆ V := fun _ hy ↦ hball ((closedBall_subset_ball (half_lt_self hε)) hy.1)
  have hJK : J ⊆ K := by
    intro y hy
    have hc : χ y = 1 := hV (hJV hy)
    exact hsupp ⟨subset_closure (by change χ y ≠ 0; rw [hc]; exact one_ne_zero), hy.2⟩
  have hJT : J ⊆ e.target := hJK.trans hKT
  have hJ : IsCompact J := (isCompact_closedBall z (ε / 2)).inter_right I.isClosed_range
  let core : Set M := e.symm '' J
  have hcore : IsCompact core := hJ.image_of_continuousOn
    ((continuousOn_extChartAt_symm (C.centres n)).mono hJT)
  have hcoreS : core ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.symm.map_source (hJT hy)
  have hcoreOne : ∀ q ∈ core, χ =ᶠ[𝓝 (e q)] 1 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [e.right_inv (hJT hy)]
    exact Filter.mem_of_superset (hVo.mem_nhds (hJV hy)) hV
  let U : Set M := e.source ∩ e ⁻¹' ball z (ε / 2)
  have hU : IsOpen U := (continuousOn_extChartAt (C.centres n)).isOpen_inter_preimage
    (by simpa only [extChartAt_source] using (chartAt H (C.centres n)).open_source) isOpen_ball
  have hpU : p ∈ U := ⟨hpn, by simpa only [mem_preimage, z, mem_ball, dist_self] using half_pos hε⟩
  have hUcore : U ⊆ core := by
    intro q hq
    refine ⟨e q, ⟨ball_subset_closedBall hq.2, ?_⟩, e.left_inv hq.1⟩
    exact extChartAt_target_subset_range _ (e.map_source hq.1)
  exact ⟨{
    chartIndex := n
    anchor := ⟨p, hp⟩
    buffer := K
    compact_buffer := hK
    buffer_subset_target := hKT
    cutoff := χ
    smooth_cutoff := hχ
    compact_cutoff := hχc
    support_range := hsupp
    support_interior := hcut
    region := U
    core := core
    open_region := hU
    compact_core := hcore
    anchor_mem_region := hpU
    region_subset_core := hUcore
    core_subset_source := hcoreS
    cutoff_one_on_core := hcoreOne }, rfl⟩

/-- With a chart fixed at the boundary point, the entire compact model buffer can be forced into
any prescribed relative neighborhood of that point. -/
theorem exists_patch_at_buffer_subset {p : M} (hp : p ∈ I.boundary M) (n : ℕ)
    (hpn : p ∈ (extChartAt I (C.centres n)).source) {W : Set E}
    (hW : W ∈ 𝓝[range I] (extChartAt I (C.centres n) p)) :
    ∃ P : Patch I C, P.anchor.val = p ∧ P.chartIndex = n ∧ P.buffer ⊆ W := by
  let e := extChartAt I (C.centres n)
  let z := e p
  have hz : z ∈ e.target := e.map_source hpn
  obtain ⟨K, χ, hK, hKT, hKW, hχ, hχc, hχone, hsupp, hcut⟩ :=
    exists_boundary_cutoff_subset I (C.centres n) hz hW
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.mp hχone
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hzV)
  let J : Set E := closedBall z (ε / 2) ∩ range I
  have hJV : J ⊆ V := fun _ hy ↦ hball ((closedBall_subset_ball (half_lt_self hε)) hy.1)
  have hJK : J ⊆ K := by
    intro y hy
    have hc : χ y = 1 := hV (hJV hy)
    exact hsupp ⟨subset_closure (by change χ y ≠ 0; rw [hc]; exact one_ne_zero), hy.2⟩
  have hJT : J ⊆ e.target := hJK.trans hKT
  have hJ : IsCompact J := (isCompact_closedBall z (ε / 2)).inter_right I.isClosed_range
  let core : Set M := e.symm '' J
  have hcore : IsCompact core := hJ.image_of_continuousOn
    ((continuousOn_extChartAt_symm (C.centres n)).mono hJT)
  have hcoreS : core ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.symm.map_source (hJT hy)
  have hcoreOne : ∀ q ∈ core, χ =ᶠ[𝓝 (e q)] 1 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [e.right_inv (hJT hy)]
    exact Filter.mem_of_superset (hVo.mem_nhds (hJV hy)) hV
  let U : Set M := e.source ∩ e ⁻¹' ball z (ε / 2)
  have hU : IsOpen U := (continuousOn_extChartAt (C.centres n)).isOpen_inter_preimage
    (by simpa only [extChartAt_source] using (chartAt H (C.centres n)).open_source) isOpen_ball
  have hpU : p ∈ U := ⟨hpn, by simpa only [mem_preimage, z, mem_ball, dist_self] using half_pos hε⟩
  have hUcore : U ⊆ core := by
    intro q hq
    refine ⟨e q, ⟨ball_subset_closedBall hq.2, ?_⟩, e.left_inv hq.1⟩
    exact extChartAt_target_subset_range _ (e.map_source hq.1)
  refine ⟨{
    chartIndex := n
    anchor := ⟨p, hp⟩
    buffer := K
    compact_buffer := hK
    buffer_subset_target := hKT
    cutoff := χ
    smooth_cutoff := hχ
    compact_cutoff := hχc
    support_range := hsupp
    support_interior := hcut
    region := U
    core := core
    open_region := hU
    compact_core := hcore
    anchor_mem_region := hpU
    region_subset_core := hUcore
    core_subset_source := hcoreS
    cutoff_one_on_core := hcoreOne }, rfl, rfl, hKW⟩

/-- A patch subordinate to a prescribed coefficient neighborhood, retaining
the `[0,1]` range of the concrete bump cutoff for convex coefficient
localization. -/
theorem exists_patch_at_buffer_subset_bounded {p : M} (hp : p ∈ I.boundary M) (n : ℕ)
    (hpn : p ∈ (extChartAt I (C.centres n)).source) {W : Set E}
    (hW : W ∈ 𝓝[range I] (extChartAt I (C.centres n) p)) :
    ∃ P : Patch I C, P.anchor.val = p ∧ P.chartIndex = n ∧ P.buffer ⊆ W ∧
      ∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1 := by
  let e := extChartAt I (C.centres n)
  let z := e p
  have hz : z ∈ e.target := e.map_source hpn
  obtain ⟨K, χ, hK, hKT, hKW, hχ, hχc, hχrange, hχone, hsupp, hcut⟩ :=
    exists_boundary_cutoff_subset_bounded I (C.centres n) hz hW
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.mp hχone
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hzV)
  let J : Set E := closedBall z (ε / 2) ∩ range I
  have hJV : J ⊆ V :=
    fun _ hy ↦ hball ((closedBall_subset_ball (half_lt_self hε)) hy.1)
  have hJK : J ⊆ K := by
    intro y hy
    have hc : χ y = 1 := hV (hJV hy)
    exact hsupp ⟨subset_closure (by change χ y ≠ 0; rw [hc]; exact one_ne_zero), hy.2⟩
  have hJT : J ⊆ e.target := hJK.trans hKT
  have hJ : IsCompact J :=
    (isCompact_closedBall z (ε / 2)).inter_right I.isClosed_range
  let core : Set M := e.symm '' J
  have hcore : IsCompact core := hJ.image_of_continuousOn
    ((continuousOn_extChartAt_symm (C.centres n)).mono hJT)
  have hcoreS : core ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.symm.map_source (hJT hy)
  have hcoreOne : ∀ q ∈ core, χ =ᶠ[𝓝 (e q)] 1 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [e.right_inv (hJT hy)]
    exact Filter.mem_of_superset (hVo.mem_nhds (hJV hy)) hV
  let U : Set M := e.source ∩ e ⁻¹' ball z (ε / 2)
  have hU : IsOpen U := (continuousOn_extChartAt (C.centres n)).isOpen_inter_preimage
    (by simpa only [extChartAt_source] using (chartAt H (C.centres n)).open_source) isOpen_ball
  have hpU : p ∈ U :=
    ⟨hpn, by simpa only [mem_preimage, z, mem_ball, dist_self] using half_pos hε⟩
  have hUcore : U ⊆ core := by
    intro q hq
    refine ⟨e q, ⟨ball_subset_closedBall hq.2, ?_⟩, e.left_inv hq.1⟩
    exact extChartAt_target_subset_range _ (e.map_source hq.1)
  let P : Patch I C := {
    chartIndex := n
    anchor := ⟨p, hp⟩
    buffer := K
    compact_buffer := hK
    buffer_subset_target := hKT
    cutoff := χ
    smooth_cutoff := hχ
    compact_cutoff := hχc
    support_range := hsupp
    support_interior := hcut
    region := U
    core := core
    open_region := hU
    compact_core := hcore
    anchor_mem_region := hpU
    region_subset_core := hUcore
    core_subset_source := hcoreS
    cutoff_one_on_core := hcoreOne }
  exact ⟨P, rfl, rfl, hKW, hχrange⟩

/-- Compactness of the actual manifold boundary constructs a finite full
chart cover with genuine smooth cutoffs and compact cores. Empty boundary is allowed. -/
theorem exists_finite_cover (hboundary : IsCompact (I.boundary M)) :
    ∃ N : ℕ, ∃ P : Fin N → Patch I C,
      ∀ p ∈ I.boundary M, ∃ i : Fin N, p ∈ (P i).region := by
  classical
  choose P hP using fun p : I.boundary M ↦ exists_patch_at I C p.property
  have hcover : I.boundary M ⊆ ⋃ p : I.boundary M, (P p).region := by
    intro p hp
    apply mem_iUnion.mpr
    refine ⟨⟨p, hp⟩, ?_⟩
    simpa only [hP ⟨p, hp⟩] using (P ⟨p, hp⟩).anchor_mem_region
  obtain ⟨s, hs⟩ := hboundary.elim_finite_subcover (fun p : I.boundary M ↦ (P p).region)
    (fun p ↦ (P p).open_region) hcover
  refine ⟨Fintype.card s, fun i ↦ P ((Fintype.equivFin s).symm i).val, ?_⟩
  intro p hp
  obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp (hs hp)
  refine ⟨Fintype.equivFin s ⟨q, hqs⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using hpq

end SteklovLean.FullChartFiniteBoundaryCover

section AxiomCheck

/-- info: 'SteklovLean.FullChartFiniteBoundaryCover.Patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryCover.Patch

/-- info: 'SteklovLean.FullChartFiniteBoundaryCover.Patch.modelPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryCover.Patch.modelPoint

/-- info: 'SteklovLean.FullChartFiniteBoundaryCover.Patch.modelPoint_mem_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryCover.Patch.modelPoint_mem_target

/-- info: 'SteklovLean.FullChartFiniteBoundaryCover.Patch.modelPoint_mem_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryCover.Patch.modelPoint_mem_frontier

/-- info: 'SteklovLean.FullChartFiniteBoundaryCover.Patch.model_image_core_subset_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryCover.Patch.model_image_core_subset_buffer

/-- info: 'SteklovLean.FullChartFiniteBoundaryCover.Patch.closure_region_subset_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryCover.Patch.closure_region_subset_core

/-- info: 'SteklovLean.FullChartFiniteBoundaryCover.Patch.cutoff_one_near_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryCover.Patch.cutoff_one_near_closure

/-- info: 'SteklovLean.FullChartFiniteBoundaryCover.exists_patch_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryCover.exists_patch_at

/-- info: 'SteklovLean.FullChartFiniteBoundaryCover.exists_patch_at_buffer_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryCover.exists_patch_at_buffer_subset

/-- info: 'SteklovLean.FullChartFiniteBoundaryCover.exists_patch_at_buffer_subset_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryCover.exists_patch_at_buffer_subset_bounded

/-- info: 'SteklovLean.FullChartFiniteBoundaryCover.exists_finite_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryCover.exists_finite_cover

end AxiomCheck
