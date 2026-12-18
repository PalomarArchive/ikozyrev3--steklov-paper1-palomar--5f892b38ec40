module

public import SteklovLean.FullChartCompactPartition
public import SteklovLean.FullChartFiniteBoundaryCover

@[expose] public section

/-!
# Using a finite boundary patch as a compact-estimate patch

The finite physical boundary cover and the compact Rellich construction store the same ambient
chart cutoff in two records.  This file gives the literal adapter and proves that the original
finite covering region lies in the plateau region required by the compact physical estimates.
-/

noncomputable section

open Manifold Set Filter
open scoped Manifold Topology ContDiff

namespace SteklovLean.FullChartFinitePatchAdapter

open BoundaryInteriorAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [T2Space M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  (C : CountableChartCover (M := M) I)

/-- Forget the extra finite-cover data while retaining the exact chart, buffer, and cutoff. -/
def asCompactPatch (P : FullChartFiniteBoundaryCover.Patch I C) :
    FullChartCompactPartition.Patch (M := M) I where
  centre := C.centres P.chartIndex
  buffer := P.buffer
  compact_buffer := P.compact_buffer
  buffer_subset := P.buffer_subset_target
  cutoff := P.cutoff
  smooth_cutoff := P.smooth_cutoff
  support_range := P.support_range
  support_interior := P.support_interior

/-- Every point of the original finite covering region is in the open plateau of the adapted
compact patch.  The result uses the finite patch's germ-one property on its compact core. -/
theorem region_subset_compactRegion [IsManifold I ∞ M]
    (P : FullChartFiniteBoundaryCover.Patch I C) :
    P.region ⊆ (asCompactPatch I C P).region := by
  intro p hp
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (P.open_region.mem_nhds hp)
  intro q hq
  have hqc := P.region_subset_core hq
  have hqs : q ∈ (chartAt H (C.centres P.chartIndex)).source := by
    simpa only [extChartAt_source] using P.core_subset_source hqc
  change FullChartCompactPartition.Patch.physical (asCompactPatch I C P) q = 1
  rw [FullChartCompactPartition.Patch.physical, asCompactPatch,
    ChartPush.chartPush_eq_of_mem I (C.centres P.chartIndex) P.cutoff hqs]
  exact (P.cutoff_one_on_core q hqc).self_of_nhds

end SteklovLean.FullChartFinitePatchAdapter

section AxiomCheck

/-- info: 'SteklovLean.FullChartFinitePatchAdapter.asCompactPatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFinitePatchAdapter.asCompactPatch

/-- info: 'SteklovLean.FullChartFinitePatchAdapter.region_subset_compactRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFinitePatchAdapter.region_subset_compactRegion

end AxiomCheck
