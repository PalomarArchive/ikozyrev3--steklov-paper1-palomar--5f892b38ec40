module

public import SteklovLean.FullChartCompactPush
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-! # Geometric full chart partitions on arbitrary physical compact sets
The compact set may contain interior and boundary points. Each partition
weight is supported where a genuine local chart cutoff is identically one.
No weak approximation or analytic operator is part of the geometric data.
-/
noncomputable section
open Manifold Set Filter Function
open scoped Manifold Topology ContDiff
namespace SteklovLean.FullChartCompactPartition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- The original full chart, ambient cutoff and both relative support conditions. -/
structure Patch where
  centre : M
  buffer : Set E
  compact_buffer : IsCompact buffer
  buffer_subset : buffer ⊆ (extChartAt I centre).target
  cutoff : E → ℝ
  smooth_cutoff : ContDiff ℝ ∞ cutoff
  support_range : tsupport cutoff ∩ range I ⊆ buffer
  support_interior : tsupport cutoff ∩ interior (range I) ⊆ interior buffer

namespace Patch
variable {I} (P : Patch (M := M) I)

/-- The actual chart-source zero extension of the ambient cutoff. -/
def physical : M → ℝ := ChartPush.chartPush I P.centre P.cutoff

/-- The open physical plateau on which the localizer equals one. -/
def region : Set M := interior {p | P.physical p = 1}

theorem open_region : IsOpen P.region := isOpen_interior

theorem one_on_region {p : M} (hp : p ∈ P.region) : P.physical p = 1 :=
  (interior_subset (s := {q : M | P.physical q = 1})) hp

theorem region_subset_support : P.region ⊆ tsupport P.physical := by
  intro p hp
  exact subset_tsupport _ (by
    change P.physical p ≠ 0
    rw [P.one_on_region hp]
    exact one_ne_zero)

theorem region_subset_source [T2Space M] {p : M} (hp : p ∈ P.region) :
    p ∈ (extChartAt I P.centre).source := by
  simpa only [extChartAt_source] using
    FullChartCompactPush.tsupport_push_subset_source I P.centre P.compact_buffer
      P.buffer_subset P.support_range (P.region_subset_support hp)

/-- At the coordinate of every interior plateau point, the ambient cutoff itself has germ one. -/
theorem cutoff_eventuallyEq_one_at_coord [T2Space M] {p : M} (hp : p ∈ P.region)
    (hnhds : (extChartAt I P.centre).target ∈ 𝓝 (extChartAt I P.centre p)) :
    P.cutoff =ᶠ[𝓝 (extChartAt I P.centre p)] 1 := by
  have hps := P.region_subset_source hp
  have hpt := (extChartAt I P.centre).map_source hps
  have hphysical : P.physical =ᶠ[𝓝 p] 1 := by
    filter_upwards [P.open_region.mem_nhds hp] with q hq
    exact P.one_on_region hq
  have hsymm : Tendsto (extChartAt I P.centre).symm
      (𝓝 (extChartAt I P.centre p)) (𝓝 p) := by
    have hc := continuousAt_extChartAt_symm'' hpt
    change Tendsto (extChartAt I P.centre).symm
      (𝓝 (extChartAt I P.centre p))
      (𝓝 ((extChartAt I P.centre).symm (extChartAt I P.centre p))) at hc
    rw [(extChartAt I P.centre).left_inv hps] at hc
    exact hc
  have hcomp : P.physical ∘ (extChartAt I P.centre).symm =ᶠ[𝓝
      (extChartAt I P.centre p)] 1 :=
    hphysical.comp_tendsto hsymm
  have hinverse : P.physical ∘ (extChartAt I P.centre).symm =ᶠ[𝓝
      (extChartAt I P.centre p)] P.cutoff := by
    filter_upwards [hnhds] with y hy
    exact FullChartCompactPush.push_inverse I P.centre (w := P.cutoff) hy
  exact hinverse.symm.trans hcomp

theorem compact [T2Space M] : HasCompactSupport P.physical :=
  FullChartCompactPush.compact_push I P.centre P.compact_buffer P.buffer_subset P.support_range

theorem smooth [T2Space M] [IsManifold I ∞ M] :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ P.physical :=
  FullChartCompactPush.smooth_push I P.centre P.compact_buffer P.buffer_subset
    P.support_range P.smooth_cutoff
end Patch

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
/-- A genuine localizer exists around every physical point, including interior points. -/
theorem exists_patch_at (p : M) : ∃ P : Patch (M := M) I, p ∈ P.region := by
  have hp : p ∈ (chartAt H p).source := mem_chart_source H p
  have hp' : p ∈ (extChartAt I p).source := by simpa only [extChartAt_source] using hp
  obtain ⟨K, ψ, hK, hKT, hψ, _, hone, hs, hi⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff I p ((extChartAt I p).map_source hp')
  let P : Patch (M := M) I := ⟨p, K, hK, hKT, ψ, hψ, hs, hi⟩
  refine ⟨P, mem_interior_iff_mem_nhds.mpr ?_⟩
  have he : ψ ∘ extChartAt I p =ᶠ[𝓝 p] 1 :=
    hone.comp_tendsto ((contMDiffAt_extChartAt' (n := ∞) hp).continuousAt)
  exact (FullChartCompactPush.push_eventually_eq I p hp).trans he

omit [T2Space M] in
/-- Compactness gives a finite family of the same geometric plateau neighborhoods. -/
theorem exists_finite_cover {S : Set M} (hS : IsCompact S) :
    ∃ N : ℕ, ∃ P : Fin N → Patch (M := M) I, ∀ p ∈ S, ∃ i, p ∈ (P i).region := by
  classical
  choose P hP using fun p : S ↦ exists_patch_at I p.val
  have hc : S ⊆ ⋃ p : S, (P p).region := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hP ⟨p, hp⟩⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover (fun p : S ↦ (P p).region)
    (fun p ↦ (P p).open_region) hc
  refine ⟨Fintype.card s, fun i ↦ P ((Fintype.equivFin s).symm i).val, ?_⟩
  intro p hp
  obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp (hs hp)
  refine ⟨Fintype.equivFin s ⟨q, hqs⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using hpq

/-- Geometry constructs a finite smooth partition on the entire physical compact.
All weights have compact support inside their actual localizer plateaus. -/
theorem exists_partition [SecondCountableTopology M] {S : Set M} (hS : IsCompact S) :
    ∃ N : ℕ, ∃ P : Fin N → Patch (M := M) I, ∃ Q : SmoothPartitionOfUnity (Fin N) I M S,
      Q.IsSubordinate (fun i ↦ (P i).region) ∧ (∀ i, HasCompactSupport (Q i)) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨N, P, hcover⟩ := exists_finite_cover I hS
  obtain ⟨Q, hQ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hS.isClosed
    (fun i ↦ (P i).region) (fun i ↦ (P i).open_region)
    (fun p hp ↦ mem_iUnion.mpr (hcover p hp))
  refine ⟨N, P, Q, hQ, fun i ↦ ?_⟩
  exact (P i).compact.of_isClosed_subset (isClosed_tsupport _)
    ((hQ i).trans (P i).region_subset_support)

end SteklovLean.FullChartCompactPartition

/-- info: 'SteklovLean.FullChartCompactPartition.Patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPartition.Patch

/-- info: 'SteklovLean.FullChartCompactPartition.Patch.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPartition.Patch.physical

/-- info: 'SteklovLean.FullChartCompactPartition.Patch.region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPartition.Patch.region

/-- info: 'SteklovLean.FullChartCompactPartition.Patch.open_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPartition.Patch.open_region

/-- info: 'SteklovLean.FullChartCompactPartition.Patch.one_on_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPartition.Patch.one_on_region

/-- info: 'SteklovLean.FullChartCompactPartition.Patch.cutoff_eventuallyEq_one_at_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPartition.Patch.cutoff_eventuallyEq_one_at_coord

/-- info: 'SteklovLean.FullChartCompactPartition.Patch.region_subset_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPartition.Patch.region_subset_support

/-- info: 'SteklovLean.FullChartCompactPartition.Patch.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPartition.Patch.compact

/-- info: 'SteklovLean.FullChartCompactPartition.Patch.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPartition.Patch.smooth

/-- info: 'SteklovLean.FullChartCompactPartition.exists_patch_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPartition.exists_patch_at

/-- info: 'SteklovLean.FullChartCompactPartition.exists_finite_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPartition.exists_finite_cover

/-- info: 'SteklovLean.FullChartCompactPartition.exists_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactPartition.exists_partition
