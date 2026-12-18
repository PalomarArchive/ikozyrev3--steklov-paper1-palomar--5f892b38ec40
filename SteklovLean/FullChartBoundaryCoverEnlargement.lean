module

public import SteklovLean.FullChartBoundaryPartition
public import Mathlib.Logic.Equiv.Nat

@[expose] public section

/-!
# A common countable atlas retaining both original finite descriptions

The disjoint union of the original countable chart lists is still a full
countable cover. Reindexing a patch retains its actual chart, compact core,
cutoff, anchor and partition weight; no geometric field is replaced.
-/

noncomputable section

open Manifold Set Function
open scoped Manifold Topology ContDiff

namespace SteklovLean.FullChartBoundaryCoverEnlargement

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] (C D : CountableChartCover (M := M) I)

/-- A full countable cover containing both original chart lists without changing any chart. -/
def join : CountableChartCover (M := M) I where
  centres n := Sum.elim C.centres D.centres (Equiv.natSumNatEquivNat.symm n)
  cover p := by
    obtain ⟨n, hn⟩ := C.cover p
    refine ⟨Equiv.natSumNatEquivNat (Sum.inl n), ?_⟩
    simpa only [Equiv.symm_apply_apply, Sum.elim_inl] using hn

/-- The first original chart occurs literally at its left union index. -/
theorem join_left (n : ℕ) :
    (join C D).centres (Equiv.natSumNatEquivNat (Sum.inl n)) = C.centres n := by
  simp only [join, Equiv.symm_apply_apply, Sum.elim_inl]

/-- The second original chart occurs literally at its right union index. -/
theorem join_right (n : ℕ) :
    (join C D).centres (Equiv.natSumNatEquivNat (Sum.inr n)) = D.centres n := by
  simp only [join, Equiv.symm_apply_apply, Sum.elim_inr]

variable (f : ℕ → ℕ) (hf : ∀ n, D.centres (f n) = C.centres n)

/-- Reindex a patch along a literal inclusion of its original chart list. -/
def reindexPatch (P : Patch I C) : Patch I D where
  chartIndex := f P.chartIndex
  anchor := P.anchor
  buffer := P.buffer
  compact_buffer := P.compact_buffer
  buffer_subset_target := by simpa only [hf] using P.buffer_subset_target
  cutoff := P.cutoff
  smooth_cutoff := P.smooth_cutoff
  compact_cutoff := P.compact_cutoff
  support_range := P.support_range
  support_interior := P.support_interior
  region := P.region
  core := P.core
  open_region := P.open_region
  compact_core := P.compact_core
  anchor_mem_region := P.anchor_mem_region
  region_subset_core := P.region_subset_core
  core_subset_source := by simpa only [hf] using P.core_subset_source
  cutoff_one_on_core := by simpa only [hf] using P.cutoff_one_on_core

/-- Reindexing keeps the actual model centre, not merely its abstract type. -/
theorem modelPoint_reindex (P : Patch I C) :
    (reindexPatch C D f hf P).modelPoint = P.modelPoint := by
  simp only [Patch.modelPoint, reindexPatch, hf]

/-- The same physical smooth weights remain subordinate to the same open regions. -/
def reindexPartition {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P) :
    Partition I D (fun i ↦ reindexPatch C D f hf (P i)) :=
  ⟨Q.weights, Q.subordinate⟩

end SteklovLean.FullChartBoundaryCoverEnlargement

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryCoverEnlargement.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoverEnlargement.join

/-- info: 'SteklovLean.FullChartBoundaryCoverEnlargement.join_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoverEnlargement.join_left

/-- info: 'SteklovLean.FullChartBoundaryCoverEnlargement.join_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoverEnlargement.join_right

/-- info: 'SteklovLean.FullChartBoundaryCoverEnlargement.reindexPatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoverEnlargement.reindexPatch

/-- info: 'SteklovLean.FullChartBoundaryCoverEnlargement.modelPoint_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoverEnlargement.modelPoint_reindex

/-- info: 'SteklovLean.FullChartBoundaryCoverEnlargement.reindexPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoverEnlargement.reindexPartition

end AxiomCheck
