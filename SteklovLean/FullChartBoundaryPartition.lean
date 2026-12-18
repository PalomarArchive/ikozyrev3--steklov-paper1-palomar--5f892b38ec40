module

public import SteklovLean.FullChartFiniteBoundaryCover
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# A finite smooth partition on the physical boundary

The existing physical patch regions admit a smooth partition of unity on
the actual boundary, with each support inside its own open patch region.
The compact cores give compact support. No analytical trace data or choice
of a new finite cover is required for the prescribed-cover constructor.
-/

noncomputable section

open Manifold Set Function Filter
open scoped Manifold Topology ContDiff

namespace SteklovLean.FullChartBoundaryPartition

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [IsManifold I ∞ M]
  (C : CountableChartCover (M := M) I) {r : ℕ} (P : Fin r → Patch I C)

/-- A smooth physical partition subordinate to the already selected patch regions. -/
structure Partition where
  weights : SmoothPartitionOfUnity (Fin r) I M (I.boundary M)
  subordinate : weights.IsSubordinate (fun i ↦ (P i).region)

/-- The geometric and topological hypotheses construct a partition on the
prescribed finite cover, without changing its charts, cores or cutoffs. -/
theorem exists_partition [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
    (hcover : ∀ p ∈ I.boundary M, ∃ i : Fin r, p ∈ (P i).region) :
    Nonempty (Partition I C P) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨weights, hweights⟩ := SmoothPartitionOfUnity.exists_isSubordinate I
    (I.isClosed_boundary (n := ∞) (by simp)) (fun i ↦ (P i).region) (fun i ↦ (P i).open_region)
      (fun p hp ↦ mem_iUnion.mpr (hcover p hp))
  exact ⟨⟨weights, hweights⟩⟩

namespace Partition

omit [IsManifold I ∞ M]
variable {I C P} (Q : Partition I C P)

/-- Every physical weight is supported in its assigned open patch region. -/
theorem support_subset_region (i : Fin r) : tsupport (Q.weights i) ⊆ (P i).region :=
  Q.subordinate i

/-- Every physical weight is supported in its compact patch core. -/
theorem support_subset_core (i : Fin r) : tsupport (Q.weights i) ⊆ (P i).core :=
  (Q.support_subset_region i).trans (P i).region_subset_core

/-- Compact support follows from the actual patch core, even for a noncompact surface. -/
theorem compact_support (i : Fin r) : HasCompactSupport (Q.weights i) :=
  (P i).compact_core.of_isClosed_subset (isClosed_tsupport _) (Q.support_subset_core i)

/-- The finite sum reconstructs one at every actual physical boundary point. -/
theorem sum_eq_one {p : M} (hp : p ∈ I.boundary M) : ∑ i, Q.weights i p = 1 := by
  simpa only [finsum_eq_sum_of_fintype] using Q.weights.sum_eq_one hp

/-- Each physical localization is nonnegative and bounded by one. -/
theorem bounds (i : Fin r) (p : M) : Q.weights i p ∈ Icc (0 : ℝ) 1 :=
  ⟨Q.weights.nonneg i p, Q.weights.le_one i p⟩

/-- At every boundary point, at least one of the finitely many partition
weights is at least the reciprocal of the number of patches.  In
particular, a nonempty boundary forces the indexing type to be nonempty. -/
theorem exists_weight_ge_inv_card {p : M} (hp : p ∈ I.boundary M) :
    ∃ i : Fin r, (r : ℝ)⁻¹ ≤ Q.weights i p := by
  have hr : r ≠ 0 := by
    intro hr
    subst r
    simpa using Q.sum_eq_one hp
  letI : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
  by_contra h
  push Not at h
  have huniv : (Finset.univ : Finset (Fin r)).Nonempty := Finset.univ_nonempty
  have hsum : (∑ i : Fin r, Q.weights i p) < ∑ _i : Fin r, (r : ℝ)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty huniv fun i _ ↦ h i
  rw [Q.sum_eq_one hp, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr)] at hsum
  exact (lt_self_iff_false 1).mp hsum

/-- The closed boundary piece on which the `i`-th weight is quantitatively
dominant. -/
def dominantSet (i : Fin r) : Set M :=
  I.boundary M ∩ {p | (r : ℝ)⁻¹ ≤ Q.weights i p}

/-- The dominant pieces cover the whole physical boundary. -/
theorem boundary_subset_iUnion_dominantSet :
    I.boundary M ⊆ ⋃ i, Q.dominantSet i := by
  intro p hp
  obtain ⟨i, hi⟩ := Q.exists_weight_ge_inv_card hp
  exact mem_iUnion.mpr ⟨i, hp, hi⟩

/-- Each dominant piece is closed whenever the physical boundary is closed. -/
theorem isClosed_dominantSet (hboundary : IsClosed (I.boundary M)) (i : Fin r) :
    IsClosed (Q.dominantSet i) :=
  hboundary.inter
    (isClosed_le continuous_const (Q.weights i).contMDiff.continuous)

/-- For a compact physical boundary, every dominant piece is compact. -/
theorem compact_dominantSet (hboundary : IsCompact (I.boundary M)) (i : Fin r) :
    IsCompact (Q.dominantSet i) :=
  hboundary.inter_right (isClosed_le continuous_const (Q.weights i).contMDiff.continuous)

/-- A dominant piece lies in the open region of its own patch. -/
theorem dominantSet_subset_region (i : Fin r) : Q.dominantSet i ⊆ (P i).region := by
  intro p hp
  have hr : r ≠ 0 := by
    intro hr
    subst r
    exact Fin.elim0 i
  have hinv : 0 < (r : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))
  have hw : Q.weights i p ≠ 0 := ne_of_gt (hinv.trans_le hp.2)
  exact Q.support_subset_region i (subset_tsupport _ hw)

/-- Consequently every dominant piece also lies in its compact patch core. -/
theorem dominantSet_subset_core (i : Fin r) : Q.dominantSet i ⊆ (P i).core :=
  (Q.dominantSet_subset_region i).trans (P i).region_subset_core

end Partition

/-- Compact physical boundary geometry constructs a finite cover together
with a subordinate smooth partition on that very same cover. -/
theorem exists_finite_partition [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
    (hboundary : IsCompact (I.boundary M)) :
    ∃ r : ℕ, ∃ P : Fin r → Patch I C,
      (∀ p ∈ I.boundary M, ∃ i : Fin r, p ∈ (P i).region) ∧ Nonempty (Partition I C P) := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover I C hboundary
  exact ⟨r, P, hcover, exists_partition I C P hcover⟩

end SteklovLean.FullChartBoundaryPartition

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition.support_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition.support_subset_region

/-- info: 'SteklovLean.FullChartBoundaryPartition.exists_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.exists_partition

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition.support_subset_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition.support_subset_core

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition.compact_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition.compact_support

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition.sum_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition.sum_eq_one

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition.bounds

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition.exists_weight_ge_inv_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition.exists_weight_ge_inv_card

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition.dominantSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition.dominantSet

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition.boundary_subset_iUnion_dominantSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition.boundary_subset_iUnion_dominantSet

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition.isClosed_dominantSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition.isClosed_dominantSet

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition.compact_dominantSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition.compact_dominantSet

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition.dominantSet_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition.dominantSet_subset_region

/-- info: 'SteklovLean.FullChartBoundaryPartition.Partition.dominantSet_subset_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Partition.dominantSet_subset_core

/-- info: 'SteklovLean.FullChartBoundaryPartition.exists_finite_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.exists_finite_partition

end AxiomCheck
