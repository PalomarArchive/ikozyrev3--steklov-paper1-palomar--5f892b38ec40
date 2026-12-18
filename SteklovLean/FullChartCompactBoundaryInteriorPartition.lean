module

public import SteklovLean.FullChartBoundaryPartition

@[expose] public section

/-!
# A compact partition joining boundary charts to the manifold interior

The boundary partition used by the trace construction sums to one only on
the boundary.  For smooth-core density one instead needs an exact
decomposition on a whole compact set.  This file adds one interior member to
the prescribed finite boundary cover and constructs a smooth partition on
that compact set.  Its boundary members still form the original
`FullChartBoundaryPartition.Partition`, because the interior member vanishes
on the physical boundary.
-/

noncomputable section

open Manifold Set Function
open scoped Manifold Topology ContDiff BigOperators

namespace SteklovLean.FullChartCompactBoundaryInteriorPartition

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SecondCountableTopology M]
  (C : CountableChartCover (M := M) I) {r : ℕ}
  (P : Fin r → Patch I C)

/-- The finite open cover formed by the prescribed boundary patches and one
copy of the manifold interior. -/
def coverSet : Fin r ⊕ Unit → Set M
  | .inl i => (P i).region
  | .inr _ => I.interior M

theorem isOpen_coverSet (j : Fin r ⊕ Unit) : IsOpen (coverSet I C P j) := by
  cases j with
  | inl i => exact (P i).open_region
  | inr _ => exact I.isOpen_interior (n := ∞) (by simp)

theorem subset_iUnion_coverSet {K : Set M}
    (hcover : ∀ p ∈ I.boundary M, ∃ i : Fin r, p ∈ (P i).region) :
    K ⊆ ⋃ j, coverSet I C P j := by
  intro p hp
  rcases I.isInteriorPoint_or_isBoundaryPoint p with hpint | hpbdry
  · exact mem_iUnion.mpr ⟨Sum.inr (), hpint⟩
  · obtain ⟨i, hi⟩ := hcover p hpbdry
    exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩

/-- A smooth partition on a closed set using exactly the prescribed finite
boundary family plus one interior member. -/
structure CompactPartition (K : Set M) where
  weights : SmoothPartitionOfUnity (Fin r ⊕ Unit) I M K
  subordinate : weights.IsSubordinate (coverSet I C P)

theorem exists_compactPartition {K : Set M} (hK : IsClosed K)
    (hcover : ∀ p ∈ I.boundary M, ∃ i : Fin r, p ∈ (P i).region) :
    Nonempty (CompactPartition I C P K) := by
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨weights, hsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hK
    (coverSet I C P) (isOpen_coverSet I C P)
    (subset_iUnion_coverSet I C P hcover)
  exact ⟨⟨weights, hsub⟩⟩

namespace CompactPartition

variable {I C P} {K : Set M} (W : CompactPartition I C P K)

/-- The boundary-indexed weights extracted from the compact partition. -/
def boundaryWeight (i : Fin r) : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ :=
  W.weights (Sum.inl i)

/-- The additional weight supported in the manifold interior. -/
def interiorWeight : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ :=
  W.weights (Sum.inr ())

/-- The finite total weight, written in the same boundary-plus-interior form
used by the compact decomposition. -/
def totalWeight : M → ℝ :=
  fun p ↦ (∑ i : Fin r, W.boundaryWeight i p) + W.interiorWeight p

theorem boundaryWeight_support_subset_region (i : Fin r) :
    tsupport (W.boundaryWeight i) ⊆ (P i).region := by
  exact W.subordinate (Sum.inl i)

theorem interiorWeight_support_subset :
    tsupport W.interiorWeight ⊆ I.interior M := by
  exact W.subordinate (Sum.inr ())

/-- The interior member is literally zero at every physical boundary point. -/
theorem interiorWeight_eq_zero_on_boundary {p : M} (hp : p ∈ I.boundary M) :
    W.interiorWeight p = 0 := by
  apply notMem_support.mp
  intro hsupport
  have htsupport : p ∈ tsupport W.interiorWeight := subset_tsupport _ hsupport
  have hpint := W.interiorWeight_support_subset htsupport
  exact Set.disjoint_left.1 I.disjoint_interior_boundary hpint hp

/-- On the whole carrier compact, the boundary weights and the single
interior weight give an exact finite decomposition of one. -/
theorem boundary_add_interior_sum_eq_one {p : M} (hp : p ∈ K) :
    (∑ i : Fin r, W.boundaryWeight i p) + W.interiorWeight p = 1 := by
  have hsum := W.weights.sum_eq_one hp
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type] at hsum
  simpa only [boundaryWeight, interiorWeight, Fintype.sum_unique] using hsum

theorem totalWeight_eq_one_on : EqOn W.totalWeight 1 K := by
  intro p hp
  exact W.boundary_add_interior_sum_eq_one hp

/-- At an interior point of the carrier compact, the total partition weight
is identically one throughout a neighborhood. -/
theorem totalWeight_eventuallyEq_one {p : M} (hp : p ∈ interior K) :
    W.totalWeight =ᶠ[𝓝 p] 1 := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hp] with q hq
  exact W.totalWeight_eq_one_on hq

/-- Consequently the first manifold derivative of the total weight vanishes
at every interior carrier point. -/
theorem mfderiv_totalWeight_eq_zero {p : M} (hp : p ∈ interior K) :
    mfderiv I 𝓘(ℝ, ℝ) W.totalWeight p = 0 := by
  rw [(W.totalWeight_eventuallyEq_one hp).mfderiv_eq]
  rw [show mfderiv I 𝓘(ℝ, ℝ) (1 : M → ℝ) p = 0 from mfderiv_const,
    ContinuousLinearMap.comp_zero]

/-- The first Euclidean derivative of any chart reading of the total weight
vanishes at an interior carrier point. -/
theorem fderiv_totalWeight_chart_eq_zero (c : M) {y : E}
    (hy : y ∈ (extChartAt I c).target)
    (hp : (extChartAt I c).symm y ∈ interior K) :
    fderiv ℝ (W.totalWeight ∘ (extChartAt I c).symm) y = 0 := by
  have he : W.totalWeight ∘ (extChartAt I c).symm =ᶠ[𝓝 y] 1 :=
    (W.totalWeight_eventuallyEq_one hp).comp_tendsto
      (continuousAt_extChartAt_symm'' hy)
  rw [he.fderiv_eq]
  simp

/-- All ordered second derivatives of the same chart reading vanish as well. -/
theorem second_fderiv_totalWeight_chart_eq_zero (c : M) {y : E}
    (hy : y ∈ (extChartAt I c).target)
    (hp : (extChartAt I c).symm y ∈ interior K) (v w : E) :
    fderiv ℝ
      (fun z ↦ fderiv ℝ (W.totalWeight ∘ (extChartAt I c).symm) z v) y w = 0 := by
  have he : W.totalWeight ∘ (extChartAt I c).symm =ᶠ[𝓝 y] 1 :=
    (W.totalWeight_eventuallyEq_one hp).comp_tendsto
      (continuousAt_extChartAt_symm'' hy)
  have hfirst :
      (fun z ↦ fderiv ℝ (W.totalWeight ∘ (extChartAt I c).symm) z v) =ᶠ[𝓝 y] 0 := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with z hz
    rw [hz]
    simp
  rw [hfirst.fderiv_eq]
  simp

/-- Every scalar supported in the carrier set decomposes exactly into its
finitely many boundary pieces and its single interior piece. -/
theorem scalar_decomposition (f : M → ℝ) (hfK : tsupport f ⊆ K) :
    f = (∑ i : Fin r, fun p ↦ W.boundaryWeight i p * f p) +
      fun p ↦ W.interiorWeight p * f p := by
  funext p
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hp : p ∈ tsupport f
  · rw [← Finset.sum_mul, ← add_mul, W.boundary_add_interior_sum_eq_one (hfK hp), one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hp]
    simp only [mul_zero, Finset.sum_const_zero, add_zero]

/-- If the compact carrier contains the whole physical boundary, the
boundary-indexed part is itself a smooth physical boundary partition
subordinate to the prescribed patches. -/
def toBoundaryPartition (hboundaryK : I.boundary M ⊆ K) : Partition I C P where
  weights :=
    { toFun := fun i ↦ W.boundaryWeight i
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := fun i p ↦ W.weights.nonneg (Sum.inl i) p
      sum_eq_one' := fun p hp ↦ by
        rw [finsum_eq_sum_of_fintype]
        have hsum := W.boundary_add_interior_sum_eq_one (hboundaryK hp)
        rw [W.interiorWeight_eq_zero_on_boundary hp, add_zero] at hsum
        exact hsum
      sum_le_one' := fun p ↦ by
        rw [finsum_eq_sum_of_fintype]
        have hfull := W.weights.sum_le_one p
        rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type] at hfull
        have hfull' :
            (∑ i : Fin r, W.weights (Sum.inl i) p) +
              W.weights (Sum.inr ()) p ≤ 1 := by
          simpa only [Fintype.sum_unique] using hfull
        exact le_trans
          (le_add_of_nonneg_right (W.weights.nonneg (Sum.inr ()) p)) hfull' }
  subordinate := fun i ↦ W.boundaryWeight_support_subset_region i

@[simp] theorem toBoundaryPartition_weight (hboundaryK : I.boundary M ⊆ K)
    (i : Fin r) (p : M) :
    (W.toBoundaryPartition hboundaryK).weights i p = W.boundaryWeight i p := rfl

/-- The exact compact decomposition written with the boundary partition
consumed by the existing odd-extension machinery. -/
theorem scalar_decomposition_toBoundaryPartition
    (hboundaryK : I.boundary M ⊆ K) (f : M → ℝ)
    (hfK : tsupport f ⊆ K) :
    f = (∑ i : Fin r,
      fun p ↦ (W.toBoundaryPartition hboundaryK).weights i p * f p) +
        fun p ↦ W.interiorWeight p * f p := by
  simpa only [toBoundaryPartition_weight] using W.scalar_decomposition f hfK

end CompactPartition

end SteklovLean.FullChartCompactBoundaryInteriorPartition

section AxiomCheck

/-- info: 'SteklovLean.FullChartCompactBoundaryInteriorPartition.exists_compactPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryInteriorPartition.exists_compactPartition

/-- info: 'SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.boundary_add_interior_sum_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.boundary_add_interior_sum_eq_one

/-- info: 'SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.totalWeight_eventuallyEq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.totalWeight_eventuallyEq_one

/-- info: 'SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.mfderiv_totalWeight_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.mfderiv_totalWeight_eq_zero

/-- info: 'SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.fderiv_totalWeight_chart_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.fderiv_totalWeight_chart_eq_zero

/-- info: 'SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.second_fderiv_totalWeight_chart_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.second_fderiv_totalWeight_chart_eq_zero

/-- info: 'SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.scalar_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.scalar_decomposition

/-- info: 'SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.toBoundaryPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.toBoundaryPartition

/-- info: 'SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.scalar_decomposition_toBoundaryPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryInteriorPartition.CompactPartition.scalar_decomposition_toBoundaryPartition

end AxiomCheck
