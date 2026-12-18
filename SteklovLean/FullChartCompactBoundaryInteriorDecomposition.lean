module

public import SteklovLean.FullChartCompactBoundaryInteriorPartition

@[expose] public section

/-!
# A finite boundary--interior decomposition of a compactly supported scalar

This is the geometric assembly interface needed by smooth-core density.  A
single finite boundary cover and a single compact partition split an actual
compactly supported scalar into its boundary-localized pieces and one piece
whose support lies in the manifold interior.  The boundary weights are
returned in the existing `FullChartBoundaryPartition.Partition` format.
-/

noncomputable section

open Manifold Set Function
open scoped Manifold Topology ContDiff BigOperators

namespace SteklovLean.FullChartCompactBoundaryInteriorDecomposition

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartCompactBoundaryInteriorPartition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SecondCountableTopology M]
  (C : CountableChartCover (M := M) I)

/-- For a boundary cover already selected by another construction (in
particular by the common-scale finite jet theorem), construct the compact
partition and exact boundary--interior split without changing that cover. -/
theorem exists_boundaryInteriorDecomposition_for_cover {r : ℕ}
    (P : Fin r → Patch I C)
    (hcover : ∀ p ∈ I.boundary M, ∃ i : Fin r, p ∈ (P i).region)
    (hboundary : IsCompact (I.boundary M)) (f : M → ℝ)
    (hf : HasCompactSupport f) :
    ∃ (K : Set M) (W : CompactPartition I C P K)
      (Q : Partition I C P) (g : M → ℝ),
      IsCompact K ∧ tsupport f ⊆ K ∧ I.boundary M ⊆ K ∧
      (∀ i p, Q.weights i p = W.boundaryWeight i p) ∧
      g = (fun p ↦ W.interiorWeight p * f p) ∧
      f = (∑ i : Fin r, fun p ↦ Q.weights i p * f p) + g ∧
      tsupport g ⊆ I.interior M ∧
      ∀ p ∈ I.boundary M, g p = 0 := by
  classical
  let K : Set M := tsupport f ∪ I.boundary M
  have hK : IsCompact K := hf.isCompact.union hboundary
  have hfK : tsupport f ⊆ K := subset_union_left
  have hbK : I.boundary M ⊆ K := subset_union_right
  obtain ⟨W⟩ := exists_compactPartition I C P hK.isClosed hcover
  let Q : Partition I C P := W.toBoundaryPartition hbK
  let g : M → ℝ := fun p ↦ W.interiorWeight p * f p
  refine ⟨K, W, Q, g, hK, hfK, hbK, (fun _ _ ↦ rfl), rfl, ?_, ?_, ?_⟩
  · exact W.scalar_decomposition_toBoundaryPartition hbK f hfK
  · exact tsupport_mul_subset_left.trans W.interiorWeight_support_subset
  · intro p hp
    simp only [g, W.interiorWeight_eq_zero_on_boundary hp, zero_mul]

/-- Every compactly supported scalar admits one exact finite decomposition
subordinate to genuine boundary patches and the manifold interior. -/
theorem exists_boundaryInteriorDecomposition
    (hboundary : IsCompact (I.boundary M)) (f : M → ℝ)
    (hf : HasCompactSupport f) :
    ∃ (r : ℕ) (P : Fin r → Patch I C)
      (hcover : ∀ p ∈ I.boundary M, ∃ i : Fin r, p ∈ (P i).region)
      (K : Set M) (W : CompactPartition I C P K)
      (Q : Partition I C P) (g : M → ℝ),
      IsCompact K ∧ tsupport f ⊆ K ∧ I.boundary M ⊆ K ∧
      (∀ i p, Q.weights i p = W.boundaryWeight i p) ∧
      g = (fun p ↦ W.interiorWeight p * f p) ∧
      f = (∑ i : Fin r, fun p ↦ Q.weights i p * f p) + g ∧
      tsupport g ⊆ I.interior M ∧
      ∀ p ∈ I.boundary M, g p = 0 := by
  classical
  obtain ⟨r, P, hcover⟩ := exists_finite_cover I C hboundary
  obtain ⟨K, W, Q, g, hK, hfK, hbK, hQ, hg, hdecomp, hgsupp, hgzero⟩ :=
    exists_boundaryInteriorDecomposition_for_cover I C P hcover hboundary f hf
  exact ⟨r, P, hcover, K, W, Q, g, hK, hfK, hbK, hQ, hg,
    hdecomp, hgsupp, hgzero⟩

end SteklovLean.FullChartCompactBoundaryInteriorDecomposition

section AxiomCheck

/-- info: 'SteklovLean.FullChartCompactBoundaryInteriorDecomposition.exists_boundaryInteriorDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryInteriorDecomposition.exists_boundaryInteriorDecomposition

/-- info: 'SteklovLean.FullChartCompactBoundaryInteriorDecomposition.exists_boundaryInteriorDecomposition_for_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryInteriorDecomposition.exists_boundaryInteriorDecomposition_for_cover

end AxiomCheck
