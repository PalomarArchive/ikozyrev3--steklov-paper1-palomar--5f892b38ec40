module

public import SteklovLean.FullChartBoundaryPartition

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set
open scoped ContDiff Manifold Topology
namespace SteklovLean.CompactBoundaryPartitionCutoff
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- A finite genuine boundary partition gives one smooth compact scalar
which is one on the entire physical boundary, including the empty boundary. -/
theorem exists_cutoff (C : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M)) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      ∀ p ∈ (I).boundary M, χ p = 1 := by
  obtain ⟨r,P,hcover⟩ := exists_finite_cover I C hb
  obtain ⟨Q⟩ := exists_partition I C P hcover
  refine ⟨fun p ↦ ∑ i, Q.weights i p, ?_, ?_, fun p hp ↦ Q.sum_eq_one hp⟩
  · exact ContMDiff.sum (fun i _ ↦ (Q.weights i).contMDiff)
  · convert HasCompactSupport.finset_sum (s := Finset.univ)
      (fun i _ ↦ Q.compact_support i) using 1 <;>
      first | rfl | (funext p; simp only [Finset.sum_apply])

end SteklovLean.CompactBoundaryPartitionCutoff

/-- info: 'SteklovLean.CompactBoundaryPartitionCutoff.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactBoundaryPartitionCutoff.exists_cutoff
