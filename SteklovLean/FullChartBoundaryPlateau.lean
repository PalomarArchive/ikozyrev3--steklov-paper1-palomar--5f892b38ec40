module

public import SteklovLean.FullChartBoundaryPartition

@[expose] public section

/-!
# Smooth compact plateaus around the supports of a physical partition

Each existing weight has a smooth plateau equal to one near its support,
with compact support inside the same prescribed open patch region. These
plateaus localize chart changes without replacing the original partition.
-/

noncomputable section

open Manifold Set Function Filter
open scoped Manifold Topology ContDiff

namespace SteklovLean.FullChartBoundaryPartition

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M]
  {C : CountableChartCover (M := M) I} {r : ℕ} {P : Fin r → Patch I C}
  (Q : Partition I C P)

/-- Smooth plateaus retain the open-region support margin of the original weights. -/
structure Plateau where
  cutoff : Fin r → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯
  support_region : ∀ i, tsupport (cutoff i) ⊆ (P i).region
  one_near : ∀ i, ∀ᶠ p in 𝓝ˢ (tsupport (Q.weights i)), cutoff i p = 1
  bounds : ∀ i p, cutoff i p ∈ Icc (0 : ℝ) 1

/-- Original compact supports and open regions construct all plateaus;
no overlap coefficient or analytic bound is supplied as an input. -/
theorem exists_plateau [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] :
    Nonempty (Plateau Q) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hex (i : Fin r) : ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯,
      tsupport f ⊆ (P i).region ∧ (∀ᶠ p in 𝓝ˢ (tsupport (Q.weights i)), f p = 1) ∧
        ∀ p, f p ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨K, hK, hSK, hKU⟩ := exists_compact_between (Q.compact_support i)
      (P i).open_region (Q.subordinate i)
    obtain ⟨f, h1, h0, hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
      I (n := (⊤ : ℕ∞)) (isClosed_tsupport (Q.weights i)) hSK
    have hfK : tsupport f ⊆ K := closure_minimal (fun p hp ↦ by
      by_contra hn
      exact hp (h0 p hn)) hK.isClosed
    exact ⟨f, hfK.trans hKU, h1, hb⟩
  choose f hs h1 hb using hex
  exact ⟨⟨f, hs, h1, hb⟩⟩

namespace Plateau

omit [IsManifold I ∞ M]
variable {Q} (R : Plateau Q)

/-- Compactness of every plateau follows from the original compact patch core. -/
theorem compact_support (i : Fin r) : HasCompactSupport (R.cutoff i) :=
  (P i).compact_core.of_isClosed_subset (isClosed_tsupport _) ((R.support_region i).trans (P i).region_subset_core)

/-- Plateau multiplication leaves the original physical partition weight unchanged. -/
theorem mul_weight (i : Fin r) (p : M) : R.cutoff i p * Q.weights i p = Q.weights i p := by
  by_cases hp : Q.weights i p = 0
  · simp only [hp, mul_zero]
  · rw [(R.one_near i).self_of_nhdsSet p (subset_tsupport _ hp), one_mul]

/-- The inserted plateaus preserve exact reconstruction on the actual boundary. -/
theorem sum_mul_weight {p : M} (hp : p ∈ I.boundary M) :
    (∑ i, R.cutoff i p * Q.weights i p) = 1 := by
  simp only [R.mul_weight]
  exact Q.sum_eq_one hp

end Plateau
end SteklovLean.FullChartBoundaryPartition

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryPartition.Plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Plateau

/-- info: 'SteklovLean.FullChartBoundaryPartition.exists_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.exists_plateau

/-- info: 'SteklovLean.FullChartBoundaryPartition.Plateau.compact_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Plateau.compact_support

/-- info: 'SteklovLean.FullChartBoundaryPartition.Plateau.mul_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Plateau.mul_weight

/-- info: 'SteklovLean.FullChartBoundaryPartition.Plateau.sum_mul_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPartition.Plateau.sum_mul_weight

end AxiomCheck
