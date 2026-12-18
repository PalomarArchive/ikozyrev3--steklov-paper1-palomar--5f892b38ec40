module

public import SteklovLean.FinitePunctureBoundaryPatchLift
public import SteklovLean.FinitePunctureBoundary
public import SteklovLean.FullChartBoundaryPartition
public import SteklovLean.FinitePunctureSmoothZeroExtension

@[expose] public section

/-! # Lift an original smooth boundary partition with exactly the same weights -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Manifold Set Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.FinitePunctureBoundaryPartitionLift
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureStandingGeometry
open FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions FinitePunctureBoundary
open FinitePunctureOldChartGeometry FinitePunctureAtlasLift
variable {M J : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]
  (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) (geom : StandingEndGeometry p R)
  (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
  (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
  (C : CountableChartCover (M := M) (𝓡∂ 2))

open FullChartBoundaryPartition FinitePunctureSmoothZeroExtension

include hp hpInv in
/-- Compact original partition weights extend smoothly by zero; their supports
remain in the corresponding lifted regions and their sum is one on the whole
filled boundary. No new partition or weights are chosen. -/
theorem exists_partition {r : ℕ} (P : Fin r → Patch (𝓡∂ 2) C)
    (W : Partition (𝓡∂ 2) C P) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
    ∀ (D : CountableChartCover (M := Filling (M := M) (J := J)) (𝓡∂ 2))
      (Q : Fin r → Patch (𝓡∂ 2) D),
      (∀ i, (Q i).region = ofOriginal '' (P i).region) →
      ∃ V : Partition (𝓡∂ 2) D Q,
        ∀ i, (V.weights i : Filling (M := M) (J := J) → ℝ) = zeroExtension (W.weights i) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
  intro D Q hregion
  have hprop (i : Fin r) := properties p R geom hp hpInv (W.weights i)
    (W.weights i).contMDiff (W.compact_support i)
  let w : SmoothPartitionOfUnity (Fin r) (𝓡∂ 2)
      (Filling (M := M) (J := J)) ((𝓡∂ 2).boundary (Filling (M := M) (J := J))) :=
    { toFun := fun i ↦ ⟨zeroExtension (W.weights i), (hprop i).1⟩
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := by
        intro i q
        cases q with
        | inl x => exact W.weights.nonneg i x
        | inr l => exact le_rfl
      sum_eq_one' := by
        intro q hq
        rw [boundary_filling_eq_image p R geom.radius_pos geom.target_eq
          geom.source_disjoint hp hpInv] at hq
        obtain ⟨x, hx, rfl⟩ := hq
        exact W.weights.sum_eq_one hx
      sum_le_one' := by
        intro q
        cases q with
        | inl x => exact W.weights.sum_le_one x
        | inr l => simp [zeroExtension] }
  refine ⟨⟨w, ?_⟩, fun _ ↦ rfl⟩
  intro i
  change tsupport (zeroExtension (J := J) (W.weights i)) ⊆ (Q i).region
  rw [(hprop i).2.2.1, hregion i]
  exact image_mono (W.support_subset_region i)

include hp hpInv in
/-- Lift an entire prescribed finite boundary cover and partition, retaining
all model data and literal weights. The lifted regions cover the full filled
boundary, including the case of an empty boundary. -/
theorem exists_finite_system {r : ℕ} (P : Fin r → Patch (𝓡∂ 2) C)
    (W : Partition (𝓡∂ 2) C P)
    (hcover : ∀ x ∈ (𝓡∂ 2).boundary M, ∃ i, x ∈ (P i).region) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
    ∃ (D : CountableChartCover (M := Filling (M := M) (J := J)) (𝓡∂ 2))
      (index : ℕ → ℕ) (Q : Fin r → Patch (𝓡∂ 2) D) (V : Partition (𝓡∂ 2) D Q),
      (∀ n, D.centres (index n) = ofOriginal (C.centres n)) ∧
      (∀ x ∈ (𝓡∂ 2).boundary (Filling (M := M) (J := J)), ∃ i, x ∈ (Q i).region) ∧
      ∀ i, (Q i).chartIndex = index (P i).chartIndex ∧
        (Q i).modelPoint = (P i).modelPoint ∧
        (Q i).region = ofOriginal '' (P i).region ∧
        (Q i).core = ofOriginal '' (P i).core ∧
        (Q i).cutoff = (P i).cutoff ∧ (Q i).buffer = (P i).buffer ∧
        (V.weights i : Filling (M := M) (J := J) → ℝ) = zeroExtension (W.weights i) := by
  classical
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
  obtain ⟨D, index, hindex⟩ := exists_cover p R geom C
  have hpatch := fun i ↦ FinitePunctureBoundaryPatchLift.exists_patch p R geom hp hpInv C
    D index hindex (P i)
  choose Q hQ using hpatch
  obtain ⟨V, hV⟩ := exists_partition p R geom hp hpInv C P W D Q (fun i ↦ (hQ i).2.2.1)
  refine ⟨D, index, Q, V, hindex, ?_, ?_⟩
  · intro x hx
    rw [boundary_filling_eq_image p R geom.radius_pos geom.target_eq
      geom.source_disjoint hp hpInv] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨i, hi⟩ := hcover y hy
    refine ⟨i, ?_⟩
    rw [(hQ i).2.2.1]
    exact ⟨y, hi, rfl⟩
  · intro i
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hQ i
    exact ⟨h1, h2, h3, h4, h5, h6, hV i⟩

end SteklovLean.FinitePunctureBoundaryPartitionLift

/-- info: 'SteklovLean.FinitePunctureBoundaryPartitionLift.exists_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureBoundaryPartitionLift.exists_partition

/-- info: 'SteklovLean.FinitePunctureBoundaryPartitionLift.exists_finite_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureBoundaryPartitionLift.exists_finite_system
