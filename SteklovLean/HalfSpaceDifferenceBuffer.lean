module

public import SteklovLean.HalfSpaceDifferenceSupport
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section
open Set Function Manifold Filter
open scoped ContDiff Topology Manifold
namespace SteklovLean.HalfSpaceDifferenceBuffer
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
open HalfSpaceDirichletDifference

/-- One compact buffer contains all half-plane double-difference test supports
for a single small displacement allowance, independent of the scalar. -/
theorem buffer {η : CoordinatePlane → ℝ} (hc : HasCompactSupport η)
    {U : Set CoordinatePlane} (hU : IsOpen U) (hs : tsupport η ∩ upperHalfPlane ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : Set CoordinatePlane, IsCompact B ∧ B ⊆ U ∧
      ∀ (f : CoordinatePlane → ℝ) (a : ℝ), ‖boundaryPoint (-a)‖ < δ →
        tsupport (difference (fun x ↦ (η x)^2 * difference f a x) (-a)) ∩ upperHalfPlane ⊆ B := by
  let K := tsupport η ∩ upperHalfPlane
  have hK : IsCompact K := hc.inter_right HalfSpaceWithinGreen.isClosed_upper
  obtain ⟨δ, hδ, hb⟩ := hK.exists_cthickening_subset_open hU hs
  refine ⟨δ, hδ, Metric.cthickening δ K, hK.cthickening, hb, ?_⟩
  intro f a ha x hx
  rcases HalfSpaceDifferenceSupport.cutoff_support η f a hx.1 with ht | ht
  · apply Metric.thickening_subset_cthickening δ K
    apply Metric.mem_thickening_iff.mpr
    refine ⟨tangentShift (-a) x, ⟨ht, ?_⟩, ?_⟩
    · simpa [tangentShift, upperHalfPlane, boundaryPoint] using hx.2
    · simpa only [tangentShift, dist_eq_norm, sub_add_cancel_left, norm_neg] using ha
  · exact Metric.self_subset_cthickening K ⟨ht, hx.2⟩

/-- Geometry selects one smooth compact cutoff equal to one on every small-step
test support. Neither this cutoff nor its buffer depends on an approximant. -/
theorem cutoff {η : CoordinatePlane → ℝ} (hc : HasCompactSupport η)
    {U : Set CoordinatePlane} (hU : IsOpen U) (hs : tsupport η ∩ upperHalfPlane ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (B C : Set CoordinatePlane) (χ : CoordinatePlane → ℝ),
      IsCompact B ∧ IsCompact C ∧ B ⊆ C ∧ C ⊆ U ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ C ∧
      (∀ x ∈ B, χ x = 1) ∧
      ∀ (f : CoordinatePlane → ℝ) (a : ℝ), ‖boundaryPoint (-a)‖ < δ →
        tsupport (difference (fun x ↦ (η x)^2 * difference f a x) (-a)) ∩ upperHalfPlane ⊆ B := by
  obtain ⟨δ, hδ, B, hB, hBU, hsupport⟩ := buffer hc hU hs
  obtain ⟨C, hC, hBC, hCU⟩ := exists_compact_between hB hU hBU
  obtain ⟨χ, hχone, hχzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, CoordinatePlane) (n := ⊤) hB.isClosed hBC
  have hχC : tsupport (χ : CoordinatePlane → ℝ) ⊆ C := by
    apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra hn
    exact hx (hχzero x hn)
  refine ⟨δ, hδ, B, C, χ, hB, hC, hBC.trans interior_subset, hCU,
    χ.contMDiff.contDiff, hC.of_isClosed_subset (isClosed_tsupport _) hχC, hχC, ?_, hsupport⟩
  intro x hx
  exact (eventually_nhdsSet_iff_forall.mp hχone x hx).self_of_nhds

end SteklovLean.HalfSpaceDifferenceBuffer

/-- info: 'SteklovLean.HalfSpaceDifferenceBuffer.buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceBuffer.buffer

/-- info: 'SteklovLean.HalfSpaceDifferenceBuffer.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceBuffer.cutoff
