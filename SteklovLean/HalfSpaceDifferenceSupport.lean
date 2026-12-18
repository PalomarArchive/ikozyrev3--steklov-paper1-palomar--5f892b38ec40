module

public import SteklovLean.EnergyBoundaryC2Tests
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

noncomputable section
open Set Function
open scoped ContDiff Topology
namespace SteklovLean.HalfSpaceDifferenceSupport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
open HalfSpaceDirichletDifference

/-- Only the original and backward-translated supports can contribute. -/
theorem support (f : CoordinatePlane → ℝ) (a : ℝ) :
    tsupport (difference f a) ⊆ (tangentShift a) ⁻¹' tsupport f ∪ tsupport f := by
  have hs : tsupport (difference f a) ⊆ tsupport (fun x ↦ f (tangentShift a x) - f x) := by
    change tsupport (fun x ↦ (f (tangentShift a x) - f x) / a) ⊆ _
    simpa only [div_eq_mul_inv] using
      (tsupport_mul_subset_left (f := fun x ↦ f (tangentShift a x) - f x)
        (g := fun _ ↦ a⁻¹))
  exact hs.trans ((tsupport_sub _ _).trans (union_subset_union
    (tsupport_comp_subset_preimage f (continuous_id.add continuous_const)) Subset.rfl))

/-- The cutoff alone controls the support of the double difference test.
No support information about the approximated scalar is needed. -/
theorem cutoff_support (η f : CoordinatePlane → ℝ) (a : ℝ) :
    tsupport (difference (fun x ↦ (η x)^2 * difference f a x) (-a)) ⊆
      (tangentShift (-a)) ⁻¹' tsupport η ∪ tsupport η := by
  have hs : tsupport (fun x ↦ (η x)^2 * difference f a x) ⊆ tsupport η := by
    apply tsupport_mul_subset_left.trans
    apply closure_minimal _ (isClosed_tsupport η)
    intro x hx
    apply subset_tsupport
    intro he
    exact hx (by simp [he])
  exact (support _ (-a)).trans (union_subset_union (preimage_mono hs) hs)

/-- A single positive allowance, depending only on the cutoff and chart region,
works for every scalar and every approximant. Only half-plane support matters. -/
theorem small_cutoff {η : CoordinatePlane → ℝ} (hc : HasCompactSupport η)
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (hs : tsupport η ∩ upperHalfPlane ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : CoordinatePlane → ℝ) (a : ℝ), ‖boundaryPoint (-a)‖ < δ →
      tsupport (difference (fun x ↦ (η x)^2 * difference f a x) (-a)) ∩ upperHalfPlane ⊆ U := by
  have hK := hc.inter_right HalfSpaceWithinGreen.isClosed_upper
  obtain ⟨δ, hδ, hb⟩ := hK.exists_thickening_subset_open hU hs
  refine ⟨δ, hδ, ?_⟩
  intro f a ha x hx
  rcases cutoff_support η f a hx.1 with ht | ht
  · apply hb
    apply Metric.mem_thickening_iff.mpr
    refine ⟨tangentShift (-a) x, ⟨ht, ?_⟩, ?_⟩
    · simpa [tangentShift, upperHalfPlane, boundaryPoint] using hx.2
    · simpa only [tangentShift, dist_eq_norm, sub_add_cancel_left, norm_neg] using ha
  · exact hs ⟨ht, hx.2⟩

end SteklovLean.HalfSpaceDifferenceSupport

/-- info: 'SteklovLean.HalfSpaceDifferenceSupport.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceSupport.support

/-- info: 'SteklovLean.HalfSpaceDifferenceSupport.cutoff_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceSupport.cutoff_support

/-- info: 'SteklovLean.HalfSpaceDifferenceSupport.small_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceSupport.small_cutoff
