module

public import SteklovLean.CartesianSeamInverse
public import SteklovLean.FiniteCapOpenDisks
public import SteklovLean.PhysicalCapSeamMap

@[expose] public section

/-! Smooth actual cap-interior/seam transitions in both directions. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Topology
namespace SteklovLean.PhysicalCapCartesianTransition
open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps PhysicalCapSeamMap
open FiniteCapOpenDisks CartesianSeamInverse RegularEndGraph
variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
  (R : Fin L → ℝ) (rim : B ≃ₜ RimFamily R) (i : C(B,M))
  (hi : Function.Injective i) (l : Fin L) {r ε : ℝ}
  (hR : 0 < R l) (hε : ε < R l)
  (e : OpenPartialHomeomorph Plane (attached i (boundaryToCaps R rim)))
  (heD : e.source ⊆ Domain r ε) (C : Plane → M)
  (ho : ∀ q : Domain r ε, q.val ∈ e.source → ∀ ht : q.val.1 ≤ 0,
    e q.val = oldInclusion i (boundaryToCaps R rim) (C q.val))
  (hc : ∀ q : Domain r ε, q.val ∈ e.source → 0 ≤ q.val.1 →
    e q.val = capInclusion i (boundaryToCaps R rim) ⟨l,capPoint (R l) r ε hR hε q⟩)
  (k : OpenPartialHomeomorph (attached i (boundaryToCaps R rim)) Cartesian)
  (hks : k.source = range (fun p : Metric.ball (0 : Cartesian) (R l) =>
    capInclusion i (boundaryToCaps R rim) ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩))
  (hkr : ∀ p : Metric.ball (0 : Cartesian) (R l),
    k (capInclusion i (boundaryToCaps R rim) ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩) = p.val)

include hi hR hε heD C ho hc hks hkr

/-- The actual overlap lies strictly on the cap side and has the literal
Cartesian polar reading. Neither fact is an overlap premise. -/
theorem overlap_reading {p : Plane} (hp : p ∈ (e.trans k).source) :
    0 < p.1 ∧ (e.trans k) p = toCartesian (R l) p := by
  have hpe : p ∈ e.source := hp.1
  have hpk : e p ∈ k.source := hp.2
  rw [hks] at hpk
  obtain ⟨x, hx⟩ := hpk
  let q : Domain r ε := ⟨p, heD hpe⟩
  have hpos : 0 < p.1 := by
    by_contra hn
    have ht : q.val.1 ≤ 0 := le_of_not_gt hn
    have hh : oldInclusion i (boundaryToCaps R rim) (C p) =
        capInclusion i (boundaryToCaps R rim)
          ⟨l, ⟨x.val, Metric.ball_subset_closedBall x.property⟩⟩ :=
      (ho q hpe ht).symm.trans hx.symm
    obtain ⟨b,_,hb⟩ := (old_eq_cap_iff i (boundaryToCaps R rim) hi _ _).mp hh
    have hnot : (⟨l, ⟨x.val, Metric.ball_subset_closedBall x.property⟩⟩ : CapFamily R) ∉
        range (boundaryToCaps R rim) := by
      apply (not_mem_boundary_range_iff R rim _).mpr
      simpa only [Metric.mem_ball, dist_zero_right] using x.property
    exact hnot ⟨b,hb⟩
  refine ⟨hpos, ?_⟩
  have hball : (capPoint (R l) r ε hR hε q).val ∈ Metric.ball (0 : Cartesian) (R l) := by
    rw [Metric.mem_ball,dist_zero_right,capPoint_value _ _ _ _ _ q hpos.le,
      norm_polarBase _ _ (sub_pos.mpr (q.property.1.2.trans hε))]
    change R l-p.1 < R l
    linarith
  have hk := hkr ⟨(capPoint (R l) r ε hR hε q).val,hball⟩
  change k (capInclusion i (boundaryToCaps R rim) ⟨l,capPoint (R l) r ε hR hε q⟩) =
    (capPoint (R l) r ε hR hε q).val at hk
  change k (e p) = toCartesian (R l) p
  rw [hc q hpe hpos.le, hk, capPoint_value _ _ _ _ _ q hpos.le]
  rfl

/-- Both actual coordinate transitions are C-infinity on their full domains. -/
theorem smooth_transitions :
    ContDiffOn ℝ ∞ (e.trans k) (e.trans k).source ∧
    ContDiffOn ℝ ∞ (e.trans k).symm (e.trans k).target := by
  have hr : ∀ p ∈ (e.trans k).source, (e.trans k) p = toCartesian (R l) p :=
    fun _ hp => (overlap_reading R rim i hi l hR hε e heD C ho hc k hks hkr hp).2
  refine ⟨(contDiff_toCartesian (R l)).contDiffOn.congr hr, ?_⟩
  apply contDiffOn_symm (R l) (e.trans k) ?_ hr
  intro p hp
  exact ((heD hp.1).1.2).trans hε

end SteklovLean.PhysicalCapCartesianTransition

/-- info: 'SteklovLean.PhysicalCapCartesianTransition.smooth_transitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapCartesianTransition.smooth_transitions
