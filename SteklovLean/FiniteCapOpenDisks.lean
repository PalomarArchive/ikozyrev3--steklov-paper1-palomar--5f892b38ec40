module

public import SteklovLean.PhysicalCapInteriorEmbedding

@[expose] public section

/-! Actual open Cartesian disks embed openly in the finite cap attachment. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace SteklovLean.FiniteCapOpenDisks
open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps PhysicalCapInteriorEmbedding
variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
  (R : Fin L → ℝ) (rim : B ≃ₜ RimFamily R)

theorem mem_boundary_range_iff (p : CapFamily R) :
    p ∈ range (boundaryToCaps R rim) ↔ ‖p.2.val‖ = R p.1 := by
  constructor
  · rintro ⟨b, rfl⟩
    change ‖(rim b).2.val‖ = R (rim b).1
    have h := (rim b).2.property
    simpa only [Metric.mem_sphere, dist_zero_right] using h
  · intro hp
    let z : RimFamily R := ⟨p.1, ⟨p.2.val, by
      simpa only [Metric.mem_sphere, dist_zero_right] using hp⟩⟩
    refine ⟨rim.symm z, ?_⟩
    change rimFamilyToCaps R (rim (rim.symm z)) = p
    rw [Homeomorph.apply_symm_apply]
    rcases p with ⟨l, p⟩
    rfl

theorem not_mem_boundary_range_iff (p : CapFamily R) :
    p ∉ range (boundaryToCaps R rim) ↔ ‖p.2.val‖ < R p.1 := by
  rw [mem_boundary_range_iff]
  have hp : ‖p.2.val‖ ≤ R p.1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property
  exact ⟨fun h => lt_of_le_of_ne hp h, fun h => h.ne⟩

/-- The literal Cartesian open-ball inclusion into the actual pushout is open.
No abstract replacement disk or target chart is assumed. -/
theorem open_disk_isOpenEmbedding (i : C(B,M)) (hi : IsClosedEmbedding i) (l : Fin L) :
    IsOpenEmbedding (fun p : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R l) =>
      capInclusion i (boundaryToCaps R rim)
        ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩) := by
  let j := boundaryToCaps R rim
  let f : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R l) → CapFamily R :=
    fun p => ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩
  have hf : IsOpenEmbedding f := by
    have hinc := IsOpenEmbedding.inclusion
      (Metric.ball_subset_closedBall : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R l) ⊆
        Metric.closedBall 0 (R l)) (Metric.isOpen_ball.preimage continuous_subtype_val)
    exact (IsOpenEmbedding.sigmaMk (σ := fun k : Fin L => ClosedCap (R k)) (i := l)).comp hinc
  have hm (p : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R l)) : f p ∉ range j := by
    apply (not_mem_boundary_range_iff R rim (f p)).mpr
    simpa only [Metric.mem_ball, dist_zero_right] using p.property
  let f' : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R l) → {p : CapFamily R // p ∉ range j} :=
    fun p => ⟨f p, hm p⟩
  have hsub : IsOpenEmbedding (Subtype.val : {p : CapFamily R // p ∉ range j} → CapFamily R) :=
    (boundaryToCaps_closedEmbedding R rim).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  have hf' : IsOpenEmbedding f' := hsub.of_comp f' hf
  exact (cap_interior_isOpenEmbedding i j hi (boundaryToCaps_closedEmbedding R rim)).comp hf'

/-- A literal Cartesian chart on each attached open disk, including its center. -/
theorem exists_cartesian_chart (i : C(B,M)) (hi : IsClosedEmbedding i)
    (l : Fin L) (hR : 0 < R l) :
    ∃ e : OpenPartialHomeomorph (attached i (boundaryToCaps R rim)) (WithLp 2 (ℝ × ℝ)),
      e.source = range (fun p : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R l) =>
        capInclusion i (boundaryToCaps R rim)
          ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩) ∧
      e.target = Metric.ball 0 (R l) ∧
      ∀ p : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R l),
        e (capInclusion i (boundaryToCaps R rim)
          ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩) = p.val := by
  let U : TopologicalSpace.Opens (WithLp 2 (ℝ × ℝ)) := ⟨Metric.ball 0 (R l), Metric.isOpen_ball⟩
  have hU : Nonempty U := ⟨⟨0, by change (0 : WithLp 2 (ℝ × ℝ)) ∈ Metric.ball 0 (R l); simpa only [Metric.mem_ball, dist_self] using hR⟩⟩
  let a := U.openPartialHomeomorphSubtypeCoe hU
  let h := open_disk_isOpenEmbedding R rim i hi l
  refine ⟨a.lift_openEmbedding h, ?_, ?_, ?_⟩
  · change _ '' a.source = _
    rw [show a.source = univ from rfl, image_univ]
  · simp [a, U]
  · intro p
    exact a.lift_openEmbedding_apply h

end SteklovLean.FiniteCapOpenDisks

/-- info: 'SteklovLean.FiniteCapOpenDisks.open_disk_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCapOpenDisks.open_disk_isOpenEmbedding

/-- info: 'SteklovLean.FiniteCapOpenDisks.exists_cartesian_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCapOpenDisks.exists_cartesian_chart
