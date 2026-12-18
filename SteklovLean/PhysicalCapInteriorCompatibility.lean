module

public import SteklovLean.PhysicalCapSeamSeparation
public import SteklovLean.FiniteCapOpenDisks
public import SteklovLean.TransferredChartTransition

@[expose] public section

/-! Remaining disjoint and Cartesian interior overlaps of the actual attachment. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace SteklovLean.PhysicalCapInteriorCompatibility
open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps PhysicalCapSeamMap
open FiniteCapOpenDisks PhysicalCapSeamSeparation
variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
  (R : Fin L → ℝ) (rim : B ≃ₜ RimFamily R) (i : C(B,M))

abbrev diskMap (l : Fin L) (p : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R l)) :=
  capInclusion i (boundaryToCaps R rim) ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩

theorem old_ne_disk (hi : Function.Injective i) (l : Fin L) (m : M)
    (p : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R l)) :
    oldInclusion i (boundaryToCaps R rim) m ≠ diskMap R rim i l p := by
  intro he
  obtain ⟨b,_,hb⟩ := (old_eq_cap_iff i (boundaryToCaps R rim) hi _ _).mp he
  have hn : (⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩ : CapFamily R) ∉
      range (boundaryToCaps R rim) := by
    apply (not_mem_boundary_range_iff R rim _).mpr
    simpa only [Metric.mem_ball,dist_zero_right] using p.property
  exact hn ⟨b,hb⟩

theorem disjoint_old_disk (hi : Function.Injective i) (l : Fin L) :
    Disjoint (range (oldInclusion i (boundaryToCaps R rim))) (range (diskMap R rim i l)) := by
  apply disjoint_left.mpr
  rintro z ⟨m,hm⟩ ⟨p,hp⟩
  exact old_ne_disk R rim i hi l m p (hm.trans hp.symm)

theorem disjoint_disks (hi : Function.Injective i) {l l' : Fin L} (hne : l ≠ l') :
    Disjoint (range (diskMap R rim i l)) (range (diskMap R rim i l')) := by
  apply disjoint_left.mpr
  rintro z ⟨p,hp⟩ ⟨q,hq⟩
  have hh := capInclusion_injective i _ hi (hp.trans hq.symm)
  exact hne (congrArg Sigma.fst hh)

/-- A seam map of one component cannot meet the open disk of another. -/
theorem disjoint_seam_other_disk (hi : Function.Injective i) {r ε : ℝ}
    (l l' : Fin L) (hne : l ≠ l') (hR : 0 < R l) (hε : ε < R l)
    (Φ : Domain r ε → attached i (boundaryToCaps R rim)) (C : Plane → M)
    (ho : ∀ q, q.val.1 ≤ 0 → Φ q = oldInclusion i (boundaryToCaps R rim) (C q.val))
    (hc : ∀ q, 0 ≤ q.val.1 → Φ q = capInclusion i (boundaryToCaps R rim)
      ⟨l,capPoint (R l) r ε hR hε q⟩) :
    Disjoint (range Φ) (range (diskMap R rim i l')) := by
  apply disjoint_left.mpr
  rintro z ⟨q,hq⟩ ⟨p,hp⟩
  have he := hq.trans hp.symm
  by_cases ht : q.val.1 ≤ 0
  · rw [ho q ht] at he
    exact old_ne_disk R rim i hi l' (C q.val) p he
  · rw [hc q (le_of_not_ge ht)] at he
    have hh := capInclusion_injective i _ hi he
    exact hne (congrArg Sigma.fst hh)

/-- Any two Cartesian charts with the actual same-disk reading have the
identity transition, independently of their arbitrary off-source values. -/
theorem cartesian_transition (l : Fin L)
    (a b : OpenPartialHomeomorph (attached i (boundaryToCaps R rim)) (WithLp 2 (ℝ × ℝ)))
    (ha : a.source = range (diskMap R rim i l))
    (har : ∀ p, a (diskMap R rim i l p) = p.val)
    (hbr : ∀ p, b (diskMap R rim i l p) = p.val) :
    ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
  apply contDiff_id.contDiffOn.congr
  intro y hy
  have hx := a.mapsTo_symm hy.1
  rw [ha] at hx
  obtain ⟨p,hp⟩ := hx
  have hv : p.val = y := (har p).symm.trans (by rw [hp]; exact a.right_inv hy.1)
  change b (a.symm y) = y
  rw [← hp,hbr p,hv]
end SteklovLean.PhysicalCapInteriorCompatibility

/-- info: 'SteklovLean.PhysicalCapInteriorCompatibility.disjoint_seam_other_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapInteriorCompatibility.disjoint_seam_other_disk
/-- info: 'SteklovLean.PhysicalCapInteriorCompatibility.cartesian_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapInteriorCompatibility.cartesian_transition
