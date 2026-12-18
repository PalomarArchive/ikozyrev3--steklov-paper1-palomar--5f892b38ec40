module

public import SteklovLean.NormalFlowOldSide

@[expose] public section

/-! Sign equivalence and relative image neighborhoods of the normal chart. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace SteklovLean.NormalFlowSideEquivalence
open ProductHalfPlaneC1Splice

theorem exists_side_equivalence_rectangle {W : Set Plane} {β : Plane → Plane × Plane}
    (hW : IsOpen W) (h0 : ((0, 0) : Plane) ∈ W) (hβ : ContinuousOn β W)
    (hseam : ∀ θ : ℝ, (0, θ) ∈ W → (β (0, θ)).1 = (0, θ))
    (hvelocity : 0 < (β (0, 0)).2.1)
    (hder : ∀ p ∈ W, HasDerivAt (fun s => (β (s, p.2)).1.1) (β p).2.1 p.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (Ioo (-r) r ×ˢ Ioo (-r) r ⊆ W) ∧
      ∀ s ∈ Ioo (-r) r, ∀ θ ∈ Ioo (-r) r,
        (β (s, θ)).1 ∈ ball ((0, 0) : Plane) ε ∧
          (s ≤ 0 ↔ (β (s, θ)).1.1 ≤ 0) := by
  let Q : Set (Plane × Plane) := {q | 0 < q.2.1} ∩ Prod.fst ⁻¹' ball ((0, 0) : Plane) ε
  have hQ : IsOpen Q :=
    (isOpen_lt continuous_const continuous_snd.fst).inter (isOpen_ball.preimage continuous_fst)
  let V := W ∩ β ⁻¹' Q
  have hV : IsOpen V := hβ.isOpen_inter_preimage hW hQ
  have h0V : ((0, 0) : Plane) ∈ V := by
    refine ⟨h0, hvelocity, ?_⟩
    change (β (0, 0)).1 ∈ ball ((0, 0) : Plane) ε
    rw [hseam 0 h0]
    exact mem_ball_self hε
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0V)
  have hrect : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ V := by
    intro p hp
    apply hb
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, max_lt_iff]
    exact ⟨abs_lt.mpr hp.1, abs_lt.mpr hp.2⟩
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  refine ⟨r, hr, fun p hp => (hrect hp).1, ?_⟩
  intro s hs θ hθ
  have hm : StrictMonoOn (fun u : ℝ => (β (u, θ)).1.1) (Ioo (-r) r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-r) r)
    · intro u hu
      exact (hder (u, θ) (hrect ⟨hu, hθ⟩).1).continuousAt.continuousWithinAt
    · intro u hu
      have hu' : u ∈ Ioo (-r) r := interior_subset hu
      rw [(hder (u, θ) (hrect ⟨hu', hθ⟩).1).deriv]
      exact (hrect ⟨hu', hθ⟩).2.1
  have hseam0 := congrArg Prod.fst (hseam θ (hrect ⟨hzero, hθ⟩).1)
  have hsmall := (@hrect (s, θ) ⟨hs, hθ⟩).2.2
  refine ⟨hsmall, ?_⟩
  dsimp only at hseam0
  constructor
  · intro hnonpos
    have hle := hm.monotoneOn hs hzero hnonpos
    linarith
  · intro hnonpos
    by_contra hnot
    have hpos := hm hzero hs (lt_of_not_ge hnot)
    linarith

/-- A chart preserving the half-plane in both directions maps its old-side
source exactly onto the old-side target. -/
theorem image_old_side (φ : OpenPartialHomeomorph Plane Plane)
    (hside : ∀ p ∈ φ.source, p.1 ≤ 0 ↔ (φ p).1 ≤ 0) :
    φ '' (φ.source ∩ left) = φ.target ∩ left := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxl⟩, rfl⟩
    exact ⟨φ.map_source hx, (hside x hx).mp hxl.1, mem_univ _⟩
  · intro hy
    have hx := φ.map_target hy.1
    refine ⟨φ.symm y, ⟨hx, ?_⟩, φ.right_inv hy.1⟩
    refine ⟨(hside _ hx).mpr ?_, mem_univ _⟩
    rw [φ.right_inv hy.1]
    exact hy.2.1

/-- The old-side image contains a relative neighborhood of the seam origin. -/
theorem image_old_side_mem_nhdsWithin (φ : OpenPartialHomeomorph Plane Plane)
    (hside : ∀ p ∈ φ.source, p.1 ≤ 0 ↔ (φ p).1 ≤ 0)
    (h0 : ((0, 0) : Plane) ∈ φ.source) (hz : φ (0, 0) = (0, 0)) :
    φ '' (φ.source ∩ left) ∈ 𝓝[left] ((0, 0) : Plane) := by
  rw [image_old_side φ hside]
  have ht : ((0, 0) : Plane) ∈ φ.target := hz ▸ φ.map_source h0
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds ht)) self_mem_nhdsWithin

/-- Restrict an actual normal-flow chart so that its old-side image is a
relative neighborhood. Side equivalence is derived from the phase flow. -/
theorem exists_side_chart (φ : OpenPartialHomeomorph Plane Plane)
    {β : Plane → Plane × Plane} (hφ : (φ : Plane → Plane) = fun p => (β p).1)
    (h0 : ((0, 0) : Plane) ∈ φ.source) (hβ : ContinuousOn β φ.source)
    (hseam : ∀ θ : ℝ, (0, θ) ∈ φ.source → (β (0, θ)).1 = (0, θ))
    (hvelocity : 0 < (β (0, 0)).2.1)
    (hder : ∀ p ∈ φ.source, HasDerivAt (fun s => (β (s, p.2)).1.1) (β p).2.1 p.1) :
    ∃ ψ : OpenPartialHomeomorph Plane Plane,
      (ψ : Plane → Plane) = φ ∧ ψ.source ⊆ φ.source ∧ (0, 0) ∈ ψ.source ∧
      (∀ p ∈ ψ.source, p.1 ≤ 0 ↔ (ψ p).1 ≤ 0) ∧
      ψ '' (ψ.source ∩ left) ∈ 𝓝[left] ((0, 0) : Plane) := by
  obtain ⟨r, hr, hrect, hsign⟩ := exists_side_equivalence_rectangle
    φ.open_source h0 hβ hseam hvelocity hder (by norm_num : (0 : ℝ) < 1)
  let ψ := φ.restrOpen (Ioo (-r) r ×ˢ Ioo (-r) r) (isOpen_Ioo.prod isOpen_Ioo)
  have hz : ((0, 0) : Plane) ∈ ψ.source :=
    ⟨h0, ⟨by linarith, hr⟩, ⟨by linarith, hr⟩⟩
  have hs : ∀ p ∈ ψ.source, p.1 ≤ 0 ↔ (ψ p).1 ≤ 0 := by
    intro p hp
    have hh := (hsign p.1 hp.2.1 p.2 hp.2.2).2
    simpa only [ψ, OpenPartialHomeomorph.coe_restrOpen, hφ, Prod.eta] using hh
  have hψ0 : ψ (0, 0) = (0, 0) := by
    change φ (0, 0) = (0, 0)
    rw [hφ]
    exact hseam 0 h0
  exact ⟨ψ, rfl, fun p hp => hp.1, hz, hs, image_old_side_mem_nhdsWithin ψ hs hz hψ0⟩

end SteklovLean.NormalFlowSideEquivalence

/-- info: 'SteklovLean.NormalFlowSideEquivalence.exists_side_equivalence_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalFlowSideEquivalence.exists_side_equivalence_rectangle

/-- info: 'SteklovLean.NormalFlowSideEquivalence.image_old_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalFlowSideEquivalence.image_old_side

/-- info: 'SteklovLean.NormalFlowSideEquivalence.image_old_side_mem_nhdsWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalFlowSideEquivalence.image_old_side_mem_nhdsWithin

/-- info: 'SteklovLean.NormalFlowSideEquivalence.exists_side_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalFlowSideEquivalence.exists_side_chart
