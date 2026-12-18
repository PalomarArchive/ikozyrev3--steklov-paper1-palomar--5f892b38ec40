module

public import SteklovLean.NormalFlowOldSide

@[expose] public section

/-! Old-side retention around an arbitrary angular parameter. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace SteklovLean.NormalFlowOldSide
open ProductHalfPlaneC1Splice

theorem exists_old_side_rectangle_at {θ₀ : ℝ} {W : Set Plane} {β : Plane → Plane × Plane}
    (hW : IsOpen W) (h0 : ((0, θ₀) : Plane) ∈ W) (hβ : ContinuousOn β W)
    (hseam : ∀ θ : ℝ, (0, θ) ∈ W → (β (0, θ)).1 = (0, θ))
    (hvelocity : 0 < (β (0, θ₀)).2.1)
    (hder : ∀ p ∈ W, HasDerivAt (fun s => (β (s, p.2)).1.1) (β p).2.1 p.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (Ioo (-r) r ×ˢ Ioo (θ₀-r) (θ₀+r) ⊆ W) ∧
      ∀ s ∈ Ioo (-r) r, ∀ θ ∈ Ioo (θ₀-r) (θ₀+r), s ≤ 0 →
        (β (s, θ)).1 ∈ Icc (-ε) 0 ×ˢ Icc (θ₀-ε) (θ₀+ε) := by
  let Q : Set (Plane × Plane) := {q | 0 < q.2.1} ∩ Prod.fst ⁻¹' ball ((0, θ₀) : Plane) ε
  have hQ : IsOpen Q :=
    (isOpen_lt continuous_const continuous_snd.fst).inter (isOpen_ball.preimage continuous_fst)
  let V := W ∩ β ⁻¹' Q
  have hV : IsOpen V := hβ.isOpen_inter_preimage hW hQ
  have h0V : ((0, θ₀) : Plane) ∈ V := by
    refine ⟨h0, hvelocity, ?_⟩
    change (β (0, θ₀)).1 ∈ ball ((0, θ₀) : Plane) ε
    rw [hseam θ₀ h0]
    exact mem_ball_self hε
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0V)
  have hrect : Ioo (-r) r ×ˢ Ioo (θ₀-r) (θ₀+r) ⊆ V := by
    intro p hp
    apply hb
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, max_lt_iff]
    exact ⟨abs_lt.mpr hp.1, abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  refine ⟨r, hr, fun p hp => (hrect hp).1, ?_⟩
  intro s hs θ hθ hnonpos
  have hm : StrictMonoOn (fun u : ℝ => (β (u, θ)).1.1) (Ioo (-r) r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-r) r)
    · intro u hu
      exact (hder (u, θ) (hrect ⟨hu, hθ⟩).1).continuousAt.continuousWithinAt
    · intro u hu
      have hu' : u ∈ Ioo (-r) r := interior_subset hu
      rw [(hder (u, θ) (hrect ⟨hu', hθ⟩).1).deriv]
      exact (hrect ⟨hu', hθ⟩).2.1
  have hle := hm.monotoneOn hs hzero hnonpos
  have hseam0 := congrArg Prod.fst (hseam θ (hrect ⟨hzero, hθ⟩).1)
  have hsmall := (@hrect (s, θ) ⟨hs, hθ⟩).2.2
  change (β (s, θ)).1 ∈ ball ((0, θ₀) : Plane) ε at hsmall
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hsmall
  simp only [sub_zero, max_lt_iff, abs_lt] at hsmall
  dsimp only at hle hseam0
  exact ⟨⟨hsmall.1.1.le, by linarith⟩, ⟨by linarith [hsmall.2.1], by linarith [hsmall.2.2]⟩⟩

end SteklovLean.NormalFlowOldSide

/-- info: 'SteklovLean.NormalFlowOldSide.exists_old_side_rectangle_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalFlowOldSide.exists_old_side_rectangle_at
