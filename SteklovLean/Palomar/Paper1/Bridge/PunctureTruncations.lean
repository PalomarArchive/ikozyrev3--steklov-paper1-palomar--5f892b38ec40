module

public import SteklovLean.Palomar.Paper1.Bridge.ConstructGeometry

@[expose] public section

/-! All positive truncations follow from one compact truncation and the actual disk chart. -/
noncomputable section
set_option autoImplicit false
open Manifold Set Metric
open scoped Topology
namespace Palomar.Paper1.Bridge
open SteklovLean FinitePunctureCompactness
variable {M : Type*} [TopologicalSpace M] [T2Space M]

theorem single_truncation_compact (p : OpenPartialHomeomorph M ℂ) (R ρ : ℝ)
    (ht : p.target = ball 0 R \ {0}) (hρR : ρ < R)
    (hc : IsCompact (truncatedCore (fun _ : Unit ↦ p) (fun _ ↦ ρ)))
    (δ : ℝ) (hδ : 0 < δ) :
    IsCompact (truncatedCore (fun _ : Unit ↦ p) (fun _ ↦ δ)) := by
  let ann : Set ℂ := closedBall 0 ρ ∩ {z | δ ≤ ‖z‖}
  have ha : IsCompact ann := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hat : ann ⊆ p.target := by
    intro z hz
    rw [ht]
    have hzn : ‖z‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hz.1
    refine ⟨?_, ?_⟩
    · simpa only [mem_ball, dist_zero_right] using hzn.trans_lt hρR
    · simp only [mem_singleton_iff]
      intro he
      have hzd : δ ≤ ‖z‖ := hz.2
      rw [he, norm_zero] at hzd
      exact (not_le_of_gt hδ) hzd
  have hb : IsCompact (p.symm '' ann) :=
    ha.image_of_continuousOn (p.symm.continuousOn.mono hat)
  apply (hc.union hb).of_isClosed_subset (isClosed_truncatedCore _ _)
  intro q hq
  by_cases hqr : q ∈ truncatedCore (fun _ : Unit ↦ p) (fun _ ↦ ρ)
  · exact Or.inl hqr
  have hs : q ∈ p.source := by
    by_contra hn
    exact hqr (fun _ h ↦ False.elim (hn h))
  have hlt : ‖p q‖ < ρ := by
    by_contra hn
    exact hqr (fun _ _ ↦ le_of_not_gt hn)
  refine Or.inr ⟨p q, ⟨?_, hq () hs⟩, p.left_inv hs⟩
  simpa only [mem_closedBall, dist_zero_right] using hlt.le

end Palomar.Paper1.Bridge
