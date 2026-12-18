module

public import SteklovLean.NormalFlowOldSide
public import SteklovLean.SmoothFieldOneSidedUniqueness

@[expose] public section

/-! Compare normal variations without assuming that they remain in a common
old-side state set: transversality and the genuine ODE supply that fact. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.NormalVariationUniqueness
open ProductHalfPlaneC1Splice

theorem exists_old_side_eq
    {Γ Δ : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane}
    {α β : Plane → Plane × Plane} {ι : ℝ → Plane × Plane} {Wα Wβ : Set Plane}
    (hWα : IsOpen Wα) (hWβ : IsOpen Wβ) (h0α : (0,0) ∈ Wα) (h0β : (0,0) ∈ Wβ)
    (hα : ContinuousOn α Wα) (hβ : ContinuousOn β Wβ)
    (hiα : ∀ θ, (0,θ) ∈ Wα → α (0,θ) = ι θ)
    (hiβ : ∀ θ, (0,θ) ∈ Wβ → β (0,θ) = ι θ)
    (hseam : ∀ θ, (ι θ).1 = (0,θ)) (hv : 0 < (ι 0).2.1)
    (hdα : ∀ p ∈ Wα, HasDerivAt (fun t => α (t,p.2)) ((α p).2, -(Γ (α p).1 (α p).2 (α p).2)) p.1)
    (hdβ : ∀ p ∈ Wβ, HasDerivAt (fun t => β (t,p.2)) ((β p).2, -(Δ (β p).1 (β p).2 (β p).2)) p.1)
    (hf : ContDiffAt ℝ 1 (fun q : Plane × Plane => (q.2, -(Γ q.1 q.2 q.2))) (ι 0))
    {R : ℝ} (hR : 0 < R) (hconn : EqOn Γ Δ (Ioc (-R) 0 ×ˢ Ioo (-R) R)) :
    ∃ r : ℝ, 0 < r ∧ ∀ θ ∈ Ioo (-r) r, ∀ t ∈ Ioc (-r) 0, α (t,θ) = β (t,θ) := by
  have hvβ : 0 < (β (0,0)).2.1 := by rwa [hiβ 0 h0β]
  obtain ⟨δ, hδ, hδW, hold⟩ := NormalFlowOldSide.exists_old_side_rectangle hWβ h0β hβ
    (fun θ hθ => by rw [hiβ θ hθ, hseam]) hvβ
    (fun p hp => (hdβ p hp).fst.fst) (by linarith : 0 < R/2)
  have hswap : Continuous (Prod.swap : Plane → Plane) := continuous_swap
  have heα : ∀ᶠ p : Plane in 𝓝 (0,0), p.swap ∈ Wα :=
    hswap.continuousAt.preimage_mem_nhds (hWα.mem_nhds h0α)
  have heβ : ∀ᶠ p : Plane in 𝓝 (0,0), p.swap ∈ Wβ :=
    hswap.continuousAt.preimage_mem_nhds (hWβ.mem_nhds h0β)
  have heδ : ∀ᶠ p : Plane in 𝓝 (0,0), p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, hδ⟩, ⟨by linarith, hδ⟩⟩
  have heinit : ∀ᶠ θ : ℝ in 𝓝 0, α (0,θ) = β (0,θ) := by
    have hc : Continuous (fun θ : ℝ => ((0,θ) : Plane)) := continuous_const.prodMk continuous_id
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hWα.mem_nhds h0α),
      hc.continuousAt.preimage_mem_nhds (hWβ.mem_nhds h0β)] with θ hθα hθβ
    rw [hiα θ hθα, hiβ θ hθβ]
  have heq := SmoothFieldOneSidedUniqueness.exists_old_side_eq_of_eqOn
    (x₀ := (0 : ℝ)) (α := fun p : Plane => α p.swap) (β := fun p : Plane => β p.swap)
    (f := fun q : Plane × Plane => (q.2, -(Γ q.1 q.2 q.2)))
    (g := fun q : Plane × Plane => (q.2, -(Δ q.1 q.2 q.2)))
    (K := Prod.fst ⁻¹' (Ioc (-R) 0 ×ˢ Ioo (-R) R))
    hf (fun q hq => by dsimp only; rw [hconn hq])
    ((hα.continuousAt (hWα.mem_nhds h0α)).comp (f := Prod.swap) hswap.continuousAt)
    ((hβ.continuousAt (hWβ.mem_nhds h0β)).comp (f := Prod.swap) hswap.continuousAt)
    (hiα 0 h0α) (hiβ 0 h0β) heinit
    (by filter_upwards [heα] with p hp; intro _; exact hdα p.swap hp)
    (by filter_upwards [heβ] with p hp; intro _; exact hdβ p.swap hp)
    (by
      filter_upwards [heδ] with p hp
      intro ht
      have hh := hold p.2 hp.2 p.1 hp.1 ht
      change (β (p.2,p.1)).1 ∈ Ioc (-R) 0 ×ˢ Ioo (-R) R
      exact ⟨⟨by linarith [hh.1.1], hh.1.2⟩,
        ⟨by linarith [hh.2.1], by linarith [hh.2.2]⟩⟩)
  obtain ⟨r, hr, he⟩ := heq
  refine ⟨r, hr, ?_⟩
  intro θ hθ t ht
  apply he θ _ t ht
  simpa only [mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hθ

end SteklovLean.NormalVariationUniqueness

/-- info: 'SteklovLean.NormalVariationUniqueness.exists_old_side_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalVariationUniqueness.exists_old_side_eq
