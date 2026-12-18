module

public import SteklovLean.PhysicalCapSeamNeighborhood
public import SteklovLean.PhysicalCapPolarNeighborhood

@[expose] public section

/-! # Neighborhood coverage for the actual two-sided seam map -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Topology
open scoped Topology
namespace SteklovLean.PhysicalCapSeamImageNeighborhood
open PhysicalCapSeamMap PhysicalCapSeamNeighborhood PhysicalCapPolarNeighborhood
open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps

/-- The actual branch formulas carry both geometric half-neighborhoods into
the SAME seam-map image, yielding a neighborhood in the actual pushout. -/
theorem image_window_mem_nhds
    {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
    (R : Fin L → ℝ) (rim : B ≃ₜ RimFamily R) (i : C(B,M))
    (hi : IsClosedEmbedding i) (b : B) (l : Fin L)
    {r ε ρ η δ : ℝ} (hr : 0 < r) (hε : ε < R l) (hR : 0 < R l)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hη : 0 < η) (hηε : η ≤ ε) (hδ : 0 < δ) (s : ℝ)
    (hseam : boundaryToCaps R rim b = ⟨l,rimPoint (R l) s hR⟩)
    (C : ℝ × ℝ → M)
    (hOld : C '' (Ioc (-ρ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∈ 𝓝 (i b))
    (Φ : Domain r ε → attached i (boundaryToCaps R rim))
    (ho : ∀ q : Domain r ε, q.val.1 ≤ 0 →
      Φ q = oldInclusion i (boundaryToCaps R rim) (C q.val))
    (hc : ∀ q : Domain r ε, 0 ≤ q.val.1 →
      Φ q = capInclusion i (boundaryToCaps R rim)
        ⟨l,capPoint (R l) r ε hR hε q⟩) :
    Φ '' {q : Domain r ε | q.val ∈ Ioo (-ρ) η ×ˢ Ioo (s-δ) (s+δ)} ∈
      𝓝 (oldInclusion i (boundaryToCaps R rim) (i b)) := by
  have hηR : η < R l := hηε.trans_lt hε
  have hεpos : 0 < ε := hη.trans_le hηε
  let V : Set (CapFamily R) :=
    (fun q : Domain ρ η => (⟨l,capPoint (R l) ρ η hR hηR q⟩ : CapFamily R)) ''
      {q : Domain ρ η | 0 ≤ q.val.1 ∧ q.val.2 ∈ Ioo (s-δ) (s+δ)}
  have hV : V ∈ 𝓝 (boundaryToCaps R rim b) := by
    rw [hseam]
    exact family_image_mem_nhds R l hR hρ hη hηR hδ s
  apply chart_image_mem_nhds i (boundaryToCaps R rim) hi
    (boundaryToCaps_closedEmbedding R rim) b Φ _ hOld hV
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    let q : Domain r ε := ⟨p,⟨⟨by linarith [hp.1.1],hp.1.2.trans_lt hεpos⟩,mem_univ _⟩⟩
    refine ⟨q,⟨⟨hp.1.1,hp.1.2.trans_lt hη⟩,hp.2⟩,?_⟩
    exact ho q hp.1.2
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    let q : Domain r ε := ⟨p.val,⟨⟨by linarith [p.property.1.1],
      p.property.1.2.trans_le hηε⟩,mem_univ _⟩⟩
    refine ⟨q,⟨p.property.1,hp.2⟩,?_⟩
    rw [hc q hp.1]
    rfl
end SteklovLean.PhysicalCapSeamImageNeighborhood

/-- info: 'SteklovLean.PhysicalCapSeamImageNeighborhood.image_window_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapSeamImageNeighborhood.image_window_mem_nhds
