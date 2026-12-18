module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-! Open charts extracted from two embeddings of the same parameter space. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace SteklovLean.EmbeddedNeighborhoodChart

/-- A common parameter neighborhood has open images on both sides after shrinking.
Only the second image is initially required to contain a neighborhood. -/
theorem exists_common_open_images {K E Z : Type*}
    [TopologicalSpace K] [TopologicalSpace E] [TopologicalSpace Z]
    {a : K → E} {b : K → Z} (ha : IsEmbedding a) (hb : IsEmbedding b)
    {U : Set K} (hU : IsOpen (a '' U)) {p : K}
    (hp : b '' U ∈ nhds (b p)) :
    ∃ W : Set K, p ∈ W ∧ W ⊆ U ∧ IsOpen (a '' W) ∧ IsOpen (b '' W) := by
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hp
  let W := b ⁻¹' V
  have hWU : W ⊆ U := by
    intro q hq
    obtain ⟨q', hq', he⟩ := hVU hq
    exact hb.injective he ▸ hq'
  have hW : IsOpen W := hV.preimage hb.continuous
  obtain ⟨O, hO, hOW⟩ := ha.toIsInducing.isOpen_iff.mp hW
  have haW : a '' W = O ∩ a '' U := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨by rw [← hOW] at hq; exact hq, ⟨q, hWU hq, rfl⟩⟩
    · rintro ⟨hx, q, hq, rfl⟩
      exact ⟨q, by rw [← hOW]; exact hx, rfl⟩
  have hbW : b '' W = V := image_preimage_eq_of_subset (hVU.trans (image_subset_range _ _))
  exact ⟨W, hpV, hWU, haW ▸ hO.inter hU, hbW ▸ hV⟩

/-- The chart agrees with both original embeddings on its entire source. -/
theorem exists_chart {K E Z : Type*}
    [TopologicalSpace K] [TopologicalSpace E] [TopologicalSpace Z]
    {a : K → E} {b : K → Z} (ha : IsEmbedding a) (hb : IsEmbedding b)
    {U : Set K} (hU : IsOpen (a '' U)) {p : K}
    (hp : b '' U ∈ nhds (b p)) :
    ∃ W : Set K, W ⊆ U ∧ ∃ e : OpenPartialHomeomorph E Z,
      e.source = a '' W ∧ e.target = b '' W ∧
      a p ∈ e.source ∧ ∀ q ∈ W, e (a q) = b q := by
  obtain ⟨W, hpW, hWU, haW, hbW⟩ := exists_common_open_images ha hb hU hp
  let A : TopologicalSpace.Opens E := ⟨a '' W, haW⟩
  let B : TopologicalSpace.Opens Z := ⟨b '' W, hbW⟩
  let na : Nonempty A := ⟨⟨a p, ⟨p, hpW, rfl⟩⟩⟩
  let nb : Nonempty B := ⟨⟨b p, ⟨p, hpW, rfl⟩⟩⟩
  let ia := A.openPartialHomeomorphSubtypeCoe na
  let ib := B.openPartialHomeomorphSubtypeCoe nb
  let h : A ≃ₜ B := (ha.homeomorphImage W).symm.trans (hb.homeomorphImage W)
  let e := (ia.symm.trans h.toOpenPartialHomeomorph).trans ib
  have hs : e.source = a '' W := by
    simp [e, ia, ib, A]
  have ht : e.target = b '' W := by
    simp [e, ia, ib, B]
  refine ⟨W, hWU, e, hs, ht, hs ▸ ⟨p, hpW, rfl⟩, ?_⟩
  intro q hq
  have hi : ia.symm (a q) = ⟨a q, ⟨q, hq, rfl⟩⟩ :=
    ia.left_inv (x := ⟨a q, ⟨q, hq, rfl⟩⟩) (by simp [ia])
  change (h (ia.symm (a q))).val = b q
  rw [hi]
  have hh : (ha.homeomorphImage W).symm ⟨a q, ⟨q, hq, rfl⟩⟩ = ⟨q, hq⟩ :=
    (ha.homeomorphImage W).symm_apply_apply ⟨q, hq⟩
  change ((hb.homeomorphImage W) ((ha.homeomorphImage W).symm _)).val = b q
  rw [hh]
  rfl

end SteklovLean.EmbeddedNeighborhoodChart

/-- info: 'SteklovLean.EmbeddedNeighborhoodChart.exists_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EmbeddedNeighborhoodChart.exists_chart
