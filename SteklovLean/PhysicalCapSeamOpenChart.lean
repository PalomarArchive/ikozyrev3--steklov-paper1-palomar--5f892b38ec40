module

public import SteklovLean.EmbeddedNeighborhoodChart
public import SteklovLean.PhysicalCapSeamClosedEmbedding

@[expose] public section

/-! Genuine open charts for the same two-sided seam parametrization. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace SteklovLean.PhysicalCapSeamOpenChart
open PhysicalCapSeamMap PhysicalCapSeamClosedEmbedding

/-- Closed-rectangle embedding and actual image coverage produce an open chart,
with the original seam map retained on its entire source. -/
theorem exists_open_chart {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (s : ℝ)
    (Φ : C(Domain r ε, Z))
    (hi : InjOn Φ {q | q.val.2 ∈ Ioo (s-Real.pi) (s+Real.pi)})
    (hn : Φ '' {q | q.val ∈ Ioo (-(r/2)) (ε/2) ×ˢ
      Ioo (s-Real.pi/2) (s+Real.pi/2)} ∈
      nhds (Φ ⟨(0,s), ⟨⟨by linarith, hε⟩, mem_univ _⟩⟩)) :
    ∃ e : OpenPartialHomeomorph Plane Z,
      (0,s) ∈ e.source ∧
      e.source ⊆ Ioo (-(r/2)) (ε/2) ×ˢ Ioo (s-Real.pi/2) (s+Real.pi/2) ∧
      ∀ q : Domain r ε, q.val ∈ e.source → e q.val = Φ q := by
  let a : Window r ε s → Plane := fun p => (p.1.val,p.2.val)
  let b : Window r ε s → Z := fun p => Φ (windowInclusion hr hε s p)
  let S : Set Plane := Ioo (-(r/2)) (ε/2) ×ˢ Ioo (s-Real.pi/2) (s+Real.pi/2)
  let U : Set (Window r ε s) := a ⁻¹' S
  let p : Window r ε s := ⟨⟨0, by constructor <;> linarith⟩,
    ⟨s, by constructor <;> linarith [Real.pi_pos]⟩⟩
  have ha : IsEmbedding a := by
    apply IsClosedEmbedding.isEmbedding
    apply ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).isClosedEmbedding
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hb : IsEmbedding b := (closedEmbedding_window hr hε s Φ hi).isEmbedding
  have lift (q : Plane) (hq : q ∈ S) : ∃ w : Window r ε s, a w = q := by
    exact ⟨⟨⟨q.1, ⟨by dsimp [S] at hq; linarith [hq.1.1], hq.1.2.le⟩⟩,
      ⟨q.2, ⟨hq.2.1.le, hq.2.2.le⟩⟩⟩, rfl⟩
  have haU : a '' U = S := by
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hq; obtain ⟨w, hw⟩ := lift q hq
      exact ⟨w, by change a w ∈ S; rwa [hw], hw⟩
  have hbU : b '' U = Φ '' {q | q.val ∈ S} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨windowInclusion hr hε s w, hw, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw⟩ := lift q.val hq
      refine ⟨w, ?_, ?_⟩
      · change a w ∈ S; rwa [hw]
      · apply congrArg Φ; exact Subtype.ext hw
  have hnb : b '' U ∈ nhds (b p) := by rw [hbU]; exact hn
  obtain ⟨W, hWU, e, hs, _, hp, he⟩ :=
    EmbeddedNeighborhoodChart.exists_chart ha hb (haU ▸ isOpen_Ioo.prod isOpen_Ioo) hnb
  refine ⟨e, hp, ?_, ?_⟩
  · rw [hs]; exact (image_mono hWU).trans (haU.subset)
  · intro q hq
    rw [hs] at hq
    obtain ⟨w, hw, heq⟩ := hq
    rw [← heq, he w hw]
    apply congrArg Φ
    exact Subtype.ext heq

end SteklovLean.PhysicalCapSeamOpenChart

/-- info: 'SteklovLean.PhysicalCapSeamOpenChart.exists_open_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapSeamOpenChart.exists_open_chart
