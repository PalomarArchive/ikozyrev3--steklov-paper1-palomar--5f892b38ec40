module

public import SteklovLean.CompactOneSidedCollar

@[expose] public section

/-! Transfer local continuity through germ equality, then obtain a common
continuous strip by compactness of the seam. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace SteklovLean.CompactOneSidedCollarContinuity
open CompactOneSidedCollar

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_open_continuousOn_of_eventuallyEq {F G : X → Y} {x : X}
    (he : F =ᶠ[𝓝 x] G) {V : Set X} (hV : IsOpen V) (hx : x ∈ V)
    (hG : ContinuousOn G V) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ContinuousOn F W := by
  refine ⟨V ∩ interior {p | F p = G p},hV.inter isOpen_interior,
    ⟨hx,mem_interior_iff_mem_nhds.mpr he⟩,?_⟩
  apply hG.congr_mono _ inter_subset_left
  intro p hp
  have heq : p ∈ {q | F q = G q} := interior_subset hp.2
  exact heq

/-- Local continuity on open neighborhoods of a compact seam yields
continuity on a uniform one-sided strip. -/
theorem exists_uniform_continuous_strip {K : Set X} (hK : IsCompact K)
    {F : X × OldTime → Y}
    (hloc : ∀ x ∈ K, ∃ W : Set (X × OldTime),
      IsOpen W ∧ (x,zeroTime) ∈ W ∧ ContinuousOn F W) :
    ∃ (r : ℝ) (U : Set X), 0 < r ∧ IsOpen U ∧ K ⊆ U ∧
      ContinuousOn F (U ×ˢ strip r) := by
  classical
  choose W hW hxW hcW using (fun x : K => hloc x.1 x.2)
  let V : Set (X × OldTime) := ⋃ x : K, W x
  have hV : IsOpen V := isOpen_iUnion hW
  have hs : K ×ˢ {zeroTime} ⊆ V := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have ht' : t = zeroTime := ht
    subst t
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxW ⟨x,hx⟩⟩
  have hc : ContinuousOn F V := by
    intro p hp
    obtain ⟨x,hpx⟩ := mem_iUnion.mp hp
    exact ((hcW x p hpx).continuousAt ((hW x).mem_nhds hpx)).continuousWithinAt
  obtain ⟨r,U,hr,hU,hKU,hUV⟩ := exists_uniform_strip hK hV hs
  exact ⟨r,U,hr,hU,hKU,hc.mono hUV⟩

end SteklovLean.CompactOneSidedCollarContinuity

/-- info: 'SteklovLean.CompactOneSidedCollarContinuity.exists_open_continuousOn_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactOneSidedCollarContinuity.exists_open_continuousOn_of_eventuallyEq

/-- info: 'SteklovLean.CompactOneSidedCollarContinuity.exists_uniform_continuous_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactOneSidedCollarContinuity.exists_uniform_continuous_strip
