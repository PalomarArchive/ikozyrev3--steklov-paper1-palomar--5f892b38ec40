module

public import SteklovLean.CompactOneSidedCollar

@[expose] public section

/-! A continuous injective one-sided strip map restricts to a closed embedding
on a smaller compact closed strip. This does not assert image-neighborhood coverage. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace SteklovLean.OneSidedClosedStripEmbedding
open CompactOneSidedCollar

variable {B M : Type*} [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace M] [T2Space M]

theorem isClosedEmbedding_closedStrip {r : ℝ} (hr : 0 < r) {F : B × OldTime → M}
    (hc : ContinuousOn F (univ ×ˢ strip r)) (hi : InjOn F (univ ×ˢ strip r)) :
    Topology.IsClosedEmbedding (fun p : B × Icc (-r/2) 0 =>
      F (p.1,⟨(p.2 : ℝ),p.2.property.2⟩)) := by
  let T : B × Icc (-r/2) 0 → B × OldTime :=
    fun p => (p.1,⟨(p.2 : ℝ),p.2.property.2⟩)
  have hT : Continuous T := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hm : ∀ p, T p ∈ univ ×ˢ strip r := by
    intro p
    refine ⟨mem_univ _,?_⟩
    change -r < (p.2 : ℝ)
    linarith [p.2.property.1]
  apply (hc.comp_continuous hT hm).isClosedEmbedding
  intro p q hpq
  have he := hi (hm p) (hm q) hpq
  apply Prod.ext
  · have he1 := congrArg (fun x : B × OldTime => x.1) he
    exact he1
  · apply Subtype.ext
    exact congrArg (fun x : B × OldTime => (x.2 : ℝ)) he

end SteklovLean.OneSidedClosedStripEmbedding

/-- info: 'SteklovLean.OneSidedClosedStripEmbedding.isClosedEmbedding_closedStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OneSidedClosedStripEmbedding.isClosedEmbedding_closedStrip
