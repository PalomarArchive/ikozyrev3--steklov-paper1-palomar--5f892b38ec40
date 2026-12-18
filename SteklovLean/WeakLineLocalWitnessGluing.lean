module
public import SteklovLean.WeakOpenCover
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace SteklovLean.WeakLineLocalWitnessGluing
open WeakDeriv

theorem exists_global_witness {f : ℝ → ℝ} {U : Set ℝ}
    (hl : ∀ x ∈ U, ∃ W : Set ℝ, IsOpen W ∧ x ∈ W ∧
      ∃ g : ℝ → ℝ, HasWeakLineDerivAtOnLocallyL2 volume f g 1 W) :
    ∃ g : ℝ → ℝ, HasWeakLineDerivAtOnLocallyL2 volume f g 1 U := by
  classical
  choose W hW hxW v hv using (fun x : U ↦ hl x.val x.property)
  obtain ⟨r,hr,hcover⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    W hW (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxW ⟨x,hx⟩⟩)
  letI : Countable r := hr.to_subtype
  let g (x : ℝ) := if hx : ∃ i : r, x ∈ W i.val then v (Classical.choose hx).val x else 0
  have hpair : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i j : r,
      x ∈ W i.val ∩ W j.val → v i.val x = v j.val x := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    exact HasWeakLineDerivAtOnLocallyL2.unique_on ((hW i.val).inter (hW j.val))
      ((hv i.val).restrict inter_subset_left) ((hv j.val).restrict inter_subset_right)
  have he (i : r) : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ W i.val → v i.val x = g x := by
    filter_upwards [hpair] with x hx hxi
    have hmem : ∃ j : r, x ∈ W j.val := ⟨i,hxi⟩
    simp only [g,dite_eq_left hmem]
    exact hx i (Classical.choose hmem) ⟨hxi,Classical.choose_spec hmem⟩
  have hfixed (i : r) : HasWeakLineDerivAtOnLocallyL2 volume f g 1 (W i.val) :=
    (hv i.val).congr_ae_on (.of_forall (fun _ _ ↦ rfl)) (he i)
  refine ⟨g,WeakOpenCover.weakLine (fun i : r ↦ hW i.val) ?_ hfixed⟩
  intro x hx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hcover hx)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
end SteklovLean.WeakLineLocalWitnessGluing
