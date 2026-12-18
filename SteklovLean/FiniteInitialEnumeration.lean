module

public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.Hom.Set
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Function
namespace SteklovLean.FiniteInitialEnumeration

/-- Every infinite linear order with finite initial segments admits an
exhaustive increasing enumeration. No ordering or enumeration is an input. -/
theorem exists_orderIso {ι : Type*} [LinearOrder ι] [Infinite ι]
    (h : ∀ i : ι, (Iic i).Finite) : Nonempty (ℕ ≃o ι) := by
  classical
  let f : ι → ℕ := fun i ↦ (h i).toFinset.card
  have hf : StrictMono f := by
    intro i j hij
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro k hk
      simpa only [Set.Finite.mem_toFinset, mem_Iic] using
        le_trans (show k ≤ i by simpa using hk) hij.le
    · intro he
      have hj : j ∈ (h i).toFinset := by rw [he]; simp
      exact (not_le.mpr hij) (by simpa using hj)
  let g : ι ≃o range f := hf.orderIso f
  let : Infinite (range f) := Infinite.of_injective g g.injective
  exact ⟨(Nat.Subtype.orderIsoOfNat (range f)).trans g.symm⟩

end SteklovLean.FiniteInitialEnumeration

/-- info: 'SteklovLean.FiniteInitialEnumeration.exists_orderIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteInitialEnumeration.exists_orderIso
