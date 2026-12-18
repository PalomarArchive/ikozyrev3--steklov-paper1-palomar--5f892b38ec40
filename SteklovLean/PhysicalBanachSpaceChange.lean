module

public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

/-!
# Complete physical realizations with the same fields have equivalent norms

Continuous injective realization in a common Hausdorff normed space determines
the graph of a change of complete carriers. Pointwise range inclusion therefore
suffices for a bounded lift by the closed graph theorem. The range inclusion is
an explicit obligation that must be proved in each geometric application.
-/

noncomputable section

open Function Set
open scoped Topology

namespace SteklovLean.PhysicalBanachSpaceChange

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (p : X →L[ℝ] Z) (q : Y →L[ℝ] Z) (hp : Injective p)

include hp in
/-- Pointwise physical range inclusion gives a bounded linear lift between
complete carriers. No bound for the lifted operator is assumed. -/
theorem exists_lift_of_range_subset (hrange : range q ⊆ range p) :
    ∃ T : Y →L[ℝ] X, ∀ y, p (T y) = q y := by
  choose T hT using fun y ↦ hrange (mem_range_self y)
  let L : Y →ₗ[ℝ] X := {
    toFun := T
    map_add' y z := hp (by rw [hT, map_add, map_add, hT, hT])
    map_smul' c y := hp (by simp only [hT, map_smul, RingHom.id_apply]) }
  have hg : IsClosed (L.graph : Set (Y × X)) := by
    have he : (L.graph : Set (Y × X)) = {z | p z.2 = q z.1} := by
      ext z
      change z.2 = T z.1 ↔ p z.2 = q z.1
      constructor
      · intro h
        rw [h, hT]
      · intro h
        exact hp (h.trans (hT z.1).symm)
    rw [he]
    exact isClosed_eq (p.continuous.comp continuous_snd) (q.continuous.comp continuous_fst)
  exact ⟨ContinuousLinearMap.ofIsClosedGraph hg, hT⟩

include hp in
/-- Two faithful complete realizations of the same physical fields have
continuously linearly equivalent norms, with identical physical readings. -/
theorem exists_equiv_of_range_eq (hq : Injective q) (hrange : range p = range q) :
    ∃ T : Y ≃L[ℝ] X, ∀ y, p (T y) = q y := by
  obtain ⟨U, hU⟩ := exists_lift_of_range_subset p q hp hrange.symm.subset
  obtain ⟨V, hV⟩ := exists_lift_of_range_subset q p hq hrange.subset
  have hl : LeftInverse V U := fun y ↦ hq ((hV (U y)).trans (hU y))
  have hr : RightInverse V U := fun x ↦ hp ((hU (V x)).trans (hV x))
  exact ⟨ContinuousLinearEquiv.equivOfInverse U V hl hr, hU⟩

end SteklovLean.PhysicalBanachSpaceChange

/-- info: 'SteklovLean.PhysicalBanachSpaceChange.exists_lift_of_range_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBanachSpaceChange.exists_lift_of_range_subset

/-- info: 'SteklovLean.PhysicalBanachSpaceChange.exists_equiv_of_range_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBanachSpaceChange.exists_equiv_of_range_eq
