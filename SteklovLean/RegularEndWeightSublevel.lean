module

public import SteklovLean.RegularEndCutoffWeight

@[expose] public section

/-! # Compact sublevels of the actual finite-end weight
A compact core and the original proper immersion control the part removed
when the ends are truncated. The weight is exactly the end radius beyond
its transition annulus, so its sublevels lie in that constructed compact set.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold
namespace SteklovLean.RegularEndWeightSublevel
open ImmersionCoordinates RegularEndCompactCore RegularEndCutoffWeight
open RegularEndClosedTail RegularEndCartesianRestriction

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- Compactness of weight sublevels follows from the original finite-end
geometry; properness of the weight itself is not an input. -/
theorem isCompact_sublevel {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e)
    (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ e, (D e).endSet = Set.univ) (B : ℝ) :
    IsCompact {p : M | globalWeight D R₀ p ≤ B} := by
  let S : κ → ℝ := fun e ↦ max (D e).R (max (2 * R₀ e) B)
  have hRS (e : κ) : (D e).R ≤ S e := le_max_left _ _
  have hS₂ (e : κ) : 2 * R₀ e ≤ S e := (le_max_left _ _).trans (le_max_right _ _)
  have hSB (e : κ) : B ≤ S e := (le_max_right _ _).trans (le_max_right _ _)
  apply (isCompact_enlargedCore D S hproper hK).of_isClosed_subset
    (isClosed_le (contMDiff_two_globalWeight D R₀ hDR hR₀).continuous continuous_const)
  intro p hp
  by_contra hn
  have hall : p ∈ enlargedCore D S K ∪ ⋃ e, restrictedEnd (hRS e) (D e).chart := by
    rw [enlargedCore_cover D S hRS hcover]
    trivial
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp (hall.resolve_left hn)
  have hr : S e < frameRadius (D e) p := by
    rcases he with ⟨z, rfl⟩
    rw [frameRadius_chart]
    exact z.2.1
  have hw := globalWeight_on_restrictedEnd D R₀ hdisj e
    (zero_lt_one.trans (hR₀ e)) (hRS e) (hS₂ e) he
  exact (not_lt_of_ge hp) (hw.symm ▸ (hSB e).trans_lt hr)

end SteklovLean.RegularEndWeightSublevel

/-- info: 'SteklovLean.RegularEndWeightSublevel.isCompact_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightSublevel.isCompact_sublevel
