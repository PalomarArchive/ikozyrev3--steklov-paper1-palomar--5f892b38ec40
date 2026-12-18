module

public import SteklovLean.ExteriorBoundedGradientHeight
public import SteklovLean.RegularEndSmoothConformalEnd

@[expose] public section

/-! # Compact coverage survives restriction of the original article ends

Bounded gradient controls the height of the discarded finite radial strips.
Properness of the original immersion then supplies compact sets containing
these strips. This transfers coverage from the original article charts to
the physical tails used in the constructed smooth puncture data.
-/
noncomputable section
open Set Metric Manifold
open scoped ContDiff
namespace SteklovLean.RegularEndArticleCompactCover
open ImmersionCoordinates RegularEndArticleCarrier RegularEndCartesianRestriction
open RegularEndSmoothParametrization RegularEndSmoothConformalEnd
open ExteriorGraphImmersionWitness

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- A finite strip of the original article end has bounded ambient position,
including points arbitrarily close to the original inner radius. -/
theorem exists_norm_immersion_bound_on_removed
    (G : ArticleRegularGraphEnd F) {S : ℝ} (hRS : G.R ≤ S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ G.endSet,
      p ∉ restrictedEnd hRS G.chart → ‖F.toFun p‖ ≤ B := by
  obtain ⟨C, hC, hgrad⟩ := G.bounded_gradient
  obtain ⟨B, hB, hheight⟩ := ExteriorBoundedGradientHeight.exists_height_bound
    (S := S) G.hR hC (G.hf.of_le (by norm_num)) hgrad
  let L := Lce.toContinuousLinearMap
  refine ⟨‖L‖ * (max S 0 + B) + ‖G.frame (0 : Ambient3)‖, by positivity, ?_⟩
  intro p hp hremoved
  let x := G.chart.symm ⟨p, hp⟩
  have hx : (G.chart x : M) = p := by simp [x]
  have hrad : ‖(x : GraphBase)‖ ≤ S := by
    apply le_of_not_gt
    intro h
    exact hremoved (hx ▸ (mem_restrictedEnd_iff hRS G.chart x).mpr h)
  have hheightx := hheight x.1 x.2.1 hrad
  have hprod : ‖(x.1, G.f x.1)‖ ≤ max S 0 + B := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (by linarith [le_max_left S 0])
      (by linarith [le_max_right S 0])
  have hgraph : G.frame (F.toFun p) = L (x.1, G.f x.1) := by
    rw [← hx, G.immersion_chart]
    rfl
  calc
    ‖F.toFun p‖ = dist (G.frame (F.toFun p)) (G.frame (0 : Ambient3)) := by
      rw [G.frame.dist_map, dist_zero_right]
    _ ≤ ‖G.frame (F.toFun p)‖ + ‖G.frame (0 : Ambient3)‖ := by
      rw [dist_eq_norm]
      exact norm_sub_le _ _
    _ ≤ ‖L‖ * (max S 0 + B) + ‖G.frame (0 : Ambient3)‖ := by
      rw [hgraph]
      exact add_le_add
        ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg L))) le_rfl

/-- Restriction preserves the finite original cover after enlarging its core
by compact preimages of ambient balls containing all discarded strips. -/
theorem exists_compact_core_after_restricting_article_ends
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (S : J → ℝ) (hRS : ∀ l, (G l).R ≤ S l)
    (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (G l).endSet = univ) :
    ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧
      K' ∪ ⋃ l, restrictedEnd (hRS l) (G l).chart = univ := by
  classical
  have hb := fun l ↦ exists_norm_immersion_bound_on_removed (G l) (hRS l)
  let B : J → ℝ := fun l ↦ Classical.choose (hb l)
  let K' := K ∪ ⋃ l, F.toFun ⁻¹' closedBall (0 : Ambient3) (B l)
  refine ⟨K', hK.union (isCompact_iUnion fun l ↦
    hproper.isCompact_preimage (isCompact_closedBall _ _)), subset_union_left, ?_⟩
  apply eq_univ_of_forall
  intro p
  have hp : p ∈ K ∪ ⋃ l, (G l).endSet := by rw [hcover]; trivial
  rcases hp with hp | hp
  · exact Or.inl (Or.inl hp)
  · obtain ⟨l, hl⟩ := mem_iUnion.mp hp
    by_cases htail : p ∈ restrictedEnd (hRS l) (G l).chart
    · exact Or.inr (mem_iUnion.mpr ⟨l, htail⟩)
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, by
        change dist (F.toFun p) 0 ≤ B l
        rw [dist_zero_right]
        exact (Classical.choose_spec (hb l)).2 p hl htail⟩))

variable [IsManifold I ∞ M]

/-- The puncture carrier restrictions supplied by the local construction
inherit a compact cover from the original article graph ends. -/
theorem exists_compact_cover_smoothPunctures
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (G l).endSet = univ) :
    ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧
      K' ∪ ⋃ l, (A l).D.endSet = univ := by
  obtain ⟨K', hK', hsub, hcover'⟩ := exists_compact_core_after_restricting_article_ends
    G (fun l ↦ (A l).S) (fun l ↦ (A l).hRS) hproper hK hcover
  refine ⟨K', hK', hsub, ?_⟩
  simpa only [fun l ↦ (A l).endSet_eq] using hcover'

/-- Constructed carrier ends inherit pairwise disjointness from the original
article ends, independently of the selected puncture radii. -/
theorem disjoint_smoothPuncture_ends
    {J : Type*} (G : J → ArticleRegularGraphEnd F)
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (G l).endSet (G k).endSet)
    {l k : J} (hlk : l ≠ k) : Disjoint (A l).D.endSet (A k).D.endSet := by
  apply (hdisjoint hlk).mono
  · rw [(A l).endSet_eq]
    exact restrictedEnd_subset _ _
  · rw [(A k).endSet_eq]
    exact restrictedEnd_subset _ _

end SteklovLean.RegularEndArticleCompactCover

/-- info: 'SteklovLean.RegularEndArticleCompactCover.exists_norm_immersion_bound_on_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndArticleCompactCover.exists_norm_immersion_bound_on_removed

/-- info: 'SteklovLean.RegularEndArticleCompactCover.exists_compact_core_after_restricting_article_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndArticleCompactCover.exists_compact_core_after_restricting_article_ends

/-- info: 'SteklovLean.RegularEndArticleCompactCover.exists_compact_cover_smoothPunctures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndArticleCompactCover.exists_compact_cover_smoothPunctures

/-- info: 'SteklovLean.RegularEndArticleCompactCover.disjoint_smoothPuncture_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndArticleCompactCover.disjoint_smoothPuncture_ends
