module

public import SteklovLean.RegularEndCutoffWeight

@[expose] public section

/-! # The original weight grows at most linearly in ambient distance
Different ends may have different translated Euclidean frames. The explicit
finite constant accounts for every translation without changing the weight.
-/
noncomputable section
open Manifold Set
open scoped ContDiff Manifold
namespace SteklovLean.RegularEndWeightGrowth
open ImmersionCoordinates ImmersionEuclideanFrame RegularEndCompactCore
open RegularEndClosedTail RegularEndCutoffWeight Paper1CutoffWeight

/-- The literal paper interpolation is bounded by one plus its radius. -/
theorem radialWeight_le_one_add {R₀ s : ℝ} (hs : 0 ≤ s) :
    radialWeight R₀ s ≤ 1 + s := by
  have hη := radialCutoff_bounds R₀ s
  have hprod := mul_nonneg hη.1 hs
  unfold radialWeight
  nlinarith

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The translation of the end frame is the only extra ambient-radius term. -/
theorem frameRadius_le_norm_add (D : ExteriorRegularGraphEnd F) (p : M) :
    frameRadius D p ≤ ‖F.toFun p‖ + ‖D.frame (0 : Ambient3)‖ := by
  have hr := immersionPlanarRadius_le_norm (postcompose F D.frame) p
  have ht := dist_triangle (D.frame (F.toFun p)) (D.frame (0 : Ambient3)) 0
  simp only [D.frame.dist_map, dist_zero_right] at ht
  exact hr.trans ht

def frameGrowthConstant {κ : Type*} [Fintype κ] (D : κ → ExteriorRegularGraphEnd F) : ℝ :=
  1 + ∑ e, ‖(D e).frame (0 : Ambient3)‖

theorem one_le_frameGrowthConstant {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) : 1 ≤ frameGrowthConstant D := by
  have h := Finset.sum_nonneg (fun e (_ : e ∈ Finset.univ) ↦ norm_nonneg ((D e).frame (0 : Ambient3)))
  dsimp [frameGrowthConstant]
  linarith

/-- The actual finite-end paper weight admits one explicit global ambient
growth bound. No common frame, compact core or analytic package is assumed. -/
theorem globalWeight_le_ambient {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet)) (p : M) :
    globalWeight D R₀ p ≤ frameGrowthConstant D * (1 + ‖F.toFun p‖) := by
  classical
  have hC := one_le_frameGrowthConstant D
  have hn := norm_nonneg (F.toFun p)
  by_cases hp : ∃ e, p ∈ (D e).endSet
  · obtain ⟨e, he⟩ := hp
    have hT : ‖(D e).frame (0 : Ambient3)‖ ≤
        ∑ d, ‖(D d).frame (0 : Ambient3)‖ :=
      Finset.single_le_sum (fun d _ ↦ norm_nonneg ((D d).frame (0 : Ambient3))) (Finset.mem_univ e)
    have hr := frameRadius_le_norm_add (D e) p
    rw [globalWeight_on_end D R₀ hdisj e he]
    have hw := radialWeight_le_one_add (R₀ := R₀ e)
      (show 0 ≤ frameRadius (D e) p by rw [frameRadius_eq_norm]; exact norm_nonneg _)
    dsimp [frameGrowthConstant] at hC ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) hn]
  · have he : ∀ e, endWeight (D e) (R₀ e) p = 1 :=
      fun e ↦ endWeight_of_not_mem (D e) (R₀ e) (fun h ↦ hp ⟨e, h⟩)
    have hw : globalWeight D R₀ p = 1 := by simp only [globalWeight, he, Finset.prod_const_one]
    rw [hw]
    nlinarith [mul_nonneg (zero_le_one.trans hC) hn]

end SteklovLean.RegularEndWeightGrowth

/-- info: 'SteklovLean.RegularEndWeightGrowth.radialWeight_le_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightGrowth.radialWeight_le_one_add

/-- info: 'SteklovLean.RegularEndWeightGrowth.frameRadius_le_norm_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightGrowth.frameRadius_le_norm_add

/-- info: 'SteklovLean.RegularEndWeightGrowth.frameGrowthConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightGrowth.frameGrowthConstant

/-- info: 'SteklovLean.RegularEndWeightGrowth.one_le_frameGrowthConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightGrowth.one_le_frameGrowthConstant

/-- info: 'SteklovLean.RegularEndWeightGrowth.globalWeight_le_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightGrowth.globalWeight_le_ambient
