module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndCompactCore
public import SteklovLean.RegularEndPoleNormalForm
public import SteklovLean.RegularEndPhysicalArea
public import SteklovLean.CompatibleHarmonicCappedValueExtension

@[expose] public section

/-!
# A compact core leaving only a prescribed deep pole-chart tail

For a one-ended surface, properness lets us enlarge the original compact core so that every point
outside it lies beyond any prescribed physical radius.  This file records the exact form needed to
turn a puncture-chart limit into a limit on the one-point compactification.
-/

noncomputable section

open Set Manifold Filter Metric
open scoped ContDiff Manifold Topology

namespace SteklovLean.RegularEndCappedTail

open ImmersionCoordinates RegularEndCompactCore RegularEndCartesianRestriction
open RegularEndClosedTail RegularEndConformalEmbedding RegularEndConjugateAsymptotics
open RegularEndPhysicalArea

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

omit [T2Space M] in
/-- Enlarge a compact core so that its complement lies in a specified restricted end.  Any pole
chart membership and radius estimate already known on that restricted end then hold uniformly
outside the enlarged compact set. -/
theorem exists_compact_pole_tail
    (D : ExteriorRegularGraphEnd F) (hproper : IsProperMap F.toFun)
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hcover : K₀ ∪ D.endSet = Set.univ)
    {S : ℝ} (hRS : D.R ≤ S)
    {p : OpenPartialHomeomorph M ℂ} {rOut : ℝ}
    (htail : restrictedEnd hRS D.chart ⊆ p.source)
    (hsmall : ∀ q ∈ restrictedEnd hRS D.chart, ‖p q‖ < rOut) :
    ∃ K : Set M, IsCompact K ∧ ∀ q ∉ K, q ∈ p.source ∧ ‖p q‖ < rOut := by
  let D₁ : Unit → ExteriorRegularGraphEnd F := fun _ ↦ D
  let S₁ : Unit → ℝ := fun _ ↦ S
  have hRS₁ : ∀ j, (D₁ j).R ≤ S₁ j := by
    intro j
    simpa only [D₁, S₁] using hRS
  have hcover₁ : K₀ ∪ ⋃ j, (D₁ j).endSet = Set.univ := by
    simpa only [D₁, iUnion_const] using hcover
  obtain ⟨K, hK, -, hKcover⟩ :=
    construct_compact_core_after_restricting_regular_ends D₁ S₁ hRS₁ hproper hK₀ hcover₁
  refine ⟨K, hK, ?_⟩
  intro q hqK
  have hqunion : q ∈ K ∪ ⋃ j, restrictedEnd (hRS₁ j) (D₁ j).chart := by
    rw [hKcover]
    exact Set.mem_univ q
  have hqtailUnion : q ∈ ⋃ j, restrictedEnd (hRS₁ j) (D₁ j).chart :=
    hqunion.resolve_left hqK
  have hqtail : q ∈ restrictedEnd hRS D.chart := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hqtailUnion
    cases j
    simpa only [D₁, S₁] using hj
  exact ⟨htail hqtail, hsmall q hqtail⟩

omit [T2Space M] in
/-- The quantitative pole expansion forces the pole coordinate into the half-radius disk on every
sufficiently deep physical tail.  This is the reusable arithmetic core formerly embedded in the
comparison-function construction. -/
theorem norm_pole_lt_half_of_frameRadius_gt
    (D : ExteriorRegularGraphEnd F) {p : OpenPartialHomeomorph M ℂ}
    (hT : 0 < targetRadius D)
    (hptarget : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹})
    (hbound : ∀ z ∈ p.target,
      frameRadius D (p.symm z) ≤ ‖z‖⁻¹ + 2 * valueConstant D * ‖z‖)
    {S : ℝ}
    (hS : 2 * targetRadius D + 2 * valueConstant D * (targetRadius D)⁻¹ < S)
    {q : M} (hq : q ∈ p.source) (hqdeep : S < frameRadius D q) :
    ‖p q‖ < (targetRadius D)⁻¹ / 2 := by
  have hK : 0 ≤ valueConstant D := valueConstant_nonneg D
  set rOut : ℝ := (targetRadius D)⁻¹ / 2 with hrOut_def
  have hrOutpos : 0 < rOut := div_pos (inv_pos.mpr hT) two_pos
  have hrOutinv : rOut⁻¹ = 2 * targetRadius D := by
    rw [hrOut_def, inv_div, div_inv_eq_mul]
  by_contra hnot
  have hge : rOut ≤ ‖p q‖ := not_lt.mp hnot
  have hpqtarget : p q ∈ p.target := p.map_source hq
  have hb := hbound (p q) hpqtarget
  rw [p.left_inv hq] at hb
  have hpqlt : ‖p q‖ < (targetRadius D)⁻¹ := by
    rw [hptarget] at hpqtarget
    exact hpqtarget.2
  have hinvle : ‖p q‖⁻¹ ≤ rOut⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hrOutpos hge
  rw [hrOutinv] at hinvle
  have herror : 2 * valueConstant D * ‖p q‖ ≤
      2 * valueConstant D * (targetRadius D)⁻¹ :=
    mul_le_mul_of_nonneg_left hpqlt.le (mul_nonneg (by norm_num) hK)
  linarith

omit [T2Space M] in
/-- Proper one-ended geometry and the quantitative pole expansion produce the exact compact-tail
hypothesis used by `tendsto_coclosedCompact_of_puncture_limit`. -/
theorem exists_compact_half_radius_pole_tail
    (D : ExteriorRegularGraphEnd F) (hproper : IsProperMap F.toFun)
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hcover : K₀ ∪ D.endSet = Set.univ)
    {p : OpenPartialHomeomorph M ℂ}
    (hT : 0 < targetRadius D)
    (hptarget : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹})
    (hphysicalTail :
      {q | q ∈ D.endSet ∧ targetRadius D + valueConstant D < frameRadius D q} ⊆ p.source)
    (hbound : ∀ z ∈ p.target,
      frameRadius D (p.symm z) ≤ ‖z‖⁻¹ + 2 * valueConstant D * ‖z‖) :
    ∃ K : Set M, IsCompact K ∧ ∀ q ∉ K,
      q ∈ p.source ∧ ‖p q‖ < (targetRadius D)⁻¹ / 2 := by
  let S : ℝ := max D.R
      (max (targetRadius D + valueConstant D)
        (2 * targetRadius D + 2 * valueConstant D * (targetRadius D)⁻¹)) + 1
  have hRS : D.R ≤ S := by
    dsimp only [S]
    linarith [le_max_left D.R
      (max (targetRadius D + valueConstant D)
        (2 * targetRadius D + 2 * valueConstant D * (targetRadius D)⁻¹))]
  have hSphysical : targetRadius D + valueConstant D < S := by
    dsimp only [S]
    linarith [le_trans (le_max_left _ _)
      (le_max_right D.R
        (max (targetRadius D + valueConstant D)
          (2 * targetRadius D + 2 * valueConstant D * (targetRadius D)⁻¹)))]
  have hSbound :
      2 * targetRadius D + 2 * valueConstant D * (targetRadius D)⁻¹ < S := by
    dsimp only [S]
    linarith [le_trans (le_max_right _ _)
      (le_max_right D.R
        (max (targetRadius D + valueConstant D)
          (2 * targetRadius D + 2 * valueConstant D * (targetRadius D)⁻¹)))]
  have htail : restrictedEnd hRS D.chart ⊆ p.source := by
    intro q hq
    rw [restrictedEnd_eq_radiusTail D hRS] at hq
    exact hphysicalTail ⟨hq.1, hSphysical.trans hq.2⟩
  have hsmall : ∀ q ∈ restrictedEnd hRS D.chart,
      ‖p q‖ < (targetRadius D)⁻¹ / 2 := by
    intro q hq
    have hq' := hq
    rw [restrictedEnd_eq_radiusTail D hRS] at hq'
    exact norm_pole_lt_half_of_frameRadius_gt D hT hptarget hbound hSbound
      (htail hq) hq'.2
  exact exists_compact_pole_tail D hproper hK₀ hcover hRS htail hsmall

/-- A puncture limit for the original one-ended pole chart is the corresponding limit in the
one-point compactification.  Properness, compact-core enlargement, and the pole-radius estimate
are all discharged internally. -/
theorem tendsto_coclosedCompact_of_original_pole_limit
    (D : ExteriorRegularGraphEnd F) (hproper : IsProperMap F.toFun)
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hcover : K₀ ∪ D.endSet = Set.univ)
    {p : OpenPartialHomeomorph M ℂ}
    (hT : 0 < targetRadius D)
    (hptarget : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹})
    (hphysicalTail :
      {q | q ∈ D.endSet ∧ targetRadius D + valueConstant D < frameRadius D q} ⊆ p.source)
    (hbound : ∀ z ∈ p.target,
      frameRadius D (p.symm z) ≤ ‖z‖⁻¹ + 2 * valueConstant D * ‖z‖)
    {f : M → ℝ} {a : ℝ}
    (hlim : Tendsto (f ∘ p.symm) (𝓝[≠] (0 : ℂ)) (𝓝 a)) :
    Tendsto f (coclosedCompact M) (𝓝 a) := by
  obtain ⟨K, hK, htail⟩ := exists_compact_half_radius_pole_tail
    D hproper hK₀ hcover hT hptarget hphysicalTail hbound
  have hInv : 0 < (targetRadius D)⁻¹ := inv_pos.mpr hT
  exact CompatibleHarmonicCappedValueExtension.tendsto_coclosedCompact_of_puncture_limit
    (half_pos hInv) (half_lt_self hInv) hptarget hK htail hlim

end SteklovLean.RegularEndCappedTail

section AxiomCheck

/-- info: 'SteklovLean.RegularEndCappedTail.exists_compact_pole_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCappedTail.exists_compact_pole_tail

/-- info: 'SteklovLean.RegularEndCappedTail.norm_pole_lt_half_of_frameRadius_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCappedTail.norm_pole_lt_half_of_frameRadius_gt

/-- info: 'SteklovLean.RegularEndCappedTail.exists_compact_half_radius_pole_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCappedTail.exists_compact_half_radius_pole_tail

/-- info: 'SteklovLean.RegularEndCappedTail.tendsto_coclosedCompact_of_original_pole_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCappedTail.tendsto_coclosedCompact_of_original_pole_limit

end AxiomCheck
