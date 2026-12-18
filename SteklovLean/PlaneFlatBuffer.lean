module

public import SteklovLean.PlaneDifferenceCutoff

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.PlaneFlatBuffer
open PlaneDifferenceIntegration

/-- Retain the whole flat buffer, the original compact and both evaluation
points of every small difference, rather than only the supports of test differences. -/
theorem exists_buffer {K U : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (B C : Set (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ),
      IsCompact B ∧ K ⊆ B ∧ B ⊆ C ∧ IsCompact C ∧ C ⊆ U ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ C ∧
      (∀ x ∈ B, χ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      (∀ x ∈ K, ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ → x + h • v ∈ B) ∧
      ∀ (φ : ℝ × ℝ → ℝ), tsupport φ ⊆ K →
        ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ → tsupport (quotient φ v h) ⊆ B := by
  obtain ⟨δ, hδ, hb⟩ := hK.exists_cthickening_subset_open hU hKU
  let B := Metric.cthickening δ K
  have hB : IsCompact B := hK.cthickening
  obtain ⟨χ, hχ, hc, hs, hone, _⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open hB hU hb
  refine ⟨δ, hδ, B, B ∪ tsupport χ, χ, hB, Metric.self_subset_cthickening K,
    subset_union_left, hB.union hc, union_subset hb hs, hχ, hc, subset_union_right,
    fun x hx ↦ eventually_nhdsSet_iff_forall.mp hone x hx, ?_, ?_⟩
  · intro x hx v h hh
    apply Metric.thickening_subset_cthickening δ K
    apply Metric.mem_thickening_iff.mpr
    exact ⟨x, hx, by simpa only [dist_eq_norm, add_sub_cancel_left] using hh⟩
  · intro φ hφ v h hh x hx
    rcases PlaneDifferenceTest.support φ v h hx with hx | hx
    · apply Metric.thickening_subset_cthickening δ K
      apply Metric.mem_thickening_iff.mpr
      exact ⟨x + h • v, hφ hx, by
        simpa only [dist_eq_norm, sub_add_cancel_left, norm_neg] using hh⟩
    · exact Metric.self_subset_cthickening K (hφ hx)

/-- The actual indicator-cutoff reading equals the raw reading at any point
of the retained flat buffer. -/
theorem value {B C : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ}
    (hBC : B ⊆ C) (hχ : ∀ x ∈ B, χ =ᶠ[𝓝 x] fun _ ↦ 1)
    (q : ℝ × ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∈ B) :
    C.indicator (fun y ↦ χ y * q y) x = q x := by
  rw [indicator_of_mem (hBC hx), (hχ x hx).self_of_nhds, one_mul]

/-- Both evaluation points are kept: the signed difference of the localized
coefficient is exactly the raw difference, with no derivative assumption on q. -/
theorem difference {B C : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ}
    (hBC : B ⊆ C) (hχ : ∀ x ∈ B, χ =ᶠ[𝓝 x] fun _ ↦ 1)
    (q : ℝ × ℝ → ℝ) (x v : ℝ × ℝ) (h : ℝ)
    (hx : x ∈ B) (hshift : x + h • v ∈ B) :
    quotient (C.indicator (fun y ↦ χ y * q y)) v h x = quotient q v h x := by
  unfold quotient
  rw [value hBC hχ q hx, value hBC hχ q hshift]

end SteklovLean.PlaneFlatBuffer

/-- info: 'SteklovLean.PlaneFlatBuffer.exists_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneFlatBuffer.exists_buffer

/-- info: 'SteklovLean.PlaneFlatBuffer.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneFlatBuffer.value

/-- info: 'SteklovLean.PlaneFlatBuffer.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneFlatBuffer.difference
