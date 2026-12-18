module

public import SteklovLean.PlaneDifferenceTest

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.PlaneDifferenceCommonSupport
open PlaneDifferenceIntegration

/-- One compact buffer and one displacement allowance work for every test
supported in the given compact, hence for a whole approximating sequence. -/
theorem buffer {K U : Set (ℝ × ℝ)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : Set (ℝ × ℝ), IsCompact B ∧ B ⊆ U ∧
      ∀ (φ : ℝ × ℝ → ℝ), tsupport φ ⊆ K →
        ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ → tsupport (quotient φ v h) ⊆ B := by
  obtain ⟨δ, hδ, hb⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨δ, hδ, Metric.cthickening δ K, hK.cthickening, hb, ?_⟩
  intro φ hs v h hh x hx
  rcases PlaneDifferenceTest.support φ v h hx with hx | hx
  · apply Metric.thickening_subset_cthickening δ K
    apply Metric.mem_thickening_iff.mpr
    exact ⟨x + h • v, hs hx, by
      simpa only [dist_eq_norm, sub_add_cancel_left, norm_neg] using hh⟩
  · exact Metric.self_subset_cthickening K (hs hx)

/-- Localization of the scalar pairing is exact when the multiplier is one
on the test support and the indicator buffer contains that support. -/
theorem scalar_pair (φ q χ : ℝ × ℝ → ℝ) {B : Set (ℝ × ℝ)}
    (hs : tsupport φ ⊆ B) (hχ : ∀ x ∈ tsupport φ, χ x = 1) (x : ℝ × ℝ) :
    φ x * B.indicator (fun y ↦ χ y * q y) x = φ x * q x := by
  by_cases hx : x ∈ tsupport φ
  · simp [Set.indicator_of_mem (hs hx), hχ x hx]
  · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hz]

/-- The same localization preserves the derivative pairing, since its support
is contained in the original test support. -/
theorem derivative_pair (φ q χ : ℝ × ℝ → ℝ) {B : Set (ℝ × ℝ)}
    (hs : tsupport φ ⊆ B) (hχ : ∀ x ∈ tsupport φ, χ x = 1)
    (x w : ℝ × ℝ) :
    fderiv ℝ φ x w * B.indicator (fun y ↦ χ y * q y) x = fderiv ℝ φ x w * q x := by
  exact scalar_pair (fun y ↦ fderiv ℝ φ y w) q χ
    ((tsupport_fderiv_apply_subset ℝ w).trans hs)
    (fun y hy ↦ hχ y ((tsupport_fderiv_apply_subset ℝ w) hy)) x

/-- Localized flux and source satisfy exactly the same two-component test
equation. No integrability or equation is inferred from a support heuristic. -/
theorem equation (φ χ ρ : ℝ × ℝ → ℝ) (A : Fin 2 → ℝ × ℝ → ℝ)
    (w : Fin 2 → ℝ × ℝ) {B : Set (ℝ × ℝ)}
    (hs : tsupport φ ⊆ B) (hχ : ∀ x ∈ tsupport φ, χ x = 1)
    (he : (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * A i x) = ∫ x, φ x * ρ x) :
    (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * B.indicator (fun y ↦ χ y * A i y) x) =
      ∫ x, φ x * B.indicator (fun y ↦ χ y * ρ y) x := by
  simp_rw [derivative_pair φ _ χ hs hχ, scalar_pair φ ρ χ hs hχ]
  exact he

end SteklovLean.PlaneDifferenceCommonSupport

/-- info: 'SteklovLean.PlaneDifferenceCommonSupport.buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceCommonSupport.buffer

/-- info: 'SteklovLean.PlaneDifferenceCommonSupport.scalar_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceCommonSupport.scalar_pair

/-- info: 'SteklovLean.PlaneDifferenceCommonSupport.derivative_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceCommonSupport.derivative_pair

/-- info: 'SteklovLean.PlaneDifferenceCommonSupport.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceCommonSupport.equation
