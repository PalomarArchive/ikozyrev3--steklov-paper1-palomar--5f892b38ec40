module

public import SteklovLean.PlaneDifferenceCommonSupport
public import SteklovLean.ChartOverlap

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.PlaneDifferenceCutoff
open PlaneDifferenceIntegration

/-- One constructed smooth compact cutoff is one near every sufficiently small
finite-difference support of every test in the original compact. -/
theorem exists_cutoff {K U : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (C : Set (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ),
      IsCompact C ∧ C ⊆ U ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ C ∧
      ∀ (φ : ℝ × ℝ → ℝ), tsupport φ ⊆ K →
        ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ →
          tsupport (quotient φ v h) ⊆ C ∧
          ∀ x ∈ tsupport (quotient φ v h), χ =ᶠ[𝓝 x] fun _ ↦ 1 := by
  obtain ⟨δ, hδ, B, hB, hBU, hb⟩ := PlaneDifferenceCommonSupport.buffer hK hU hKU
  obtain ⟨χ, hχ, hc, hs, hone, _⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open hB hU hBU
  refine ⟨δ, hδ, B ∪ tsupport χ, χ, hB.union hc, union_subset hBU hs,
    hχ, hc, subset_union_right, ?_⟩
  intro φ hφ v h hh
  refine ⟨(hb φ hφ v h hh).trans subset_union_left, ?_⟩
  intro x hx
  exact eventually_nhdsSet_iff_forall.mp hone x (hb φ hφ v h hh hx)

/-- The same cutoff has zero actual derivative on all these supports, in addition
to taking the value one; this is derived from its local constancy. -/
theorem exists_flat_cutoff {K U : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (C : Set (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ),
      IsCompact C ∧ C ⊆ U ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ C ∧
      ∀ (φ : ℝ × ℝ → ℝ), tsupport φ ⊆ K →
        ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ →
          tsupport (quotient φ v h) ⊆ C ∧
          ∀ x ∈ tsupport (quotient φ v h), χ x = 1 ∧ fderiv ℝ χ x = 0 := by
  obtain ⟨δ, hδ, C, χ, hC, hCU, hχ, hc, hs, hb⟩ := exists_cutoff hK hU hKU
  refine ⟨δ, hδ, C, χ, hC, hCU, hχ, hc, hs, ?_⟩
  intro φ hφ v h hh
  obtain ⟨hsub, he⟩ := hb φ hφ v h hh
  refine ⟨hsub, ?_⟩
  intro x hx
  have h := he x hx
  exact ⟨h.self_of_nhds, by rw [h.fderiv_eq]; simp⟩

end SteklovLean.PlaneDifferenceCutoff

/-- info: 'SteklovLean.PlaneDifferenceCutoff.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceCutoff.exists_cutoff

/-- info: 'SteklovLean.PlaneDifferenceCutoff.exists_flat_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceCutoff.exists_flat_cutoff
