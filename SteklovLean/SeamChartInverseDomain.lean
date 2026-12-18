module

public import SteklovLean.PhysicalCapSeamOpenChart

@[expose] public section

/-! Fit an actual two-sided chart to the original smooth collar inverse domain. -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.SeamChartInverseDomain
abbrev Plane := ℝ × ℝ

/-- Shrinking keeps a genuine two-sided neighborhood, the same forward map and
inverse, while placing its entire closed old half in both proved domains. -/
theorem exists_fitted_chart {Z : Type*} [TopologicalSpace Z]
    (e : OpenPartialHomeomorph Plane Z) (s k ρ δ : ℝ)
    (hs : (0,s) ∈ e.source) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ f : OpenPartialHomeomorph Plane Z,
      (0,s) ∈ f.source ∧ f.source ⊆ e.source ∧
      (∀ q, f q = e q) ∧ (∀ z, f.symm z = e.symm z) ∧
      ∀ q ∈ f.source, q.1 ≤ 0 →
        q ∈ (Ioc (-ρ) 0 ×ˢ (univ : Set ℝ)) ∧
        (q.1,k*q.2) ∈ Ioc (-δ) 0 ×ˢ Ioo (k*s-δ) (k*s+δ) := by
  let W : Set Plane := Ioo (-min ρ δ) (min ρ δ) ×ˢ
    ((fun θ : ℝ => k*θ) ⁻¹' Ioo (k*s-δ) (k*s+δ))
  have hW : IsOpen W := isOpen_Ioo.prod
    (isOpen_Ioo.preimage (continuous_const.mul continuous_id))
  refine ⟨e.restrOpen W hW, ?_, fun _ h => h.1, fun _ => rfl, fun _ => rfl, ?_⟩
  · refine ⟨hs, ?_⟩
    exact ⟨⟨by exact neg_lt_zero.mpr (lt_min hρ hδ), lt_min hρ hδ⟩, ⟨by linarith, by linarith⟩⟩
  · intro q hq ht
    have htime := hq.2.1.1
    refine ⟨⟨⟨?_, ht⟩, mem_univ _⟩, ⟨⟨?_, ht⟩, hq.2.2⟩⟩
    · linarith [min_le_left ρ δ]
    · linarith [min_le_right ρ δ]

end SteklovLean.SeamChartInverseDomain

/-- info: 'SteklovLean.SeamChartInverseDomain.exists_fitted_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SeamChartInverseDomain.exists_fitted_chart
