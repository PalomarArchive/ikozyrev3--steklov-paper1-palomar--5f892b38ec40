module

public import SteklovLean.LocalL2WeakSubsequence
public import SteklovLean.PlaneDifferenceIntegration
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SteklovLean.PlaneDifferenceWeakSubsequence
open PlaneDifferenceIntegration

/-- Local L2 on an outer region suffices for a difference on an inner
region when both endpoints stay in the outer region. -/
theorem local_memLp {V C : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hC : MeasurableSet C)
    (hVC : V ⊆ C) (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 (volume.restrict C))
    (v : ℝ × ℝ) (h : ℝ) (hshift : ∀ x ∈ V, x+h•v ∈ C) :
    MemLp (quotient f v h) 2 (volume.restrict V) := by
  have hF := (memLp_indicator_iff_restrict hC.nullMeasurableSet).mpr hf
  apply ((PlaneDifferenceIntegration.memLp hF v h).restrict V).ae_eq
  apply ae_restrict_of_forall_mem hV
  intro x hx
  simp only [quotient, indicator_of_mem (hVC hx), indicator_of_mem (hshift x hx)]

/-- Construct positive nonzero steps tending to zero within a prescribed
pair displacement allowance, for an arbitrary fixed direction. -/
theorem steps (v : ℝ × ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n ∧ ‖s n•v‖ < δ) ∧ Tendsto s atTop (𝓝 0) := by
  let ε := δ/(2*(‖v‖+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he : ε*(2*(‖v‖+1)) = δ := div_mul_cancel₀ _ (by positivity)
  have hsmall : ε*‖v‖ < δ := by nlinarith [norm_nonneg v]
  let s := fun n : ℕ ↦ ε*(1/((n : ℝ)+1))
  refine ⟨s, ?_, ?_⟩
  · intro n
    have hs : 0 < s n := by dsimp [s]; positivity
    have hn : 1/((n : ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hb : s n ≤ ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hn hε.le
    refine ⟨hs, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg v)).trans_lt hsmall
  · simpa only [s, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε

/-- Uniformly bounded local differences have an actual weak L2 limit along
positive steps tending to zero. Only outer-local L2 is required. -/
theorem exists_limit {V C : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hC : MeasurableSet C)
    (hVC : V ⊆ C) (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 (volume.restrict C))
    (v : ℝ × ℝ) (δ B : ℝ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hshift : ∀ h : ℝ, 0 < h → ‖h•v‖ < δ → ∀ x ∈ V, x+h•v ∈ C)
    (hb : ∀ h : ℝ, 0 < h → ‖h•v‖ < δ → (∫ x in V, (quotient f v h x)^2) ≤ B) :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n ∧ ‖s n•v‖ < δ) ∧ Tendsto s atTop (𝓝 0) ∧
      ∃ g : ℝ × ℝ → ℝ, MemLp g 2 (volume.restrict V) ∧ (∫ x in V, (g x)^2) ≤ B ∧
        ∀ φ : ℝ × ℝ → ℝ, MemLp φ 2 (volume.restrict V) →
          Tendsto (fun n ↦ ∫ x in V, quotient f v (s n) x*φ x) atTop
            (𝓝 (∫ x in V, g x*φ x)) := by
  obtain ⟨s, hs, ht⟩ := steps v δ hδ
  obtain ⟨g, hg, hgB, σ, hσ, hw⟩ := LocalL2WeakSubsequence.on_region V
    (fun n ↦ quotient f v (s n))
    (fun n ↦ local_memLp hV hC hVC f hf v (s n) (hshift (s n) (hs n).1 (hs n).2))
    B hB (fun n ↦ hb (s n) (hs n).1 (hs n).2)
  exact ⟨s ∘ σ, fun n ↦ hs (σ n), ht.comp hσ.tendsto_atTop, g, hg, hgB, hw⟩

end SteklovLean.PlaneDifferenceWeakSubsequence

/-- info: 'SteklovLean.PlaneDifferenceWeakSubsequence.local_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceWeakSubsequence.local_memLp

/-- info: 'SteklovLean.PlaneDifferenceWeakSubsequence.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceWeakSubsequence.steps

/-- info: 'SteklovLean.PlaneDifferenceWeakSubsequence.exists_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceWeakSubsequence.exists_limit
