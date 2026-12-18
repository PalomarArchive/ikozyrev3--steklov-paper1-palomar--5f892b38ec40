module

public import SteklovLean.FullChartBoundaryTransition

@[expose] public section

/-!
# Quantitative bounds for genuine physical boundary transitions

Compact subsets of the actual overlap have two-sided Lipschitz control,
positive lower and finite upper Jacobian bounds, and Lipschitz first
derivatives. All bounds are derived from the genuine smooth chart changes
and their proved inverse identities, before any Sobolev input is chosen.
-/

noncomputable section

open Manifold Set Filter Function
open scoped ContDiff Manifold Topology NNReal

namespace SteklovLean.FullChartBoundaryTransitionBounds

open FullChartBoundaryTransition

private theorem lipschitz_on_compact_of_contDiffAt {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → ℝ} (hf : ∀ t ∈ K, ContDiffAt ℝ 1 f t) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro t ht
  obtain ⟨L, S, hS, hL⟩ := (hf t ht).exists_lipschitzOnWith
  exact ⟨L, S, mem_nhdsWithin_of_mem_nhds hS, hL⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

include hz in
/-- The actual transition is uniformly Lipschitz on every compact overlap subset. -/
theorem exists_lipschitz_on_compact {K : Set ℝ} (hK : IsCompact K)
    (hKU : K ⊆ overlap e z c d) :
    ∃ L : ℝ≥0, LipschitzOnWith L (transition e z w c d) K :=
  lipschitz_on_compact_of_contDiffAt hK
    (fun _ ht ↦ (contDiffAt_transition e z w c d hz (hKU ht)).of_le (by simp))

include hz in
theorem isCompact_transition_image {K : Set ℝ} (hK : IsCompact K)
    (hKU : K ⊆ overlap e z c d) :
    IsCompact (transition e z w c d '' K) :=
  hK.image_of_continuousOn
    (fun _ ht ↦ (contDiffAt_transition e z w c d hz (hKU ht)).continuousAt.continuousWithinAt)

include hz hw in
/-- Both the map and its actual inverse have uniform compact Lipschitz
bounds, yielding the two-sided distance control needed for fractional kernels. -/
theorem exists_bilipschitz_on_compact {K : Set ℝ} (hK : IsCompact K)
    (hKU : K ⊆ overlap e z c d) :
    ∃ L R : ℝ≥0, 0 < L ∧ 0 < R ∧
      LipschitzOnWith L (transition e z w c d) K ∧
      LipschitzOnWith R (transition e w z d c) (transition e z w c d '' K) ∧
      ∀ s ∈ K, ∀ t ∈ K, dist s t ≤ R * dist (transition e z w c d s) (transition e z w c d t) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_on_compact e z w c d hz hK hKU
  obtain ⟨R, hR⟩ := exists_lipschitz_on_compact e w z d c hw
    (isCompact_transition_image e z w c d hz hK hKU)
    (by rintro _ ⟨t, ht, rfl⟩; exact transition_mem_overlap e z w c d hz hw (hKU ht))
  have hL' := hL.weaken (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0) ≤ 1))
  have hR' := hR.weaken (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0) ≤ 1))
  refine ⟨L + 1, R + 1, by positivity, by positivity, hL', hR', ?_⟩
  intro s hs t ht
  have H := hR'.dist_le_mul _ (mem_image_of_mem _ hs) _ (mem_image_of_mem _ ht)
  simpa only [transition_inverse e z w c d hz hw (hKU hs),
    transition_inverse e z w c d hz hw (hKU ht)] using H

include hz in
/-- The first derivative of the actual parameter change is itself C¹. -/
theorem contDiffAt_deriv_transition {t : ℝ} (ht : t ∈ overlap e z c d) :
    ContDiffAt ℝ 1 (deriv (transition e z w c d)) t :=
  (contDiffAt_transition e z w c d hz ht).derivWithin (by simp)

include hz in
/-- Compact control of the derivative is derived from the smooth geometric
transition, for the later H³/² chain rule. -/
theorem exists_lipschitz_deriv_on_compact {K : Set ℝ} (hK : IsCompact K)
    (hKU : K ⊆ overlap e z c d) :
    ∃ L : ℝ≥0, LipschitzOnWith L (deriv (transition e z w c d)) K :=
  lipschitz_on_compact_of_contDiffAt hK
    (fun _ ht ↦ contDiffAt_deriv_transition e z w c d hz (hKU ht))

include hz hw in
/-- Compact geometry supplies positive lower and finite upper absolute
Jacobian bounds. Nonvanishing follows from the proved reverse chart derivative. -/
theorem exists_jacobian_bounds {K : Set ℝ} (hK : IsCompact K)
    (hKU : K ⊆ overlap e z c d) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ t ∈ K,
      a ≤ |deriv (transition e z w c d) t| ∧ |deriv (transition e z w c d) t| ≤ B := by
  have hcont : ContinuousOn (fun t ↦ |deriv (transition e z w c d) t|) K :=
    fun _ ht ↦ ((contDiffAt_deriv_transition e z w c d hz (hKU ht)).continuousAt.abs).continuousWithinAt
  obtain ⟨a, ha, hlower⟩ := hK.exists_forall_le' hcont
    (fun t ht ↦ abs_pos.mpr (deriv_transition_ne_zero e z w c d hz hw (hKU ht)))
  obtain ⟨B, hB, hupper⟩ := (hK.image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  refine ⟨a, B, ha, hB, fun t ht ↦ ⟨hlower t ht, ?_⟩⟩
  simpa only [Real.norm_eq_abs, abs_abs] using hupper _ (mem_image_of_mem _ ht)

end SteklovLean.FullChartBoundaryTransitionBounds

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryTransitionBounds.exists_lipschitz_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionBounds.exists_lipschitz_on_compact

/-- info: 'SteklovLean.FullChartBoundaryTransitionBounds.isCompact_transition_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionBounds.isCompact_transition_image

/-- info: 'SteklovLean.FullChartBoundaryTransitionBounds.exists_bilipschitz_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionBounds.exists_bilipschitz_on_compact

/-- info: 'SteklovLean.FullChartBoundaryTransitionBounds.contDiffAt_deriv_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionBounds.contDiffAt_deriv_transition

/-- info: 'SteklovLean.FullChartBoundaryTransitionBounds.exists_lipschitz_deriv_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionBounds.exists_lipschitz_deriv_on_compact

/-- info: 'SteklovLean.FullChartBoundaryTransitionBounds.exists_jacobian_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionBounds.exists_jacobian_bounds

end AxiomCheck
