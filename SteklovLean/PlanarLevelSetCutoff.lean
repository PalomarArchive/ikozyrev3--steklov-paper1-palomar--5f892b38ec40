module

public import SteklovLean.PlanarLevelSetPhase

@[expose] public section

/-! # A constructed cutoff across a general smooth level set

A quadratic penalty lowers the phase on the error annulus; positive-side
vanishing eliminates the remaining error. No interface straightening or
coefficient transport is required.
-/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology

namespace SteklovLean.PlanarLevelSetCutoff
open PlanarFluxReflection (Plane)
open PlanarCarlemanCutoffGeometry

/-- The error of the constructed bump lies below the penalized center phase. -/
theorem exists_cutoff {U : Set Plane} (hU : IsOpen U) (p : Plane) {r : ℝ} (hr : 0 < r)
    (hball : closedBall p (2 * r) ⊆ U) (f : Plane → ℝ) (hf : Continuous f) :
    ∃ χ : Plane → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ closedBall p (2 * r) ∧
      EqOn χ 1 (ball p r) ∧
      ∀ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (w : Plane → ℝ),
      (∀ x ∈ U, 0 < f x → w x = 0) →
      ∀ x, cutoffError A χ w x ≠ 0 → PlanarLevelSetPhase.phase f p x ≤ -(r ^ 2) := by
  let χ : ContDiffBump p := ⟨r, 2 * r, hr, by linarith⟩
  refine ⟨χ, χ.contDiff, ?_, ?_, ?_⟩
  · rw [χ.tsupport_eq]
  · intro x hx
    exact χ.one_of_mem_closedBall (ball_subset_closedBall hx)
  intro A w hw x hx
  have hxs : x ∈ tsupport χ := by
    by_contra h
    exact hx (cutoffError_eq_zero_off A χ w h)
  have hxU : x ∈ U := hball (by simpa only [χ.tsupport_eq] using hxs)
  have hnormal : f x ≤ 0 := by
    by_contra hn
    have hn' : 0 < f x := lt_of_not_ge hn
    have hg : w =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : Plane | 0 < f y} := isOpen_lt continuous_const hf
      filter_upwards [hU.mem_nhds hxU, hopen.mem_nhds hn'] with y hyU hyn
      exact hw y hyU hyn
    exact hx (cutoffError_eq_zero_of_zero_germ A χ hg)
  have hdist : r ≤ dist x p := by
    by_contra hd
    have hin : x ∈ ball p χ.rIn := lt_of_not_ge hd
    exact hx (cutoffError_eq_zero_of_const_germ A w (χ.eventuallyEq_one_of_mem_ball hin))
  exact PlanarLevelSetPhase.phase_le_on_annulus hr.le hdist hnormal

end SteklovLean.PlanarLevelSetCutoff

/-- info: 'SteklovLean.PlanarLevelSetCutoff.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarLevelSetCutoff.exists_cutoff
