module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual

@[expose] public section

noncomputable section
open Filter Set
open scoped Topology
namespace SteklovLean.HilbertWeakSubsequence

/-- A bounded sequence in a separable real Hilbert space has a subsequence
whose inner products against every fixed vector converge to one Hilbert
vector. The limit retains the same norm bound. -/
theorem exists_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) (C : ℝ) (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ g : E, ‖g‖ ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ v : E, Tendsto (fun n ↦ inner ℝ (u (φ n)) v) atTop (𝓝 (inner ℝ g v)) := by
  let l := fun n ↦ (InnerProductSpace.toDual ℝ E (u n)).toWeakDual
  have hl (n : ℕ) : l n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) C := by
    change (InnerProductSpace.toDual ℝ E (u n)).toWeakDual.toStrongDual ∈ Metric.closedBall 0 C
    simpa only [StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map] using hC n
  obtain ⟨L, hL, φ, hφ, ht⟩ := WeakDual.isSeqCompact_closedBall ℝ E (0 : StrongDual ℝ E) C hl
  let g := (InnerProductSpace.toDual ℝ E).symm L.toStrongDual
  have hg : ‖g‖ ≤ C := by
    have hh : ‖L.toStrongDual‖ ≤ C := by simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hL
    simpa only [g, LinearIsometryEquiv.norm_map] using hh
  refine ⟨g, hg, φ, hφ, ?_⟩
  intro v
  have he := ((WeakDual.eval_continuous v).tendsto L).comp ht
  change Tendsto (fun n ↦ inner ℝ (u (φ n)) v) atTop (𝓝 (L v)) at he
  simpa only [g, InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply] using he

end SteklovLean.HilbertWeakSubsequence

/-- info: 'SteklovLean.HilbertWeakSubsequence.exists_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HilbertWeakSubsequence.exists_limit
