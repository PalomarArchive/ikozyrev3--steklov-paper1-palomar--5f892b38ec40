module

public import SteklovLean.FixedHessianGreenPatch
public import SteklovLean.OriginalRobinFixedH2Regularity
public import SteklovLean.HalfSpaceEnergyCutoff

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology

namespace SteklovLean.FixedHessianZeroTraceGreenPatch

open HalfSpaceW22Extension HalfSpaceW22SeamClosure

/-- A cutoff and its unit region may be fixed before the local `H²` fields.
Every later zero-trace fixed-Hessian packet on the surrounding ball then
uses literally that cutoff in its Green data. -/
theorem green_of_fixed_cutoff {v : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {z : CoordinatePlane} {s : ℝ}
    (hH2 : OriginalCenteredFixedHessian.OnBall v J z s)
    (htrace : OriginalRobinFixedH2Regularity.FirstTraceOn
      v (fun _ ↦ 0) z s)
    (χ : CoordinatePlane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball z s)
    (O : Set CoordinatePlane) (hO : IsOpen O)
    (hOs : O ⊆ Metric.ball z s) (hone : ∀ x ∈ O, χ x = 1) :
    FixedHessianGreenPatch.Green v J (fun _ ↦ 0) χ O := by
  obtain ⟨V, A, S, hread, hzero⟩ := htrace
  exact FixedHessianGreenPatch.of_hessian hH2 S hread hzero
    χ hχ hχc hχs O hO hOs hone

/-- A local fixed-Hessian packet with zero first-order trace produces compact
Green data whose value trace vanishes on a nonempty boundary neighbourhood. -/
theorem exists_green {v : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {z : CoordinatePlane} {s : ℝ}
    (hs : 0 < s) (hH2 : OriginalCenteredFixedHessian.OnBall v J z s)
    (htrace : OriginalRobinFixedH2Regularity.FirstTraceOn v (fun _ ↦ 0) z s) :
    ∃ (χ : CoordinatePlane → ℝ) (O : Set CoordinatePlane),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball z s ∧ IsOpen O ∧ z ∈ O ∧
      O ⊆ Metric.ball z s ∧ (∀ x ∈ O, χ x = 1) ∧
      FixedHessianGreenPatch.Green v J (fun _ ↦ 0) χ O := by
  classical
  obtain ⟨χ, _D, hχ, hχc, hχs, hχone, _hχrange, _hD, _hd⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff
      (isCompact_singleton (x := z)) Metric.isOpen_ball
      (singleton_subset_iff.mpr (Metric.mem_ball_self hs))
  let O := interior {x | χ x = 1} ∩ Metric.ball z s
  have hO : IsOpen O := isOpen_interior.inter Metric.isOpen_ball
  have hOs : O ⊆ Metric.ball z s := inter_subset_right
  have hzO : z ∈ O := ⟨mem_interior_iff_mem_nhds.mpr
    (hχone z (mem_singleton z)), Metric.mem_ball_self hs⟩
  have hone (x : CoordinatePlane) (hx : x ∈ O) : χ x = 1 := by
    have hxset : x ∈ {y : CoordinatePlane | χ y = 1} := interior_subset hx.1
    exact hxset
  obtain ⟨V, A, S, hread, hzero⟩ := htrace
  have hgreen := FixedHessianGreenPatch.of_hessian hH2 S hread hzero
    χ hχ hχc hχs O hO hOs hone
  exact ⟨χ, O, hχ, hχc, hχs, hO, hzO, hOs, hone, hgreen⟩

end SteklovLean.FixedHessianZeroTraceGreenPatch

/-- info: 'SteklovLean.FixedHessianZeroTraceGreenPatch.exists_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FixedHessianZeroTraceGreenPatch.exists_green

/-- info: 'SteklovLean.FixedHessianZeroTraceGreenPatch.green_of_fixed_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FixedHessianZeroTraceGreenPatch.green_of_fixed_cutoff
