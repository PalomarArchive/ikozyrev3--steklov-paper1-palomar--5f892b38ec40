module

public import SteklovLean.ConformalPhysicalNormalForm
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! A transverse normal phase flow preserves the old side locally.
Containment follows from positive radial velocity and continuity, not from
an assumed one-sided image condition. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace SteklovLean.NormalFlowOldSide
open ProductHalfPlaneC1Splice

theorem exists_old_side_rectangle {W : Set Plane} {β : Plane → Plane × Plane}
    (hW : IsOpen W) (h0 : ((0, 0) : Plane) ∈ W) (hβ : ContinuousOn β W)
    (hseam : ∀ θ : ℝ, (0, θ) ∈ W → (β (0, θ)).1 = (0, θ))
    (hvelocity : 0 < (β (0, 0)).2.1)
    (hder : ∀ p ∈ W, HasDerivAt (fun s => (β (s, p.2)).1.1) (β p).2.1 p.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (Ioo (-r) r ×ˢ Ioo (-r) r ⊆ W) ∧
      ∀ s ∈ Ioo (-r) r, ∀ θ ∈ Ioo (-r) r, s ≤ 0 →
        (β (s, θ)).1 ∈ Icc (-ε) 0 ×ˢ Icc (-ε) ε := by
  let Q : Set (Plane × Plane) := {q | 0 < q.2.1} ∩ Prod.fst ⁻¹' ball ((0, 0) : Plane) ε
  have hQ : IsOpen Q :=
    (isOpen_lt continuous_const continuous_snd.fst).inter (isOpen_ball.preimage continuous_fst)
  let V := W ∩ β ⁻¹' Q
  have hV : IsOpen V := hβ.isOpen_inter_preimage hW hQ
  have h0V : ((0, 0) : Plane) ∈ V := by
    refine ⟨h0, hvelocity, ?_⟩
    change (β (0, 0)).1 ∈ ball ((0, 0) : Plane) ε
    rw [hseam 0 h0]
    exact mem_ball_self hε
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0V)
  have hrect : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ V := by
    intro p hp
    apply hb
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, max_lt_iff]
    exact ⟨abs_lt.mpr hp.1, abs_lt.mpr hp.2⟩
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  refine ⟨r, hr, fun p hp => (hrect hp).1, ?_⟩
  intro s hs θ hθ hnonpos
  have hm : StrictMonoOn (fun u : ℝ => (β (u, θ)).1.1) (Ioo (-r) r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-r) r)
    · intro u hu
      exact (hder (u, θ) (hrect ⟨hu, hθ⟩).1).continuousAt.continuousWithinAt
    · intro u hu
      have hu' : u ∈ Ioo (-r) r := interior_subset hu
      rw [(hder (u, θ) (hrect ⟨hu', hθ⟩).1).deriv]
      exact (hrect ⟨hu', hθ⟩).2.1
  have hle := hm.monotoneOn hs hzero hnonpos
  have hseam0 := congrArg Prod.fst (hseam θ (hrect ⟨hzero, hθ⟩).1)
  have hsmall := (@hrect (s, θ) ⟨hs, hθ⟩).2.2
  change (β (s, θ)).1 ∈ ball ((0, 0) : Plane) ε at hsmall
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hsmall
  simp only [sub_zero, max_lt_iff, abs_lt] at hsmall
  dsimp only at hle hseam0
  exact ⟨⟨hsmall.1.1.le, by linarith⟩, ⟨hsmall.2.1.le, hsmall.2.2.le⟩⟩

end SteklovLean.NormalFlowOldSide

/-- info: 'SteklovLean.NormalFlowOldSide.exists_old_side_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalFlowOldSide.exists_old_side_rectangle

open Bundle Manifold Module
open scoped ContDiff Manifold
namespace SteklovLean.ConformalPhysicalOldSide
open ProductHalfPlaneC1Splice
open ConformalReflectedInitialNormal ConformalSmoothBoundaryInitialData FullChartBoundaryParameter
open FullChartAffineWeakJet ConformalSourceMetricExtension ConformalPhysicalBoundaryRectangle
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e



variable (z : E) (c : M)






/-- For the source-normal variation the transverse sign is derived from
the original conormal, rather than assumed as a new geometric condition. -/
theorem exists_source_old_side_rectangle
    (hz : z ∈ (extChartAt I c).target)
    {W : Set Plane} {β : Plane → Plane × Plane}
    (hW : IsOpen W) (h0 : ((0, 0) : Plane) ∈ W) (hβ : ContinuousOn β W)
    (hinit : ∀ θ : ℝ, (0, θ) ∈ W → β (0, θ) = initialPhase e z c θ)
    (htime : ∀ p ∈ W, HasDerivAt (fun s => (β (s, p.2)).1) (β p).2 p.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (Ioo (-r) r ×ˢ Ioo (-r) r ⊆ W) ∧
      ∀ s ∈ Ioo (-r) r, ∀ θ ∈ Ioo (-r) r, s ≤ 0 →
        (β (s, θ)).1 ∈ Icc (-ε) 0 ×ˢ Icc (-ε) ε := by
  have hv : 0 < (β (0, 0)).2.1 := by
    rw [hinit 0 h0]
    exact seamNormal_fst_pos e z c (zero_mem_parameterDomain e z c hz)
  apply NormalFlowOldSide.exists_old_side_rectangle hW h0 hβ _ hv
    (fun p hp => (htime p hp).fst) hε
  intro θ hθ
  rw [hinit θ hθ]
  rfl

/-- Negative normal time returns to the actual source chart target and
simultaneously remains in the original coefficient-agreement rectangle. -/
theorem exists_source_target_rectangle
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I))
    {W : Set Plane} {β : Plane → Plane × Plane}
    (hW : IsOpen W) (h0 : ((0, 0) : Plane) ∈ W) (hβ : ContinuousOn β W)
    (hinit : ∀ θ : ℝ, (0, θ) ∈ W → β (0, θ) = initialPhase e z c θ)
    (htime : ∀ p ∈ W, HasDerivAt (fun s => (β (s, p.2)).1) (β p).2 p.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (Ioo (-r) r ×ˢ Ioo (-r) r ⊆ W) ∧
      ∀ s ∈ Ioo (-r) r, ∀ θ ∈ Ioo (-r) r, s ≤ 0 →
        (β (s, θ)).1 ∈ Icc (-ε) 0 ×ˢ Icc (-ε) ε ∧
        reflectedPoint b z (β (s, θ)).1 ∈ (extChartAt I c).target := by
  obtain ⟨δ, hδ, htarget⟩ := exists_physical_rectangle e c hz hboundary
  obtain ⟨r, hr, hrect, hside⟩ := exists_source_old_side_rectangle e z c hz
    hW h0 hβ hinit htime (lt_min hε hδ)
  refine ⟨r, hr, hrect, ?_⟩
  intro s hs θ hθ hnonpos
  have hb := hside s hs θ hθ hnonpos
  have hmε : min ε δ ≤ ε := min_le_left _ _
  have hmδ : min ε δ ≤ δ := min_le_right _ _
  constructor
  · exact ⟨⟨by linarith [hb.1.1], hb.1.2⟩,
      ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
  · apply htarget
    exact ⟨⟨by linarith [hb.1.1], hb.1.2⟩,
      ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩

end SteklovLean.ConformalPhysicalOldSide

/-- info: 'SteklovLean.ConformalPhysicalOldSide.exists_source_old_side_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalOldSide.exists_source_old_side_rectangle

/-- info: 'SteklovLean.ConformalPhysicalOldSide.exists_source_target_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalOldSide.exists_source_target_rectangle
