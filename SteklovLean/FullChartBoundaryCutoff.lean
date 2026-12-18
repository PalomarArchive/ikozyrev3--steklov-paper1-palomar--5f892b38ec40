module

public import SteklovLean.FullChartWeakRestriction
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-!
# Ambient cutoffs which preserve physical boundary values

A cutoff near a boundary point is smooth in the ambient model space. Its
support is allowed to cross the boundary. Only its intersection with the closed
model range must lie in the full chart buffer; its intersection with the open
model interior lies in the buffer's interior. Thus the cutoff can equal one near
the boundary point without imposing a zero boundary condition.
-/

noncomputable section

open Manifold Set Filter Metric Function
open scoped Manifold Topology ContDiff

namespace SteklovLean.FullChartBoundaryCutoff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- Every point of a full chart target has a compact relative ball buffer
inside that target, including physical boundary points. -/
theorem exists_relative_closedBall_subset (c : M) {z : E}
    (hz : z ∈ (extChartAt I c).target) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ∩ range I ⊆ (extChartAt I c).target := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (extChartAt_target_mem_nhdsWithin_of_mem hz)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  exact (inter_subset_inter_left _ (closedBall_subset_ball (half_lt_self hε))).trans hball

/-- A cutoff and its compact relative buffer are constructed from a full
chart point alone. No assumption excludes the physical boundary. -/
theorem exists_boundary_cutoff (c : M) {z : E}
    (hz : z ∈ (extChartAt I c).target) :
    ∃ (K : Set E) (χ : E → ℝ), IsCompact K ∧
      K ⊆ (extChartAt I c).target ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      χ =ᶠ[𝓝 z] 1 ∧ tsupport χ ∩ range I ⊆ K ∧
      tsupport χ ∩ interior (range I) ⊆ interior K := by
  obtain ⟨r, hr, hbuffer⟩ := exists_relative_closedBall_subset I c hz
  let χ : ContDiffBump z :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  refine ⟨closedBall z r ∩ range I, χ,
    (isCompact_closedBall z r).inter_right I.isClosed_range, hbuffer,
    χ.contDiff, χ.hasCompactSupport, χ.eventuallyEq_one, ?_, ?_⟩
  · rw [χ.tsupport_eq]
    exact inter_subset_inter_left _ (closedBall_subset_closedBall (by dsimp [χ]; linarith))
  · intro x hx
    rw [interior_inter]
    refine ⟨?_, hx.2⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply closedBall_mem_nhds_of_mem
    have hxball : x ∈ closedBall z (r / 2) := by
      simpa only [χ.tsupport_eq] using hx.1
    exact (closedBall_subset_ball (half_lt_self hr)) hxball

/-- The boundary cutoff can be chosen inside any prescribed relative neighborhood of its center.
This is the form needed to freeze continuous geometric coefficients on the whole compact buffer. -/
theorem exists_boundary_cutoff_subset (c : M) {z : E}
    (hz : z ∈ (extChartAt I c).target) {U : Set E} (hU : U ∈ 𝓝[range I] z) :
    ∃ (K : Set E) (χ : E → ℝ), IsCompact K ∧
      K ⊆ (extChartAt I c).target ∧ K ⊆ U ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      χ =ᶠ[𝓝 z] 1 ∧ tsupport χ ∩ range I ⊆ K ∧
      tsupport χ ∩ interior (range I) ⊆ interior K := by
  have htarget : (extChartAt I c).target ∈ 𝓝[range I] z :=
    extChartAt_target_mem_nhdsWithin_of_mem hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem htarget hU)
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hbuffer : closedBall z r ∩ range I ⊆ (extChartAt I c).target ∩ U :=
    (inter_subset_inter_left _ (closedBall_subset_ball (half_lt_self hε))).trans hball
  let χ : ContDiffBump z :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  refine ⟨closedBall z r ∩ range I, χ,
    (isCompact_closedBall z r).inter_right I.isClosed_range, hbuffer.trans inter_subset_left,
    hbuffer.trans inter_subset_right, χ.contDiff, χ.hasCompactSupport, χ.eventuallyEq_one, ?_, ?_⟩
  · rw [χ.tsupport_eq]
    exact inter_subset_inter_left _ (closedBall_subset_closedBall (by dsimp [χ]; linarith))
  · intro x hx
    rw [interior_inter]
    refine ⟨?_, hx.2⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply closedBall_mem_nhds_of_mem
    have hxball : x ∈ closedBall z (r / 2) := by
      simpa only [χ.tsupport_eq] using hx.1
    exact (closedBall_subset_ball (half_lt_self hr)) hxball

/-- The same subordinate boundary cutoff with its actual `[0,1]` range
retained.  The older interface predates estimates that use convex
interpolation with a frozen coefficient and therefore did not expose this
property of `ContDiffBump`. -/
theorem exists_boundary_cutoff_subset_bounded (c : M) {z : E}
    (hz : z ∈ (extChartAt I c).target) {U : Set E} (hU : U ∈ 𝓝[range I] z) :
    ∃ (K : Set E) (χ : E → ℝ), IsCompact K ∧
      K ⊆ (extChartAt I c).target ∧ K ⊆ U ∧ ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      χ =ᶠ[𝓝 z] 1 ∧ tsupport χ ∩ range I ⊆ K ∧
      tsupport χ ∩ interior (range I) ⊆ interior K := by
  have htarget : (extChartAt I c).target ∈ 𝓝[range I] z :=
    extChartAt_target_mem_nhdsWithin_of_mem hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem htarget hU)
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hbuffer : closedBall z r ∩ range I ⊆ (extChartAt I c).target ∩ U :=
    (inter_subset_inter_left _ (closedBall_subset_ball (half_lt_self hε))).trans hball
  let χ : ContDiffBump z :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  refine ⟨closedBall z r ∩ range I, χ,
    (isCompact_closedBall z r).inter_right I.isClosed_range,
    hbuffer.trans inter_subset_left, hbuffer.trans inter_subset_right,
    χ.contDiff, χ.hasCompactSupport, (fun x ↦ ⟨χ.nonneg, χ.le_one⟩),
    χ.eventuallyEq_one, ?_, ?_⟩
  · rw [χ.tsupport_eq]
    exact inter_subset_inter_left _
      (closedBall_subset_closedBall (by dsimp [χ]; linarith))
  · intro x hx
    rw [interior_inter]
    refine ⟨?_, hx.2⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply closedBall_mem_nhds_of_mem
    have hxball : x ∈ closedBall z (r / 2) := by
      simpa only [χ.tsupport_eq] using hx.1
    exact (closedBall_subset_ball (half_lt_self hr)) hxball

/-- info: 'SteklovLean.FullChartBoundaryCutoff.exists_relative_closedBall_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_relative_closedBall_subset

/-- info: 'SteklovLean.FullChartBoundaryCutoff.exists_boundary_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_cutoff

/-- info: 'SteklovLean.FullChartBoundaryCutoff.exists_boundary_cutoff_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_cutoff_subset

/-- info: 'SteklovLean.FullChartBoundaryCutoff.exists_boundary_cutoff_subset_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_cutoff_subset_bounded

end SteklovLean.FullChartBoundaryCutoff
