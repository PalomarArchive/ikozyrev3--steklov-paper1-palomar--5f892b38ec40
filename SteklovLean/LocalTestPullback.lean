module

public import SteklovLean.ChartOverlap

@[expose] public section

/-! # Compact tests under a genuine local change of coordinates

Composition is extended by zero outside the source. A compact target support
contained in the target has compact inverse image inside the source, so this
extension is globally differentiable to the same order as the local map.
-/

noncomputable section
open Set Function Filter
open scoped ContDiff Topology
namespace SteklovLean.LocalTestPullback

variable {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F]
  (e : OpenPartialHomeomorph E F) (φ : F → ℝ)

/-- The actual test on the original whole vector space. -/
def pullback : E → ℝ := e.source.indicator (φ ∘ e)

/-- On the source, the extension reads the actual composition. -/
theorem pullback_apply {x : E} (hx : x ∈ e.source) : pullback e φ x = φ (e x) := by
  simp only [pullback, indicator_of_mem hx, comp_apply]

/-- Outside the source, the test is zero regardless of the total map's values. -/
theorem pullback_eq_zero {x : E} (hx : x ∉ e.source) : pullback e φ x = 0 := by
  simp only [pullback, indicator_of_notMem hx]

/-- The topological support lies in the genuine compact inverse image. -/
theorem tsupport_subset_image (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ e.target) :
    tsupport (pullback e φ) ⊆ e.symm '' tsupport φ := by
  have hK : IsCompact (e.symm '' tsupport φ) :=
    hc.image_of_continuousOn (e.continuousOn_symm.mono hU)
  apply closure_minimal ?_ hK.isClosed
  intro x hx
  have hxs : x ∈ e.source := by
    by_contra hn
    exact hx (pullback_eq_zero e φ hn)
  refine ⟨e x, subset_tsupport φ ?_, e.left_inv hxs⟩
  simpa only [mem_support, pullback_apply e φ hxs] using hx

/-- Compact support survives the nonlinear local change. -/
theorem hasCompactSupport (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ e.target) :
    HasCompactSupport (pullback e φ) :=
  (hc.image_of_continuousOn (e.continuousOn_symm.mono hU)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_subset_image e φ hc hU)

/-- The entire topological support stays inside the open source. -/
theorem tsupport_subset_source (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ e.target) :
    tsupport (pullback e φ) ⊆ e.source := by
  rintro x hx
  obtain ⟨y, hy, rfl⟩ := tsupport_subset_image e φ hc hU hx
  exact e.map_target (hU hy)

/-- The composition reading holds on a neighborhood of each source point. -/
theorem eventuallyEq_comp {x : E} (hx : x ∈ e.source) :
    pullback e φ =ᶠ[𝓝 x] φ ∘ e := by
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact pullback_apply e φ hy

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Global Cn regularity of the zero-extended test follows from local Cn
regularity of the map and compact containment of the actual target support. -/
theorem contDiff {n : WithTop ℕ∞} (he : ContDiffOn ℝ n e e.source)
    (hφ : ContDiff ℝ n φ) (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ e.target) :
    ContDiff ℝ n (pullback e φ) := by
  apply SteklovLean.contDiff_of_contDiffOn_of_tsupport_subset e.open_source ?_
    (tsupport_subset_source e φ hc hU)
  intro x hx
  exact ((hφ.contDiffAt.comp x (he.contDiffAt (e.open_source.mem_nhds hx))).congr_of_eventuallyEq
    (eventuallyEq_comp e φ hx)).contDiffWithinAt

/-- The derivative of the global test on the source is the true chain rule. -/
theorem fderiv_on_source (he : DifferentiableOn ℝ e e.source)
    (hφ : Differentiable ℝ φ) {x : E} (hx : x ∈ e.source) :
    fderiv ℝ (pullback e φ) x = (fderiv ℝ φ (e x)).comp (fderiv ℝ e x) := by
  exact (((hφ (e x)).hasFDerivAt.comp x
    ((he x hx).differentiableAt (e.open_source.mem_nhds hx)).hasFDerivAt).congr_of_eventuallyEq
      (eventuallyEq_comp e φ hx)).fderiv

end SteklovLean.LocalTestPullback

/-- info: 'SteklovLean.LocalTestPullback.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalTestPullback.pullback

/-- info: 'SteklovLean.LocalTestPullback.pullback_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalTestPullback.pullback_apply

/-- info: 'SteklovLean.LocalTestPullback.pullback_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalTestPullback.pullback_eq_zero

/-- info: 'SteklovLean.LocalTestPullback.tsupport_subset_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalTestPullback.tsupport_subset_image

/-- info: 'SteklovLean.LocalTestPullback.hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalTestPullback.hasCompactSupport

/-- info: 'SteklovLean.LocalTestPullback.tsupport_subset_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalTestPullback.tsupport_subset_source

/-- info: 'SteklovLean.LocalTestPullback.eventuallyEq_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalTestPullback.eventuallyEq_comp

/-- info: 'SteklovLean.LocalTestPullback.contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalTestPullback.contDiff

/-- info: 'SteklovLean.LocalTestPullback.fderiv_on_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalTestPullback.fderiv_on_source
