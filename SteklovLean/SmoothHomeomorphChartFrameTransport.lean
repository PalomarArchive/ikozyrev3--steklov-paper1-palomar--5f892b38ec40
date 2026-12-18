module

public import SteklovLean.SmoothHomeomorphTransport
public import SteklovLean.RiemannianVolume

@[expose] public section

/-! # Tangent chart frames for an explicitly transported smooth atlas

Both spaces retain their given topologies. The coordinate transitions and
their actual derivatives agree globally as functions, including junk values.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Manifold Function
open scoped Manifold ContDiff Topology
namespace SteklovLean.SmoothHomeomorphChartFrameTransport
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M]
  (h : M ≃ₜ N) (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

theorem tangentCoordChange_eq (x y z : M) :
    letI : ChartedSpace H N := SmoothHomeomorphTransport.chartedSpace h
    letI : IsManifold I ∞ N := SmoothHomeomorphTransport.isManifold h I ∞
    tangentCoordChange I (h x) (h y) (h z) = tangentCoordChange I x y z := by
  letI : ChartedSpace H N := SmoothHomeomorphTransport.chartedSpace h
  letI : IsManifold I ∞ N := SmoothHomeomorphTransport.isManifold h I ∞
  have hc : (extChartAt I (h y)) ∘ (extChartAt I (h x)).symm =
      (extChartAt I y) ∘ (extChartAt I x).symm := by
    funext v
    simp only [Function.comp_def, SmoothHomeomorphTransport.extChartAt_symm_apply,
      SmoothHomeomorphTransport.extChartAt_apply, h.symm_apply_apply]
  rw [tangentCoordChange_def, tangentCoordChange_def, hc,
    SmoothHomeomorphTransport.extChartAt_apply, h.symm_apply_apply]

/-- Full chart-frame equality in the unchanged preferred tangent coordinates. -/
theorem chartFrame_eq (x z : M) :
    letI : ChartedSpace H N := SmoothHomeomorphTransport.chartedSpace h
    letI : IsManifold I ∞ N := SmoothHomeomorphTransport.isManifold h I ∞
    chartFrame I (h x) (h z) = chartFrame I x z := by
  letI : ChartedSpace H N := SmoothHomeomorphTransport.chartedSpace h
  letI : IsManifold I ∞ N := SmoothHomeomorphTransport.isManifold h I ∞
  exact tangentCoordChange_eq h I x z z

end SteklovLean.SmoothHomeomorphChartFrameTransport

/-- info: 'SteklovLean.SmoothHomeomorphChartFrameTransport.tangentCoordChange_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphChartFrameTransport.tangentCoordChange_eq

/-- info: 'SteklovLean.SmoothHomeomorphChartFrameTransport.chartFrame_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphChartFrameTransport.chartFrame_eq
