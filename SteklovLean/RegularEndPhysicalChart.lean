module

public import SteklovLean.RegularEndCartesianParametrization
public import SteklovLean.RegularEndGlobalConformalChart

@[expose] public section

/-! # The genuine physical chart of an original regular end

The chart has the original surface as source carrier. Its forward map is the
literal frameBase and its inverse is the actual Cartesian parametrization.
Composition with an exterior chart preserves these physical readings.
-/
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SteklovLean.RegularEndPhysicalChart
open ImmersionCoordinates RegularEndCompactCore RegularEndSmoothParametrization
open RegularEndClosedTail RegularEndTangentFrame RegularEndCartesianParametrization

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

theorem frameBase_mem (D : ExteriorRegularGraphEnd F) {p : M} (hp : p ∈ D.endSet) :
    D.R < ‖frameBase D p‖ ∧ 1 < ‖frameBase D p‖ := by
  let x := D.chart.symm ⟨p, hp⟩
  have hx : (D.chart x : M) = p := by simp [x]
  rw [← hx, frameBase_chart]
  exact x.2

/-- The original physical chart with literal forward and inverse functions. -/
def physicalChart (D : ExteriorRegularGraphEnd F) :
    OpenPartialHomeomorph M (WithLp 2 (ℝ × ℝ)) where
  toFun := frameBase D
  invFun := cartesianParam D
  source := D.endSet
  target := {x | D.R < ‖x‖ ∧ 1 < ‖x‖}
  map_source' := fun _ hp ↦ frameBase_mem D hp
  map_target' := by
    intro x hx
    rw [cartesianParam_chart D ⟨x, hx⟩]
    exact (D.chart ⟨x, hx⟩).2
  left_inv' := by
    intro p hp
    let x := D.chart.symm ⟨p, hp⟩
    have hx : (D.chart x : M) = p := by simp [x]
    rw [← hx, frameBase_chart, cartesianParam_chart]
  right_inv' := by
    intro x hx
    rw [cartesianParam_chart D ⟨x, hx⟩, frameBase_chart]
  open_source := D.endSet_open
  open_target := isOpen_positiveExteriorBase_set D.R
  continuousOn_toFun := (contMDiff_frameBase D).continuous.continuousOn
  continuousOn_invFun := (contMDiffOn_cartesianParam D).continuousOn

/-- The physical chart and its actual inverse are C2 on their full domains. -/
theorem contMDiff_physicalChart (D : ExteriorRegularGraphEnd F) :
    ContMDiffOn I 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2 (physicalChart D) (physicalChart D).source ∧
      ContMDiffOn 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I 2 (physicalChart D).symm (physicalChart D).target :=
  ⟨(contMDiff_frameBase D).contMDiffOn, contMDiffOn_cartesianParam D⟩

/-- Composing with an actual exterior chart gives exactly the physical end
restricted by that chart's original source, and exactly its full target. -/
theorem exterior_chart (D : ExteriorRegularGraphEnd F)
    (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (hs : e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖})
    (he : ContDiffOn ℝ 2 e e.source) (hi : ContDiffOn ℝ 2 e.symm e.target) :
    let c := (physicalChart D).trans e
    (∀ p, c p = e (frameBase D p)) ∧
    (∀ x, c.symm x = cartesianParam D (e.symm x)) ∧
    c.source = D.endSet ∩ (frameBase D) ⁻¹' e.source ∧ c.target = e.target ∧
    ContMDiffOn I 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2 c c.source ∧
    ContMDiffOn 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I 2 c.symm c.target := by
  dsimp only
  let c := (physicalChart D).trans e
  have ht : c.target = e.target := by
    ext x
    change x ∈ e.target ∧ e.symm x ∈ (physicalChart D).target ↔ x ∈ e.target
    exact ⟨And.left, fun hx ↦ ⟨hx, hs (e.map_target hx)⟩⟩
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, ht, ?_, ?_⟩
  · exact he.contMDiffOn.comp ((contMDiff_frameBase D).contMDiffOn) (fun _ hp ↦ hp.2)
  · rw [ht]
    exact (contMDiffOn_cartesianParam D).comp hi.contMDiffOn (fun _ hx ↦ hs (e.map_target hx))

end SteklovLean.RegularEndPhysicalChart

/-- info: 'SteklovLean.RegularEndPhysicalChart.physicalChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalChart.physicalChart

/-- info: 'SteklovLean.RegularEndPhysicalChart.contMDiff_physicalChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalChart.contMDiff_physicalChart

/-- info: 'SteklovLean.RegularEndPhysicalChart.exterior_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalChart.exterior_chart
