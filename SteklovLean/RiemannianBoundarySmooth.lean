module

public import SteklovLean.RiemannianBoundaryAtlas

@[expose] public section
/-! # Smooth structure on the actual boundary and its actual components

The real boundary atlas has smooth physical chart changes. Its inclusion
into the original surface is smooth. Actual connected components are
compact connected open submanifolds when the original boundary is compact.
No circle classification or arclength parametrization is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Manifold Set Filter Function IsManifold
open scoped ContDiff Topology
namespace SteklovLean.RiemannianBoundarySmooth
open RiemannianBoundaryAtlas FullChartBoundaryParameter FullChartBoundaryTransition
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Genuine boundary chart changes are infinity smooth on their actual source. -/
theorem smooth_transition (c d : (I).boundary M) :
    ContDiffOn ℝ ∞ ((chart e c).symm.trans (chart e d))
      ((chart e c).symm.trans (chart e d)).source := by
  apply ContDiffOn.congr
    (f := transition e (centre e c) (centre e d) (c : M) (d : M))
  · intro t ht
    have hc : t ∈ parameterDomain e (centre e c) (c : M) := ht.1
    have hd : physicalPoint e (centre e c) (c : M) t ∈
        (chartAt (EuclideanHalfSpace 2) (d : M)).source := by
      have h := ht.2
      change ((chart e c).symm t : M) ∈ (chartAt (EuclideanHalfSpace 2) (d : M)).source at h
      have hi : ((chart e c).symm t : M)=physicalPoint e (centre e c) (c : M) t :=
        inverse_coe e c hc
      rwa [hi] at h
    exact (contDiffAt_transition e (centre e c) (centre e d) (c : M) (d : M)
      (centre_mem_frontier e c) ⟨hc,hd⟩).contDiffWithinAt
  · intro t ht
    change boundaryCoordinate e (centre e d) (d : M) ((chart e c).symm t : M) = _
    have hi : ((chart e c).symm t : M)=physicalPoint e (centre e c) (c : M) t :=
      inverse_coe e c ht.1
    rw [hi]
    rfl

/-- The constructed real atlas makes the original boundary a smooth one-dimensional manifold. -/
theorem smooth_boundary :
    let : ChartedSpace ℝ ((I).boundary M) := RiemannianBoundaryAtlas.chartedSpace e
    IsManifold (modelWithCornersSelf ℝ ℝ) ∞ ((I).boundary M) := by
  let : ChartedSpace ℝ ((I).boundary M) := RiemannianBoundaryAtlas.chartedSpace e
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨c,rfl⟩ := ha
  obtain ⟨d,rfl⟩ := hb
  simpa using smooth_transition e c d

/-- The physical inclusion of the actual boundary into the surface is smooth. -/
theorem contMDiff_inclusion :
    let : ChartedSpace ℝ ((I).boundary M) := RiemannianBoundaryAtlas.chartedSpace e
    ContMDiff (modelWithCornersSelf ℝ ℝ) I ∞ (Subtype.val : (I).boundary M → M) := by
  let : ChartedSpace ℝ ((I).boundary M) := RiemannianBoundaryAtlas.chartedSpace e
  let : IsManifold (modelWithCornersSelf ℝ ℝ) ∞ ((I).boundary M) := smooth_boundary e
  change ContMDiff (modelWithCornersSelf ℝ ℝ) I ∞ (Subtype.val : (I).boundary M → M)
  intro q
  have hC : ContMDiffAt (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ∞
      (chart e q) q := contMDiffAt_of_mem_maximalAtlas
        (chart_mem_maximalAtlas q) (chart_self_mem e q)
  have ht : (chart e q) q ∈ parameterDomain e (centre e q) (q : M) :=
    (chart e q).map_source (chart_self_mem e q)
  have hP := contMDiffAt_physicalPoint_smooth e (centre e q) (q : M)
    (centre_mem_frontier e q) ht
  apply (hP.comp q hC).congr_of_eventuallyEq
  filter_upwards [(chart e q).open_source.mem_nhds (chart_self_mem e q)] with r hr
  exact (physicalPoint_boundaryCoordinate e (centre e q) (q : M)
    (centre_mem_frontier e q) hr r.property).symm

/-- Each actual connected component, viewed as an open subset of the boundary. -/
def component (c : ConnectedComponents ((I).boundary M)) :
    TopologicalSpace.Opens ((I).boundary M) :=
  ⟨Subtype.val ⁻¹' piece e c, isOpen_preimage_piece e c⟩

theorem isConnected_component (c : ConnectedComponents ((I).boundary M)) :
    IsConnected (component e c : Set ((I).boundary M)) := by
  obtain ⟨q,rfl⟩ := ConnectedComponents.surjective_coe c
  change IsConnected (Subtype.val ⁻¹' piece e (ConnectedComponents.mk q))
  rw [preimage_piece, connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

theorem isCompact_component (hb : IsCompact ((I).boundary M))
    (c : ConnectedComponents ((I).boundary M)) :
    IsCompact (component e c : Set ((I).boundary M)) := by
  let : CompactSpace ((I).boundary M) := isCompact_iff_compactSpace.mp hb
  exact (isClosed_piece e c).preimage continuous_subtype_val |>.isCompact

/-- The open subset carries the inherited smooth atlas; its inclusion is physical. -/
theorem smooth_component (c : ConnectedComponents ((I).boundary M)) :
    let : ChartedSpace ℝ ((I).boundary M) := RiemannianBoundaryAtlas.chartedSpace e
    IsManifold (modelWithCornersSelf ℝ ℝ) ∞ (component e c) := by
  let : ChartedSpace ℝ ((I).boundary M) := RiemannianBoundaryAtlas.chartedSpace e
  let : IsManifold (modelWithCornersSelf ℝ ℝ) ∞ ((I).boundary M) := smooth_boundary e
  infer_instance

end SteklovLean.RiemannianBoundarySmooth

/-- info: 'SteklovLean.RiemannianBoundarySmooth.smooth_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundarySmooth.smooth_transition

/-- info: 'SteklovLean.RiemannianBoundarySmooth.smooth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundarySmooth.smooth_boundary

/-- info: 'SteklovLean.RiemannianBoundarySmooth.contMDiff_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundarySmooth.contMDiff_inclusion

/-- info: 'SteklovLean.RiemannianBoundarySmooth.isConnected_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundarySmooth.isConnected_component

/-- info: 'SteklovLean.RiemannianBoundarySmooth.isCompact_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundarySmooth.isCompact_component

/-- info: 'SteklovLean.RiemannianBoundarySmooth.smooth_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundarySmooth.smooth_component
