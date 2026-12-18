module

public import SteklovLean.FullChartBoundaryTransition
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

/-! # A real atlas on the actual boundary of a smooth surface

The actual tangential coordinates and physical inverse curves give open
partial homeomorphisms of the boundary subtype with R. In particular the
actual compact boundary has finitely many connected components. No circular
parametrization or finite-component conclusion is supplied as a premise.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Manifold Set Filter Function
open scoped ContDiff Topology
namespace SteklovLean.RiemannianBoundaryAtlas
open FullChartBoundaryParameter FullChartBoundaryTransition FullChartAffineWeakJet

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The coordinate centre is the original chart reading of this boundary point. -/
def centre (c : (I).boundary M) : E := extChartAt I (c : M) c

theorem centre_mem_frontier (c : (I).boundary M) :
    centre e c ∈ frontier (range I) := by
  exact coordinates_mem_model_boundary e (c : M) (mem_chart_source _ _) c.property

/-- The inverse is the literal physical boundary curve on the parameter domain.
The value outside the domain only makes this a total subtype-valued function. -/
def inverse (c : (I).boundary M) (t : ℝ) : (I).boundary M := by
  classical
  exact if ht : t ∈ parameterDomain e (centre e c) (c : M) then
    ⟨physicalPoint e (centre e c) (c : M) t,
      physicalPoint_isBoundaryPoint e (centre e c) (c : M) (centre_mem_frontier e c) ht⟩
    else c

theorem inverse_coe (c : (I).boundary M) {t : ℝ}
    (ht : t ∈ parameterDomain e (centre e c) (c : M)) :
    (inverse e c t : M)=physicalPoint e (centre e c) (c : M) t := by
  simp only [inverse,dite_eq_left ht]

/-- Actual boundary coordinates, with the original chart source and parameter domain. -/
def chart (c : (I).boundary M) : OpenPartialHomeomorph ((I).boundary M) ℝ where
  toFun q := boundaryCoordinate e (centre e c) (c : M) q
  invFun := inverse e c
  source := Subtype.val ⁻¹' (chartAt (EuclideanHalfSpace 2) (c : M)).source
  target := parameterDomain e (centre e c) (c : M)
  map_source' q hq := boundaryCoordinate_mem_domain e (centre e c) (c : M)
    (centre_mem_frontier e c) hq q.property
  map_target' t ht := by
    change (inverse e c t : M) ∈ (chartAt (EuclideanHalfSpace 2) (c : M)).source
    rw [inverse_coe e c ht]
    exact physicalPoint_mem_source e (centre e c) (c : M) ht
  left_inv' q hq := by
    apply Subtype.ext
    rw [inverse_coe e c (boundaryCoordinate_mem_domain e (centre e c) (c : M)
      (centre_mem_frontier e c) hq q.property)]
    exact physicalPoint_boundaryCoordinate e (centre e c) (c : M)
      (centre_mem_frontier e c) hq q.property
  right_inv' t ht := by
    rw [inverse_coe e c ht]
    exact boundaryCoordinate_physicalPoint e (centre e c) (c : M) ht
  open_source := (chartAt (EuclideanHalfSpace 2) (c : M)).open_source.preimage continuous_subtype_val
  open_target := isOpen_parameterDomain e (centre e c) (c : M) (centre_mem_frontier e c)
  continuousOn_toFun := by
    have hc : ContinuousOn (extChartAt I (c : M)) ((chartAt (EuclideanHalfSpace 2) (c : M)).source) := by
      simpa only [extChartAt_source] using continuousOn_extChartAt (c : M)
    have hf : ContinuousOn (boundaryCoordinate e (centre e c) (c : M))
        (chartAt (EuclideanHalfSpace 2) (c : M)).source :=
      (((continuous_apply (1 : Fin 2)).comp_continuousOn
      ((coordinateFrame e).continuous.comp_continuousOn hc)).sub continuousOn_const)
    exact hf.comp continuous_subtype_val.continuousOn (fun _ hq ↦ hq)
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply ContinuousOn.congr
      (f := physicalPoint e (centre e c) (c : M))
    · intro t ht
      exact (contMDiffAt_physicalPoint_smooth e (centre e c) (c : M)
        (centre_mem_frontier e c) ht).continuousAt.continuousWithinAt
    · intro t ht
      exact inverse_coe e c ht

theorem chart_self_mem (c : (I).boundary M) : c ∈ (chart e c).source :=
  mem_chart_source (EuclideanHalfSpace 2) (c : M)

/-- Constructed real atlas on the original boundary subtype. -/
@[instance_reducible]
def chartedSpace : ChartedSpace ℝ ((I).boundary M) where
  atlas := Set.range (chart e)
  chartAt := chart e
  mem_chart_source := chart_self_mem e
  chart_mem_atlas c := ⟨c,rfl⟩

/-- Local connectedness follows from the genuine real boundary charts. -/
theorem locallyConnected_boundary : LocallyConnectedSpace ((I).boundary M) := by
  let := chartedSpace e (M := M)
  exact ChartedSpace.locallyConnectedSpace ℝ ((I).boundary M)

/-- Compactness and the actual boundary atlas imply finitely many actual
connected boundary components. No finite model or circle is assumed. -/
theorem finite_components (hb : IsCompact ((I).boundary M)) :
    Finite (ConnectedComponents ((I).boundary M)) := by
  let : CompactSpace ((I).boundary M) := isCompact_iff_compactSpace.mp hb
  let := locallyConnected_boundary e (M := M)
  infer_instance

/-- The literal physical set of one connected boundary component. -/
def piece (c : ConnectedComponents ((I).boundary M)) : Set M :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})

theorem piece_subset (c : ConnectedComponents ((I).boundary M)) :
    piece e c ⊆ (I).boundary M := by
  rintro _ ⟨q,_,rfl⟩
  exact q.property

theorem piece_nonempty (c : ConnectedComponents ((I).boundary M)) :
    (piece e c).Nonempty := by
  obtain ⟨q,rfl⟩ := ConnectedComponents.surjective_coe c
  exact ⟨q,q,by rfl,rfl⟩

theorem preimage_piece (c : ConnectedComponents ((I).boundary M)) :
    Subtype.val ⁻¹' piece e c = ConnectedComponents.mk ⁻¹' {c} := by
  ext q
  constructor
  · rintro ⟨p,hp,hpq⟩
    have : p=q := Subtype.ext hpq
    simpa only [this] using hp
  · intro hq
    exact ⟨q,hq,rfl⟩

theorem isOpen_preimage_piece (c : ConnectedComponents ((I).boundary M)) :
    IsOpen (Subtype.val ⁻¹' piece e c : Set ((I).boundary M)) := by
  let := locallyConnected_boundary e (M := M)
  rw [preimage_piece]
  exact (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe

theorem isClosed_piece (c : ConnectedComponents ((I).boundary M)) :
    IsClosed (piece e c) := by
  let := locallyConnected_boundary e (M := M)
  apply ((I).isClosed_boundary (n := ∞) (by simp)).isClosedMap_subtype_val
  exact (isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe

theorem isCompact_piece (hb : IsCompact ((I).boundary M))
    (c : ConnectedComponents ((I).boundary M)) : IsCompact (piece e c) :=
  hb.of_isClosed_subset (isClosed_piece e c) (piece_subset e c)

theorem pairwiseDisjoint_piece : Pairwise (Disjoint on (piece e (M := M))) := by
  intro c d hcd
  apply Set.disjoint_left.mpr
  rintro q ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
  have he : y=x := Subtype.ext hyx
  have hx' : ConnectedComponents.mk x=c := hx
  have hy' : ConnectedComponents.mk y=d := hy
  exact hcd (hx'.symm.trans ((congrArg ConnectedComponents.mk he).symm.trans hy'))

theorem iUnion_piece : (⋃ c, piece e (M := M) c) = (I).boundary M := by
  apply Subset.antisymm
  · exact iUnion_subset (piece_subset e)
  · intro q hq
    exact mem_iUnion.mpr ⟨ConnectedComponents.mk ⟨q,hq⟩,⟨⟨q,hq⟩,rfl,rfl⟩⟩
end SteklovLean.RiemannianBoundaryAtlas

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.centre_mem_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.centre_mem_frontier

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.inverse_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.inverse_coe

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.chart_self_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.chart_self_mem

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.locallyConnected_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.locallyConnected_boundary

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.finite_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.finite_components

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.piece_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.piece_subset

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.piece_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.piece_nonempty

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.preimage_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.preimage_piece

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.isOpen_preimage_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.isOpen_preimage_piece

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.isClosed_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.isClosed_piece

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.isCompact_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.isCompact_piece

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.pairwiseDisjoint_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.pairwiseDisjoint_piece

/-- info: 'SteklovLean.RiemannianBoundaryAtlas.iUnion_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryAtlas.iUnion_piece
