module

public import SteklovLean.FullChartBoundaryBuffer

@[expose] public section

/-!
# Actual parameter transitions between distinct physical boundary charts

The transition is the tangential coordinate of one actual inverse chart
read in another chart. Its source is the physical chart overlap on the
boundary line. Both inverse identities and smoothness are derived from
chart geometry, including preservation of the model boundary.
-/

noncomputable section

open Manifold Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartBoundaryTransition

open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryBuffer
open HalfSpaceW22SeamClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)

/-- The tangential coordinate reconstructs every point of the same model boundary. -/
theorem linePoint_tangential_coordinate (z y : E)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hy : y ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    linePoint e z (coordinateFrame e y 1 - coordinateFrame e z 1) = y := by
  have hz0 : coordinateFrame e z 0 = 0 := coordinate_zero_of_model_boundary e z hz
  have hy0 : coordinateFrame e y 0 = 0 := coordinate_zero_of_model_boundary e y hy
  apply (coordinateFrame e).injective
  ext i
  fin_cases i <;> simp [linePoint, coordinateFrame_basis, coordinateAxis_apply, hz0, hy0]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)

/-- Read a physical point in the actual tangential parameter of a full chart. -/
def boundaryCoordinate (p : M) : ℝ :=
  coordinateFrame e (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c p) 1 -
    coordinateFrame e z 1

/-- The actual overlap, expressed in the first physical boundary parameter. -/
def overlap : Set ℝ := parameterDomain e z c ∩
  (physicalPoint e z c) ⁻¹' (chartAt (EuclideanHalfSpace 2) d).source

/-- The parameter change between the two actual physical charts. -/
def transition (t : ℝ) : ℝ := boundaryCoordinate e w d (physicalPoint e z c t)

/-- Any actual boundary point has model-boundary coordinates in every valid chart. -/
theorem coordinates_mem_model_boundary {p : M}
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hb : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p) :
    extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c p ∈
      frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) := by
  have hfr := (((𝓡∂ 2).transContinuousLinearEquiv e).isBoundaryPoint_iff_of_mem_atlas
    (n := 1) (by decide) (chart_mem_atlas (EuclideanHalfSpace 2) c) hp).mp hb
  have hp' : p ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).source := by
    rwa [extChartAt_source]
  have ht := (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).map_source hp'
  refine ⟨subset_closure (extChartAt_target_subset_range c ht), ?_⟩
  intro hi
  apply hfr.2
  apply mem_interior_iff_mem_nhds.mpr
  have h := extChartAt_target_mem_nhdsWithin_of_mem ht
  rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at h

/-- The inverse chart at a boundary point recovers that very physical point. -/
theorem physicalPoint_boundaryCoordinate
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {p : M} (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hb : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p) :
    physicalPoint e z c (boundaryCoordinate e z c p) = p := by
  unfold physicalPoint boundaryCoordinate
  rw [linePoint_tangential_coordinate e z _ hz (coordinates_mem_model_boundary e c hp hb)]
  apply (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).left_inv
  rwa [extChartAt_source]

theorem boundaryCoordinate_mem_domain
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {p : M} (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hb : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p) :
    boundaryCoordinate e z c p ∈ parameterDomain e z c := by
  change linePoint e z (boundaryCoordinate e z c p) ∈
    (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target
  unfold boundaryCoordinate
  rw [linePoint_tangential_coordinate e z _ hz (coordinates_mem_model_boundary e c hp hb)]
  apply (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).map_source
  rwa [extChartAt_source]

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
theorem boundaryCoordinate_physicalPoint {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    boundaryCoordinate e z c (physicalPoint e z c t) = t := by
  unfold boundaryCoordinate
  rw [physicalPoint_coordinates e z c ht]
  exact tangential_coordinate_linePoint e z t

/-- The physical boundary curve is smooth in its ordinary real parameter. -/
theorem contMDiffAt_physicalPoint_smooth
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
      (physicalPoint e z c) t := by
  have hInv := contMDiffWithinAt_extChartAt_symm_range (n := ∞) c ht
  exact hInv.comp t ((contDiff_linePoint e z).contMDiff t)
    (show MapsTo (linePoint e z) univ (range ((𝓡∂ 2).transContinuousLinearEquiv e)) from
      fun s _ ↦ linePoint_mem_range e z hz s)

theorem isOpen_overlap
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    IsOpen (overlap e z c d) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  exact inter_mem ((isOpen_parameterDomain e z c hz).mem_nhds ht.1)
    ((contMDiffAt_physicalPoint_smooth e z c hz ht.1).continuousAt.preimage_mem_nhds
      ((chartAt (EuclideanHalfSpace 2) d).open_source.mem_nhds ht.2))

/-- The parameter transition represents the same actual point on the boundary. -/
theorem physicalPoint_transition
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    physicalPoint e w d (transition e z w c d t) = physicalPoint e z c t :=
  physicalPoint_boundaryCoordinate e w d hw ht.2 (physicalPoint_isBoundaryPoint e z c hz ht.1)

theorem transition_mem_overlap
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    transition e z w c d t ∈ overlap e w d c := by
  refine ⟨boundaryCoordinate_mem_domain e w d hw ht.2
    (physicalPoint_isBoundaryPoint e z c hz ht.1), ?_⟩
  change physicalPoint e w d (transition e z w c d t) ∈
    (chartAt (EuclideanHalfSpace 2) c).source
  rw [physicalPoint_transition e z w c d hz hw ht]
  exact physicalPoint_mem_source e z c ht.1

/-- The reverse chart change is the actual inverse on the physical overlap. -/
theorem transition_inverse
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    transition e w z d c (transition e z w c d t) = t := by
  change boundaryCoordinate e z c (physicalPoint e w d (transition e z w c d t)) = t
  rw [physicalPoint_transition e z w c d hz hw ht]
  exact boundaryCoordinate_physicalPoint e z c ht.1

/-- Smoothness comes from the actual chart transition restricted to the
physical boundary curve; no smooth extension of a weak trace is assumed. -/
theorem contDiffAt_transition
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    ContDiffAt ℝ ∞ (transition e z w c d) t := by
  have hChart := contMDiffAt_extChartAt' (I := ((𝓡∂ 2).transContinuousLinearEquiv e))
    (n := ∞) ht.2
  have hC := (hChart.comp t (contMDiffAt_physicalPoint_smooth e z c hz ht.1)).contDiffAt
  have hF := (coordinateFrame e).contDiff.contDiffAt.comp t hC
  exact ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).contDiffAt.comp t hF).sub contDiffAt_const


/-- Actual distinct-chart boundary changes form an open partial homeomorphism. -/
def transitionHomeomorph
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    OpenPartialHomeomorph ℝ ℝ where
  toFun := transition e z w c d
  invFun := transition e w z d c
  source := overlap e z c d
  target := overlap e w d c
  map_source' := fun _ ht ↦ transition_mem_overlap e z w c d hz hw ht
  map_target' := fun _ ht ↦ transition_mem_overlap e w z d c hw hz ht
  left_inv' := fun _ ht ↦ transition_inverse e z w c d hz hw ht
  right_inv' := fun _ ht ↦ transition_inverse e w z d c hw hz ht
  open_source := isOpen_overlap e z c d hz
  open_target := isOpen_overlap e w d c hw
  continuousOn_toFun := fun _ ht ↦
    (contDiffAt_transition e z w c d hz ht).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ ht ↦
    (contDiffAt_transition e w z d c hw ht).continuousAt.continuousWithinAt

/-- The inverse derivative identity is derived from the genuine inverse
chart identities on an open neighborhood. -/
theorem deriv_inverse_mul
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    deriv (transition e w z d c) (transition e z w c d t) *
      deriv (transition e z w c d) t = 1 := by
  have hd := (contDiffAt_transition e z w c d hz ht).differentiableAt (by simp)
  have hi := (contDiffAt_transition e w z d c hw
    (transition_mem_overlap e z w c d hz hw ht)).differentiableAt (by simp)
  have he : (transition e w z d c ∘ transition e z w c d) =ᶠ[𝓝 t] id := by
    filter_upwards [(isOpen_overlap e z c d hz).mem_nhds ht] with s hs
    exact transition_inverse e z w c d hz hw hs
  have H := (hi.hasDerivAt.comp t hd.hasDerivAt).congr_of_eventuallyEq he.symm
  exact H.unique (hasDerivAt_id t)

theorem deriv_transition_ne_zero
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) : deriv (transition e z w c d) t ≠ 0 := by
  intro h
  have H := deriv_inverse_mul e z w c d hz hw ht
  rw [h, mul_zero] at H
  exact zero_ne_one H

/-- Three actual boundary charts satisfy the parameter cocycle law. -/
theorem transition_cocycle (v : E) (a : M)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    transition e w v d a (transition e z w c d t) = transition e z v c a t := by
  change boundaryCoordinate e v a (physicalPoint e w d (transition e z w c d t)) = _
  rw [physicalPoint_transition e z w c d hz hw ht]
  rfl

end SteklovLean.FullChartBoundaryTransition

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryTransition.linePoint_tangential_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.linePoint_tangential_coordinate

/-- info: 'SteklovLean.FullChartBoundaryTransition.boundaryCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.boundaryCoordinate

/-- info: 'SteklovLean.FullChartBoundaryTransition.overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.overlap

/-- info: 'SteklovLean.FullChartBoundaryTransition.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.transition

/-- info: 'SteklovLean.FullChartBoundaryTransition.coordinates_mem_model_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.coordinates_mem_model_boundary

/-- info: 'SteklovLean.FullChartBoundaryTransition.physicalPoint_boundaryCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.physicalPoint_boundaryCoordinate

/-- info: 'SteklovLean.FullChartBoundaryTransition.boundaryCoordinate_mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.boundaryCoordinate_mem_domain

/-- info: 'SteklovLean.FullChartBoundaryTransition.boundaryCoordinate_physicalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.boundaryCoordinate_physicalPoint

/-- info: 'SteklovLean.FullChartBoundaryTransition.contMDiffAt_physicalPoint_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.contMDiffAt_physicalPoint_smooth

/-- info: 'SteklovLean.FullChartBoundaryTransition.isOpen_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.isOpen_overlap

/-- info: 'SteklovLean.FullChartBoundaryTransition.physicalPoint_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.physicalPoint_transition

/-- info: 'SteklovLean.FullChartBoundaryTransition.transition_mem_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.transition_mem_overlap

/-- info: 'SteklovLean.FullChartBoundaryTransition.transition_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.transition_inverse

/-- info: 'SteklovLean.FullChartBoundaryTransition.contDiffAt_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.contDiffAt_transition

/-- info: 'SteklovLean.FullChartBoundaryTransition.transitionHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.transitionHomeomorph

/-- info: 'SteklovLean.FullChartBoundaryTransition.deriv_inverse_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.deriv_inverse_mul

/-- info: 'SteklovLean.FullChartBoundaryTransition.deriv_transition_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.deriv_transition_ne_zero

/-- info: 'SteklovLean.FullChartBoundaryTransition.transition_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransition.transition_cocycle

end AxiomCheck
