module

public import SteklovLean.FullChartBoundaryOrientation
public import SteklovLean.FullChartMetricConormal

@[expose] public section

/-!
# Actual tangent coordinates on the physical boundary overlap

The full within-chart Jacobian is identified with the tangent bundle
coordinate change. Boundary points are retained in every derivative and
overlap hypothesis.
-/

noncomputable section

open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartBoundaryTangentTransition

open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryPullbackApprox FullChartPlaneTransitionBounds FullChartBoundaryOrientation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure AffineHaarWeakTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

/-- Coordinates of the actual tangent vector in the original trace frame. -/
def vectorCoordinates (c p : M)
    (v : TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p) : CoordinatePlane :=
  coordinateFrame e
    ((trivializationAt E (TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e)) c).continuousLinearMapAt ℝ p v)

theorem vectorCoordinates_axis (c p : M)
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) (i : Fin 2) :
    vectorCoordinates e c p (ImmersionChartConormal.axis
      (I := ((𝓡∂ 2).transContinuousLinearEquiv e)) (halfSpaceBasis e) c i p) = coordinateAxis i := by
  rw [vectorCoordinates, ImmersionChartConormal.axis_coordinates (halfSpaceBasis e) c p hp,
    coordinateFrame_basis]

variable (z w : E) (c d : M)

/-- At boundary points, the full Jacobian is the actual tangent bundle
transition conjugated by the trace frame, with no interior-only hypothesis. -/
theorem jacobian_eq_tangentCoordChange
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane (boundaryPoint t) =
      (coordinateFrame e : E →L[ℝ] CoordinatePlane).comp
        ((tangentCoordChange ((𝓡∂ 2).transContinuousLinearEquiv e) c d
          (physicalPoint e z c t)).comp ((coordinateFrame e).symm : CoordinatePlane →L[ℝ] E)) := by
  have hx := (boundary_mem_planeOverlap_iff e z c d t).mpr ht
  have hy : linePoint e z t ∈
      ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm.trans
        (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d)).source := by
    simpa only [planeOverlap, mem_preimage, ← linePoint_eq_inverse_affine] using hx
  have hd := (hasFDerivWithinAt_ext_coord_change
    (I := ((𝓡∂ 2).transContinuousLinearEquiv e)) (n := ∞) (by simp) d c _ hy).mono_of_mem_nhdsWithin
      (((𝓡∂ 2).transContinuousLinearEquiv e).extendCoordChange_source_mem_nhdsWithin hy)
  have he := hd.fderivWithin
    (((𝓡∂ 2).transContinuousLinearEquiv e).uniqueDiffOn _ (linePoint_mem_range e z hz t))
  rw [fderivWithin_planeTransition e z w c d hz hx, ← linePoint_eq_inverse_affine, ← he,
    tangentCoordChange_def, physicalPoint_coordinates e z c ht.1]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine tangent vectors obey the same full Jacobian used in the weak
covector trace law. The point is the same physical boundary point on both sides. -/
theorem vectorCoordinates_transition
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d)
    (v : TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) (physicalPoint e z c t)) :
    vectorCoordinates e d (physicalPoint e z c t) v =
      fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane (boundaryPoint t)
        (vectorCoordinates e c (physicalPoint e z c t) v) := by
  have hc := physicalPoint_mem_source e z c ht.1
  have hcc := VectorBundleCore.trivializationAt_continuousLinearMapAt
    (Z := tangentBundleCore ((𝓡∂ 2).transContinuousLinearEquiv e) M) (R := ℝ) hc
  have hdd := VectorBundleCore.trivializationAt_continuousLinearMapAt
    (Z := tangentBundleCore ((𝓡∂ 2).transContinuousLinearEquiv e) M) (R := ℝ) ht.2
  rw [jacobian_eq_tangentCoordChange e z w c d hz ht]
  simp only [vectorCoordinates, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, hcc, hdd]
  exact congrArg (coordinateFrame e) (tangentCoordChange_comp
    (I := ((𝓡∂ 2).transContinuousLinearEquiv e))
    ⟨⟨mem_extChartAt_source (physicalPoint e z c t), by simpa only [extChartAt_source] using hc⟩,
      by simpa only [extChartAt_source, mem_preimage] using ht.2⟩).symm

/-- The normal coordinate of every actual tangent vector transforms by
the proved positive normal Jacobian component. -/
theorem vectorCoordinates_normal_transition
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d)
    (v : TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) (physicalPoint e z c t)) :
    vectorCoordinates e d (physicalPoint e z c t) v 0 =
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane
        (boundaryPoint t) (coordinateAxis 0) 0) * vectorCoordinates e c (physicalPoint e z c t) v 0 := by
  rw [vectorCoordinates_transition e z w c d hz ht]
  exact normal_component_transition e z w c d hz hw ht _

end SteklovLean.FullChartBoundaryTangentTransition

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryTangentTransition.vectorCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTangentTransition.vectorCoordinates

/-- info: 'SteklovLean.FullChartBoundaryTangentTransition.vectorCoordinates_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTangentTransition.vectorCoordinates_axis

/-- info: 'SteklovLean.FullChartBoundaryTangentTransition.jacobian_eq_tangentCoordChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTangentTransition.jacobian_eq_tangentCoordChange

/-- info: 'SteklovLean.FullChartBoundaryTangentTransition.vectorCoordinates_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTangentTransition.vectorCoordinates_transition

/-- info: 'SteklovLean.FullChartBoundaryTangentTransition.vectorCoordinates_normal_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTangentTransition.vectorCoordinates_normal_transition

end AxiomCheck
