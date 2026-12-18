module

public import SteklovLean.FullChartBoundaryTangentTransition
public import SteklovLean.ImmersionChartConormalUnique

@[expose] public section

/-!
# The actual metric conormal agrees between physical boundary charts

The full tangent transition preserves the boundary tangent line and
outward sign. Metric uniqueness identifies the two actual conormals.
Their coefficients then transform contravariantly against the already
proved covector law for weak boundary traces.
-/

noncomputable section

open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartConormalTransition

open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryPullbackApprox FullChartBoundaryOrientation FullChartBoundaryTangentTransition
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open ImmersionCoordinates ImmersionInducedMetric ImmersionChartConormal ImmersionChartConormalUnique
open FullChartMetricConormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (z w : E) (c d : M)

/-- The two geometric constructions give the same actual outward unit
conormal at the shared physical boundary point. -/
theorem conormal_eq_on_overlap
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    conormal F (halfSpaceBasis e) c (physicalPoint e z c t) =
      conormal F (halfSpaceBasis e) d (physicalPoint e z c t) := by
  have hc := physicalPoint_mem_source e z c ht.1
  apply eq_conormal_of_unit_orthogonal_outward F (halfSpaceBasis e) d _ ht.2
  · exact conormal_unit F (halfSpaceBasis e) c _ hc
  · have hT := vectorCoordinates_normal_transition e z w c d hz hw ht
      (axis (I := ((𝓡∂ 2).transContinuousLinearEquiv e)) (halfSpaceBasis e) d 1
        (physicalPoint e z c t))
    rw [vectorCoordinates_axis e d _ ht.2 1] at hT
    have hn : vectorCoordinates e c (physicalPoint e z c t)
        (axis (I := ((𝓡∂ 2).transContinuousLinearEquiv e)) (halfSpaceBasis e) d 1
          (physicalPoint e z c t)) 0 = 0 :=
      (mul_eq_zero.mp hT.symm).resolve_left (normal_derivative_pos e z w c d hz hw ht).ne'
    have hn' : (halfSpaceBasis e).repr
        ((trivializationAt E (TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e)) c).continuousLinearMapAt ℝ
          (physicalPoint e z c t) (axis (halfSpaceBasis e) d 1 (physicalPoint e z c t))) 0 = 0 := by
      rw [← coordinateFrame_apply_eq_repr]
      exact hn
    have H := conormal_orthogonal_tangent F (halfSpaceBasis e) c _ hc _ hn'
    rw [(trivializationAt E (TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e)) c).symmL_continuousLinearMapAt
      (R := ℝ) hc] at H
    exact H
  · rw [← coordinateFrame_apply_eq_repr]
    change vectorCoordinates e d (physicalPoint e z c t)
      (conormal F (halfSpaceBasis e) c (physicalPoint e z c t)) 0 < 0
    rw [vectorCoordinates_normal_transition e z w c d hz hw ht]
    exact mul_neg_of_pos_of_neg (normal_derivative_pos e z w c d hz hw ht)
      (coordinateConormal_normal_neg e F c _ hc)

/-- The actual conormal coefficients obey the full contravariant law. -/
theorem lineCoeff_transition
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) (k : Fin 2) :
    lineCoeff e w d F k (transition e z w c d t) =
      ∑ i, (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane
        (boundaryPoint t) (coordinateAxis i)) k * lineCoeff e z c F i t := by
  have hc := physicalPoint_mem_source e z c ht.1
  simp only [lineCoeff, physicalPoint_transition e z w c d hz hw ht]
  calc
    _ = vectorCoordinates e d (physicalPoint e z c t)
        (conormal F (halfSpaceBasis e) c (physicalPoint e z c t)) k := by
      rw [conormal_eq_on_overlap e F z w c d hz hw ht]
      exact (coordinateConormal_apply e F d _ ht.2 k).symm
    _ = (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane (boundaryPoint t)
        (vectorCoordinates e c (physicalPoint e z c t)
          (conormal F (halfSpaceBasis e) c (physicalPoint e z c t)))) k :=
      congrArg (fun v : CoordinatePlane ↦ v k)
        (vectorCoordinates_transition e z w c d hz ht _)
    _ = _ := by
      rw [vectorCoordinates, conormal_eq_coefficients]
      simp only [map_add, map_smul, axis_coordinates (halfSpaceBasis e) c _ hc,
        coordinateFrame_basis, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      ring

/-- Pairing the actual metric conormal with a transformed covector is
independent of the physical chart. No compatibility of its coefficients is assumed. -/
theorem conormal_reading_transition
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) (a : Fin 2 → ℝ) :
    (∑ i, lineCoeff e z c F i t *
      (∑ k, (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane
        (boundaryPoint t) (coordinateAxis i)) k * a k)) =
      ∑ k, lineCoeff e w d F k (transition e z w c d t) * a k := by
  simp only [Fin.sum_univ_two, lineCoeff_transition e F z w c d hz hw ht]
  ring

end SteklovLean.FullChartConormalTransition

section AxiomCheck

/-- info: 'SteklovLean.FullChartConormalTransition.conormal_eq_on_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTransition.conormal_eq_on_overlap

/-- info: 'SteklovLean.FullChartConormalTransition.lineCoeff_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTransition.lineCoeff_transition

/-- info: 'SteklovLean.FullChartConormalTransition.conormal_reading_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTransition.conormal_reading_transition

end AxiomCheck
