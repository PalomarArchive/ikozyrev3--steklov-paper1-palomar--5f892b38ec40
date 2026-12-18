module

public import SteklovLean.FullChartBoundaryTangentTransition
public import SteklovLean.RiemannianChartConormalUnique

@[expose] public section

/-!
# The actual metric conormal agrees between physical boundary charts

The full tangent transition preserves the boundary tangent line and
outward sign. Metric uniqueness identifies the two actual conormals.
The result concerns an arbitrary intrinsic Riemannian metric.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianBoundaryConormal

open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryPullbackApprox FullChartBoundaryOrientation FullChartBoundaryTangentTransition
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open ImmersionChartConormal (axis)
open RiemannianChartConormal RiemannianChartConormalUnique
open FullChartMetricConormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (z w : E) (c d : M)

local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The two geometric constructions give the same actual outward unit
conormal at the shared physical boundary point. -/
theorem conormal_eq_on_overlap
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    conormal 𝓙 (halfSpaceBasis e) c (physicalPoint e z c t) =
      conormal 𝓙 (halfSpaceBasis e) d (physicalPoint e z c t) := by
  have hc := physicalPoint_mem_source e z c ht.1
  apply eq_conormal_of_unit_orthogonal_outward (halfSpaceBasis e) d _ ht.2
  · exact conormal_unit 𝓙 (halfSpaceBasis e) c _ hc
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
    have H := conormal_orthogonal_tangent 𝓙 (halfSpaceBasis e) c _ hc _ hn'
    have hreturn : chartFrameFib 𝓙 c (physicalPoint e z c t)
        ((trivializationAt E (TangentSpace 𝓙) c).continuousLinearMapAt ℝ
          (physicalPoint e z c t) (axis (halfSpaceBasis e) d 1 (physicalPoint e z c t))) =
        axis (halfSpaceBasis e) d 1 (physicalPoint e z c t) := by
      change (chartFrame 𝓙 c (physicalPoint e z c t) :
        E →L[ℝ] TangentSpace 𝓙 (physicalPoint e z c t)) _ = _
      rw [chartFrame_eq_symmL 𝓙 hc]
      exact (trivializationAt E (TangentSpace 𝓙) c).symmL_continuousLinearMapAt (R := ℝ) hc _
    rw [hreturn] at H
    exact H
  · rw [← coordinateFrame_apply_eq_repr]
    change vectorCoordinates e d (physicalPoint e z c t)
      (conormal 𝓙 (halfSpaceBasis e) c (physicalPoint e z c t)) 0 < 0
    rw [vectorCoordinates_normal_transition e z w c d hz hw ht]
    have hout := conormal_outward 𝓙 (halfSpaceBasis e) c _ hc
    rw [← coordinateFrame_apply_eq_repr] at hout
    exact mul_neg_of_pos_of_neg (normal_derivative_pos e z w c d hz hw ht) hout

/-- The intrinsic outward unit conormal is independent of the chosen
physical boundary chart. No immersion metric is assumed. -/
theorem conormal_eq_at_boundary
    (c d p : M) (hc : p ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hd : p ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    (hb : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p) :
    RiemannianChartConormal.conormal 𝓙 (halfSpaceBasis e) c p =
      RiemannianChartConormal.conormal 𝓙 (halfSpaceBasis e) d p := by
  let z := extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c p
  let w := extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d p
  have hcs : p ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).source := by
    rwa [extChartAt_source]
  have hphys : physicalPoint e z c 0 = p := by
    simpa only [physicalPoint, linePoint, zero_smul, add_zero] using
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).left_inv hcs
  have ht : (0 : ℝ) ∈ overlap e z c d := by
    refine ⟨?_, ?_⟩
    · change linePoint e z 0 ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target
      simpa only [linePoint, zero_smul, add_zero] using
        (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).map_source hcs
    · simpa only [mem_preimage, hphys] using hd
  have H := conormal_eq_on_overlap e z w c d
    (coordinates_mem_model_boundary e c hc hb) (coordinates_mem_model_boundary e d hd hb) ht
  exact (congrArg (fun q => RiemannianChartConormal.conormal 𝓙 (halfSpaceBasis e) c q =
    RiemannianChartConormal.conormal 𝓙 (halfSpaceBasis e) d q) hphys).mp H


/-- A global representative of the intrinsic outward unit conormal. Its
geometric meaning is on the physical boundary. -/
def globalConormal (p : M) : TangentSpace 𝓙 p :=
  RiemannianChartConormal.conormal 𝓙 (halfSpaceBasis e) p p

/-- In every valid boundary chart the global conormal agrees with the
explicit metric orthogonalization in that chart. -/
theorem globalConormal_eq (c p : M)
    (hc : p ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hb : (𝓙).IsBoundaryPoint p) :
    globalConormal e p = RiemannianChartConormal.conormal 𝓙 (halfSpaceBasis e) c p :=
  conormal_eq_at_boundary e p c p (mem_chart_source _ p) hc hb

/-- Literal differential in the outward unit conormal direction, restricted
to the physical boundary. Smoothness of this reading is a separate theorem. -/
def normalDerivative (f : M → ℝ) (p : (𝓙).boundary M) : ℝ :=
  mvfderiv 𝓙 f p.1 (globalConormal e p.1)

theorem normalDerivative_eq_chart (f : M → ℝ) (c : M)
    (p : (𝓙).boundary M) (hc : p.1 ∈ (chartAt (EuclideanHalfSpace 2) c).source) :
    normalDerivative e f p = mvfderiv 𝓙 f p.1
      (RiemannianChartConormal.conormal 𝓙 (halfSpaceBasis e) c p.1) := by
  rw [normalDerivative, globalConormal_eq e c p.1 hc p.2]

end SteklovLean.RiemannianBoundaryConormal

/-- info: 'SteklovLean.RiemannianBoundaryConormal.conormal_eq_at_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryConormal.conormal_eq_at_boundary

/-- info: 'SteklovLean.RiemannianBoundaryConormal.normalDerivative_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryConormal.normalDerivative_eq_chart
