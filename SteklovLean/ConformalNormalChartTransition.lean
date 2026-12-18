module

public import SteklovLean.BoundaryChartTransitionJet
public import SteklovLean.RiemannianBoundaryConormal
public import SteklovLean.ConformalReflectedInitialNormal
public import SteklovLean.ConformalOriginalNormalInverse

@[expose] public section

/-! The actual original unit normal gives matching initial velocities across
physical charts. Reuses the intrinsic conormal invariance already proved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalNormalChartTransition
open ProductHalfPlaneC1Splice FullChartAffineWeakJet ConformalSourceMetricExtension
open ConformalReflectedInitialNormal BoundaryChartTransitionJet
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e




/-- Actual tangent coordinate change carries the old chart's original normal
velocity to the new chart's original normal velocity. -/
theorem tangent_normal_transition (c d p : M)
    (hc : p ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hd : p ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    (hb : (I).IsBoundaryPoint p) :
    tangentCoordChange I d c p (reflectedVector b (normal I b d p)) =
      reflectedVector b (normal I b c p) := by
  have hc' : p ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hc
  have hd' : p ∈ (extChartAt I d).source := by simpa only [extChartAt_source] using hd
  have he : chartFrame I c p (tangentCoordChange I d c p (reflectedVector b (normal I b d p))) =
      chartFrame I c p (reflectedVector b (normal I b c p)) := by
    calc
      _ = chartFrame I d p (reflectedVector b (normal I b d p)) := by
        rw [chartFrame_comp I hc' hd']
        rfl
      _ = _ := by
        change chartFrameFib I d p (reflectedVector b (normal I b d p)) =
          chartFrameFib I c p (reflectedVector b (normal I b c p))
        rw [reflected_normal, reflected_normal, ConformalFermiInitialNormal.frame_normal I b d p hd,
          ConformalFermiInitialNormal.frame_normal I b c p hc]
        exact RiemannianBoundaryConormal.conormal_eq_at_boundary e d c p hd hc hb
  have hh := congrArg (tangentCoordChange I p c p) he
  change ((tangentCoordChange I p c p).comp (chartFrame I c p)) _ =
    ((tangentCoordChange I p c p).comp (chartFrame I c p)) _ at hh
  simpa only [chartFrame_leftInverse I hc', ContinuousLinearMap.id_apply] using hh

/-- The canonical boundary within-derivative of the ACTUAL chart transition
sends the actual source normal to the actual target normal. -/
theorem first_normal_transition (c d p : M)
    (hc : p ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hd : p ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    (hb : (I).IsBoundaryPoint p) :
    first I c d (extChartAt I d p) (reflectedVector b (normal I b d p)) =
      reflectedVector b (normal I b c p) := by
  have hd' : p ∈ (extChartAt I d).source := by simpa only [extChartAt_source] using hd
  have hy : extChartAt I d p ∈ domain I c d := by
    refine ⟨(extChartAt I d).map_source hd', ?_⟩
    change (extChartAt I d).symm (extChartAt I d p) ∈ (extChartAt I c).source
    rw [(extChartAt I d).left_inv hd', extChartAt_source]
    exact hc
  rw [first_eq_tangentCoordChange I c d hy, (extChartAt I d).left_inv hd']
  exact tangent_normal_transition e c d p hc hd hb

/-- In reflected parameter coordinates the same normal matching identity
recovers precisely the normal vector used by the target continuation. -/
theorem reflected_normal_transition (c d p : M)
    (hc : p ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hd : p ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    (hb : (I).IsBoundaryPoint p) :
    ConformalPhysicalNeighborhood.reflectedCoordinates e 0
      (first I c d (extChartAt I d p) (reflectedVector b (normal I b d p))) = normal I b c p := by
  rw [first_normal_transition e c d p hc hd hb]
  simpa [reflectedPoint, reflectedVector] using
    ConformalOriginalNormalInverse.coordinates_reflectedPoint e (0 : E) (normal I b c p)

end SteklovLean.ConformalNormalChartTransition

/-- info: 'SteklovLean.ConformalNormalChartTransition.tangent_normal_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalChartTransition.tangent_normal_transition

/-- info: 'SteklovLean.ConformalNormalChartTransition.first_normal_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalChartTransition.first_normal_transition

/-- info: 'SteklovLean.ConformalNormalChartTransition.reflected_normal_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalChartTransition.reflected_normal_transition
