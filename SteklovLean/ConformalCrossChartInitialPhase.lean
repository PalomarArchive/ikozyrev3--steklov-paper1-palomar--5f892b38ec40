module

public import SteklovLean.ConformalCrossChartPhase
public import SteklovLean.ConformalNormalChartTransition

@[expose] public section

/-! Exact initial position and normal velocity for the composite phase map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalCrossChartInitialPhase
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




open ConformalReflectedLinearInverse ConformalCrossChartPhase

theorem initial_phase (c d p : M) (z zd : E)
    (hc : p ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hd : p ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    (hb : (I).IsBoundaryPoint p) :
    (position I b c d z zd (inversePoint b z (extChartAt I c p)),
      velocity I b c d z (inversePoint b z (extChartAt I c p)) (normal I b c p)) =
    (inversePoint b zd (extChartAt I d p), normal I b d p) := by
  have hc' : p ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hc
  apply Prod.ext
  · dsimp only [position]
    rw [point_inverse]
    change inversePoint b zd (extChartAt I d ((extChartAt I c).symm (extChartAt I c p))) = _
    rw [(extChartAt I c).left_inv hc']
  · dsimp only [velocity]
    rw [point_inverse, reflectedLinear_apply,
      ConformalNormalChartTransition.first_normal_transition e d c p hd hc hb,
      ← reflectedLinear_apply]
    exact inverse_reflected b _

end SteklovLean.ConformalCrossChartInitialPhase

/-- info: 'SteklovLean.ConformalCrossChartInitialPhase.initial_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCrossChartInitialPhase.initial_phase
