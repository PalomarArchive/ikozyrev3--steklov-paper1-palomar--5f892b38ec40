module
public import SteklovLean.Palomar.Paper1.BridgeV2.SurfaceImmersion
public import SteklovLean.Palomar.Paper1.BridgeV2.IntrinsicLaplacian
public import SteklovLean.HigherCodimensionImmersionPullbackMetric
public import SteklovLean.HigherCodimensionIntrinsicMinimality
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L n : ℕ} {G : V2.Geometry (M := M) L} (S : V2.Exterior G n)
theorem metric_inner_ext {r : WithTop ℕ∞}
    (g h : ContMDiffRiemannianMetric I r Plane (fun p : M ↦ TangentSpace I p))
    (he : g.inner = h.inner) : g = h := by
  cases g
  cases h
  dsimp only at he
  cases he
  rfl

theorem nativeMetricOne_eq_pullback : nativeMetricOne G.metric =
    pullbackContMDiffRiemannianMetric (surfaceC2Immersion S) := by
  apply metric_inner_ext
  funext p
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change G.metric.tensor p v w = pullbackInner (surfaceC2Immersion S) p v w
  rw [pullbackInner_apply]
  exact S.induced p v w

theorem surface_isMinimal (hE : Module.finrank ℝ Plane = 2) :
    HigherCodimensionImmersionMinimalCoordinates.IsMinimalImmersion (surfaceC2Immersion S) hE := by
  intro p
  apply (HigherCodimensionIntrinsicMinimality.pointwiseMinimalAt_iff_coordinates_harmonic
    (surfaceC2Immersion S) hE p).mpr
  intro i
  have h := ((isHarmonic_iff_intrinsic G.metric (fun q ↦ S.position q i)).mp (S.minimal i)).2 p
  rw [nativeMetricOne_eq_pullback S] at h
  exact h
end Palomar.Paper1.BridgeV2
