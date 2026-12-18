module
public import SteklovLean.Palomar.Paper1.BridgeV2.NativeMetric
public import SteklovLean.IntrinsicRegularEndDefinition
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold Bundle
open scoped ContDiff Manifold
namespace Palomar.Paper1.BridgeV2
open SteklovLean
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ Plane (fun p : M ↦ TangentSpace I p))
  {U : Set M} (D : IntrinsicRegularEndDefinition.Data g U)
  (hb : Disjoint D.chart.source (I.boundary M))
def regularEndOfNative : V2.RegularEnd (challengeMetric g) where
  t₀ := D.t₀
  chart := D.chart
  target := D.chart_target
  smooth := D.chart_smooth
  inverse_smooth := D.chart_symm_smooth
  away_boundary := hb
  infinity := D.atInfinity
  factor := D.punctureFactor
  factor_pos := D.punctureFactor_pos
  factor_smooth := D.punctureFactor_smooth
  conformal := by
    intro p hp v w
    rw [D.chart_source] at hp
    exact D.metric_conformal p hp v w
  multiplicity := D.multiplicity
  multiplicity_pos := D.multiplicity_pos
  leading := D.leadingConstant
  leading_pos := D.leadingConstant_pos
  epsilon := D.decayRate
  epsilon_pos := D.relativeError_decay.rate_pos
  error := D.relativeError
  error_smooth := D.relativeError_decay.smooth
  expansion := by
    simpa only [IntrinsicRegularEndDefinition.cylinderMetricFactor,
      HuberOssermanBridge.cylinderPunctureCoord] using D.factor_asymptotic
  error_bounds := D.relativeError_decay.bound
end Palomar.Paper1.BridgeV2
