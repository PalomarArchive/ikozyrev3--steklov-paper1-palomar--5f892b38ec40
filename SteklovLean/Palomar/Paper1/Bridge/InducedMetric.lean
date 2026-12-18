module

public import SteklovLean.Palomar.Paper1.Bridge.SurfaceImmersion
public import SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

/-! B1.2: the exact smooth metric induced by the original Challenge position.
This is constructed from the derived immersion, not supplied as analytic data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped Manifold ContDiff
namespace Palomar.Paper1.Bridge
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

/-- The smooth physical pullback metric, on the same tangent carrier. -/
def surfaceMetric : ContMDiffRiemannianMetric I ∞ Plane (fun p : M ↦ TangentSpace I p) :=
  SteklovLean.HigherCodimensionImmersionPullbackMetric.smoothPullbackContMDiffRiemannianMetric
    (surfaceC2Immersion S) S.smooth

@[simp] theorem surfaceMetric_inner (p : M) (v w : TangentSpace I p) :
    (surfaceMetric S).inner p v w =
      inner ℝ (show Ambient from mfderiv I 𝓘(ℝ, Ambient) S.position p v)
        (show Ambient from mfderiv I 𝓘(ℝ, Ambient) S.position p w) := by
  exact SteklovLean.HigherCodimensionImmersionPullbackMetric.pullbackInner_apply
    (surfaceC2Immersion S) p v w

/-- Forgetting regularity preserves the library's original induced metric literally. -/
theorem surfaceMetric_to_one :
    ({ surfaceMetric S with contMDiff := (surfaceMetric S).contMDiff.of_le (by simp) } :
      ContMDiffRiemannianMetric I 1 Plane (fun p : M ↦ TangentSpace I p)) =
      SteklovLean.HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric
        (surfaceC2Immersion S) :=
  SteklovLean.HigherCodimensionImmersionPullbackMetric.smoothPullbackContMDiffRiemannianMetric_to_one
    (surfaceC2Immersion S) S.smooth

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.surfaceMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Palomar.Paper1.Bridge.surfaceMetric
