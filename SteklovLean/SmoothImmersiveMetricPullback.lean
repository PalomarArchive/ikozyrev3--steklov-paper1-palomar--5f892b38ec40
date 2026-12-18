module

public import SteklovLean.SmoothRiemannianMetricPullback
public import SteklovLean.PositiveBilinearVonNBounded

@[expose] public section

/-! Genuine smooth pullback metrics for smooth maps with injective differential. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set
open scoped ContDiff Topology
namespace SteklovLean.SmoothImmersiveMetricPullback
open SmoothRiemannianMetricPullback PositiveBilinearVonNBounded
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] [TopologicalSpace N]
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- Positivity comes from the actual differential's injectivity; smoothness
is the existing smooth tensor pullback theorem at infinite regularity. -/
def metric (g : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : N → Type _))
    (f : M → N) (hf : ContMDiff I I' ∞ f)
    (hinj : ∀ q, Function.Injective (mfderiv I I' f q)) :
    ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) where
  inner := metricPullbackInner g f
  symm := metricPullbackInner_symm g f
  pos := fun q v hv => metricPullbackInner_pos g f q (hinj q) v hv
  isVonNBounded := by
    intro q
    let e : TangentSpace I q ≃L[ℝ] E :=
      (trivializationAt E (TangentSpace I) q).continuousLinearEquivAt ℝ q
        (FiberBundle.mem_baseSet_trivializationAt' q)
    exact isVonNBounded_unit_sublevel_of_equiv e (metricPullbackInner g f q)
      (fun v hv => metricPullbackInner_pos g f q (hinj q) v hv)
  contMDiff := contMDiffOn_univ.mp
    (contMDiffOn_metricPullbackInner g f isOpen_univ hf.contMDiffOn (by simp))

@[simp] theorem metric_inner
    (g : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : N → Type _))
    (f : M → N) (hf : ContMDiff I I' ∞ f)
    (hinj : ∀ q, Function.Injective (mfderiv I I' f q)) (q : M) :
    (metric g f hf hinj).inner q = metricPullbackInner g f q := rfl
end SteklovLean.SmoothImmersiveMetricPullback

/-- info: 'SteklovLean.SmoothImmersiveMetricPullback.metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothImmersiveMetricPullback.metric
