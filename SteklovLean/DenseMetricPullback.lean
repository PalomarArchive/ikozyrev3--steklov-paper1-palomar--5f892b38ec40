module

public import SteklovLean.SmoothRiemannianMetricPullback

@[expose] public section

/-! Exact metric pullback extends from a dense set by continuity of tensor sections. -/
noncomputable section
set_option autoImplicit false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.DenseMetricPullback
open SmoothRiemannianMetricPullback

/-- No boundary metric identity is supplied: smoothness and equality on a
dense set determine the pullback tensor everywhere. -/
theorem eq_of_dense {E H X E' H' Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace X] [T2Space X]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [IsManifold I ∞ X]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace Z] (I' : ModelWithCorners ℝ E' H')
    [ChartedSpace H' Z] [IsManifold I' ∞ Z]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : X → Type _))
    (G : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : Z → Type _))
    (j : X → Z) (hj : ContMDiff I I' ∞ j)
    (S : Set X) (hS : Dense S)
    (h : ∀ x ∈ S, metricPullbackInner (I := I) G j x = g.inner x) :
    ∀ x, metricPullbackInner (I := I) G j x = g.inner x := by
  have hp : ContMDiff I (I.prod 𝓘(ℝ,E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (metricPullbackInner (I := I) G j x)) :=
    contMDiffOn_univ.mp (contMDiffOn_metricPullbackInner (I := I) G j isOpen_univ hj.contMDiffOn (by simp))
  intro x
  let t := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : X => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hpx : TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
      (metricPullbackInner (I := I) G j x) ∈ t.source := t.mem_source.mpr hx
  have hgx : TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x) ∈ t.source :=
    t.mem_source.mpr hx
  have hpAt : ContinuousAt
      (fun y : X => t (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (metricPullbackInner (I := I) G j y))) x :=
    (t.toOpenPartialHomeomorph.continuousAt hpx).comp
      (f := fun y : X => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (metricPullbackInner (I := I) G j y))
      hp.continuous.continuousAt
  have hgAt : ContinuousAt
      (fun y : X => t (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g.inner y))) x :=
    (t.toOpenPartialHomeomorph.continuousAt hgx).comp
      (f := fun y : X => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g.inner y))
      g.contMDiff.continuous.continuousAt
  haveI : (𝓝[S] x).NeBot := mem_closure_iff_clusterPt.mp (hS x)
  have hevent : (fun y : X => t (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y
      (metricPullbackInner (I := I) G j y))) =ᶠ[𝓝[S] x]
      (fun y : X => t (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g.inner y))) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact congrArg (fun v => t (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y v)) (h y hy)
  have heq := tendsto_nhds_unique_of_eventuallyEq hpAt.continuousWithinAt hgAt.continuousWithinAt hevent
  exact TotalSpace.mk_injective x (t.toOpenPartialHomeomorph.injOn hpx hgx heq)

end SteklovLean.DenseMetricPullback

/-- info: 'SteklovLean.DenseMetricPullback.eq_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DenseMetricPullback.eq_of_dense
