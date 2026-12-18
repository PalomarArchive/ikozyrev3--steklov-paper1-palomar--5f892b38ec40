module

public import SteklovLean.TransferredOriginalMetric

@[expose] public section

/-! Smooth original inclusion and metric pullback in transferred interior charts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.TransferredOriginalInclusion
open TransferredOriginalMetric SmoothRiemannianMetricPullback
variable {E H X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Z]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [IsManifold I ∞ X]
  [ChartedSpace Plane Z] [IsManifold 𝓘(ℝ,Plane) ∞ Z]
  (j : X → Z) (a : OpenPartialHomeomorph X Plane) (A : OpenPartialHomeomorph Z Plane)
  (hAs : A.source = j '' a.source) (hAt : A.target = a.target)
  (hAr : ∀ x ∈ a.source, A (j x) = a x)
  (hA : A ∈ atlas Plane Z)
  (ha : ContMDiffOn I 𝓘(ℝ,Plane) ∞ a a.source)
  (hai : ContMDiffOn 𝓘(ℝ,Plane) I ∞ a.symm a.target)
include hAs hAr hA ha in
/-- Smoothness of the inclusion follows from its literal expression through
the two original and attached charts. -/
theorem smooth_at {x : X} (hx : x ∈ a.source) : ContMDiffAt I 𝓘(ℝ,Plane) ∞ j x := by
  have hsource (y : X) (hy : y ∈ a.source) : j y ∈ A.source := hAs ▸ ⟨y,hy,rfl⟩
  have hread (y : X) (hy : y ∈ a.source) : j y = A.symm (a y) := by
    rw [← hAr y hy,A.left_inv (hsource y hy)]
  have ht : a x ∈ A.target := by rw [← hAr x hx]; exact A.mapsTo (hsource x hx)
  have hInv := (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ,Plane)) (IsManifold.subset_maximalAtlas (n := ∞) hA)).contMDiffAt
    (A.open_target.mem_nhds ht)
  apply (hInv.comp x (ha.contMDiffAt (a.open_source.mem_nhds hx))).congr_of_eventuallyEq
  filter_upwards [a.open_source.mem_nhds hx] with y hy
  exact hread y hy

include hAs hAt hAr hA ha hai in
/-- Exact inverse differentiation cancels the chart recovery map, turning
local transferred-metric agreement into the original metric pullback. -/
theorem pullback_at
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : X → Type _))
    (G : ContMDiffRiemannianMetric 𝓘(ℝ,Plane) ∞ Plane (TangentSpace 𝓘(ℝ,Plane) : Z → Type _))
    (hG : ∀ z ∈ A.source, G.inner z = localInner I a A g z)
    {x : X} (hx : x ∈ a.source) : metricPullbackInner G j x = g.inner x := by
  have hj := smooth_at I j a A hAs hAr hA ha hx
  have hjx : j x ∈ A.source := hAs ▸ ⟨x,hx,rfl⟩
  have hm := (originalMap_smooth I a A hAt hA hai).contMDiffAt (A.open_source.mem_nhds hjx)
  have heq : (originalMap a A ∘ j) =ᶠ[𝓝 x] id := by
    filter_upwards [a.open_source.mem_nhds hx] with y hy
    change a.symm (A (j y)) = y
    rw [hAr y hy,a.left_inv hy]
  have hd := mfderiv_comp x (hm.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  have hid : (mfderiv 𝓘(ℝ,Plane) I (originalMap a A) (j x)).comp
      (mfderiv I 𝓘(ℝ,Plane) j x) = ContinuousLinearMap.id ℝ E := by
    rw [← hd,heq.mfderiv_eq,mfderiv_id]
    ext v; rfl
  have hpoint : originalMap a A (j x) = x := heq.eq_of_nhds
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [metricPullbackInner_apply,hG _ hjx]
  change metricPullbackInner g (originalMap a A) (j x) _ _ = _
  rw [metricPullbackInner_apply]
  have hv := congrArg (fun L => L v) hid
  have hw := congrArg (fun L => L w) hid
  change mfderiv 𝓘(ℝ,Plane) I (originalMap a A) (j x) (mfderiv I 𝓘(ℝ,Plane) j x v) = v at hv
  change mfderiv 𝓘(ℝ,Plane) I (originalMap a A) (j x) (mfderiv I 𝓘(ℝ,Plane) j x w) = w at hw
  rw [hv,hw,hpoint]
end SteklovLean.TransferredOriginalInclusion

/-- info: 'SteklovLean.TransferredOriginalInclusion.pullback_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TransferredOriginalInclusion.pullback_at
