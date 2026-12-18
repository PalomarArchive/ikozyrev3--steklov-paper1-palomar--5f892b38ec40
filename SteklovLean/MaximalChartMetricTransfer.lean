module

public import SteklovLean.TransferredOriginalMetric

@[expose] public section

/-! Metric transfer through arbitrary maximal-atlas charts, including restrictions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.MaximalChartMetricTransfer
open TransferredOriginalMetric SmoothRiemannianMetricPullback
variable {E H X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Z]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [IsManifold I ∞ X]
  [ChartedSpace Plane Z] [IsManifold 𝓘(ℝ,Plane) ∞ Z]
  (a : OpenPartialHomeomorph X Plane) (A : OpenPartialHomeomorph Z Plane)
  (hAt : A.target = a.target)

variable (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ Z)
  (ha : ContMDiffOn I 𝓘(ℝ,Plane) ∞ a a.source)
  (hai : ContMDiffOn 𝓘(ℝ,Plane) I ∞ a.symm a.target)

include hAt hA hai in
theorem map_smooth : ContMDiffOn 𝓘(ℝ,Plane) I ∞ (originalMap a A) A.source := by
  exact hai.comp (contMDiffOn_of_mem_maximalAtlas hA)
    (fun z hz => hAt ▸ A.mapsTo hz)

include hAt hA ha hai in
/-- Nondegeneracy is derived from the two genuine smooth chart inverses. -/
theorem map_deriv_injective {z : Z} (hz : z ∈ A.source) :
    Function.Injective (mfderiv 𝓘(ℝ,Plane) I (originalMap a A) z) := by
  have hma : a.MDifferentiable I 𝓘(ℝ,Plane) :=
    ⟨ha.mdifferentiableOn (by simp),hai.mdifferentiableOn (by simp)⟩
  have hmA : A.MDifferentiable 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hA).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hA).mdifferentiableOn (by simp)⟩
  exact (hmA.trans hma.symm).mfderiv_injective ⟨hz,by change A z ∈ a.target; rw [← hAt]; exact A.mapsTo hz⟩

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : X → Type _))

include hAt hA hai in
theorem localInner_smooth :
    ContMDiffOn 𝓘(ℝ,Plane) (𝓘(ℝ,Plane).prod 𝓘(ℝ,Plane →L[ℝ] Plane →L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (Plane →L[ℝ] Plane →L[ℝ] ℝ) z (localInner I a A g z)) A.source :=
  contMDiffOn_metricPullbackInner g (originalMap a A) A.open_source
    (map_smooth I a A hAt hA hai) (by simp)

include hAt hA ha hai in
theorem localInner_pos {z : Z} (hz : z ∈ A.source)
    (v : TangentSpace 𝓘(ℝ,Plane) z) (hv : v ≠ 0) : 0 < localInner I a A g z v v :=
  metricPullbackInner_pos g (originalMap a A) z
    (map_deriv_injective I a A hAt hA ha hai hz) v hv

theorem localInner_symm (z : Z) (v w : TangentSpace 𝓘(ℝ,Plane) z) :
    localInner I a A g z v w = localInner I a A g z w v :=
  metricPullbackInner_symm g (originalMap a A) z v w

include hAt hA ha hai in
/-- The unit ball stays bounded because the chart differential has a
continuous linear left inverse; no uniform global lower bound is assumed. -/
theorem localInner_bounded {z : Z} (hz : z ∈ A.source) :
    Bornology.IsVonNBounded ℝ
      {v : TangentSpace 𝓘(ℝ,Plane) z | localInner I a A g z v v < 1} := by
  let L : Plane →L[ℝ] E := mfderiv 𝓘(ℝ,Plane) I (originalMap a A) z
  have hma : a.MDifferentiable I 𝓘(ℝ,Plane) :=
    ⟨ha.mdifferentiableOn (by simp),hai.mdifferentiableOn (by simp)⟩
  have hmA : A.MDifferentiable 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hA).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hA).mdifferentiableOn (by simp)⟩
  let eL := (hmA.trans hma.symm).mfderiv
    ⟨hz,by change A z ∈ a.target; rw [← hAt]; exact A.mapsTo hz⟩
  let Linv := eL.symm.toContinuousLinearMap
  have hLinv (v : Plane) : Linv (L v) = v := eL.symm_apply_apply v
  apply Bornology.IsVonNBounded.subset _ ((g.isVonNBounded (originalMap a A z)).image Linv)
  intro v hv
  refine ⟨L v,?_,hLinv v⟩
  change localInner I a A g z v v < 1 at hv
  have heq : localInner I a A g z v v = g.inner (originalMap a A z) (L v) (L v) :=
    metricPullbackInner_apply g (originalMap a A) z v v
  change g.inner (originalMap a A z) (L v) (L v) < 1
  rwa [heq] at hv

end SteklovLean.MaximalChartMetricTransfer

/-- info: 'SteklovLean.MaximalChartMetricTransfer.localInner_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MaximalChartMetricTransfer.localInner_smooth
/-- info: 'SteklovLean.MaximalChartMetricTransfer.localInner_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MaximalChartMetricTransfer.localInner_bounded
