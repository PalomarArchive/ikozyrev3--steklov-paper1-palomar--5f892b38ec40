module

public import SteklovLean.TransferredChartTransition
public import SteklovLean.SmoothRiemannianMetricPullback

@[expose] public section

/-! Local original metric tensors in the installed transferred charts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.TransferredOriginalMetric
open SmoothRiemannianMetricPullback
abbrev Plane := ℝ × ℝ
variable {E H X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Z]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [IsManifold I ∞ X]
  [ChartedSpace Plane Z] [IsManifold 𝓘(ℝ,Plane) ∞ Z]
  (j : X → Z) (a : OpenPartialHomeomorph X Plane) (A : OpenPartialHomeomorph Z Plane)
  (hAs : A.source = j '' a.source) (hAt : A.target = a.target)
  (hAr : ∀ x ∈ a.source, A (j x) = a x)

/-- Retained source chart witnesses in a specified installed atlas. -/
def ChartDataAt (z : Z) : Prop :=
  ∃ a : OpenPartialHomeomorph X Plane, ∃ A : OpenPartialHomeomorph Z Plane,
    z ∈ A.source ∧ A ∈ atlas Plane Z ∧
    A.source = j '' a.source ∧ A.target = a.target ∧
    (∀ x ∈ a.source, A (j x) = a x) ∧
    ContMDiffOn I 𝓘(ℝ,Plane) ∞ a a.source ∧
    ContMDiffOn 𝓘(ℝ,Plane) I ∞ a.symm a.target

def originalMap : Z → X := a.symm ∘ A

include hAs hAt hAr in
/-- The map recovers the actual old point, independently of the chart chosen. -/
theorem originalMap_reading {z : Z} (hz : z ∈ A.source) :
    j (originalMap a A z) = z := by
  have h := TransferredChartTransition.inverse_reading j a A hAs hAt hAr (A.mapsTo hz)
  exact h.symm.trans (A.left_inv hz)

include hAt in
theorem originalMap_mem {z : Z} (hz : z ∈ A.source) : originalMap a A z ∈ a.source :=
  a.mapsTo_symm (hAt ▸ A.mapsTo hz)

variable (hA : A ∈ atlas Plane Z)
  (ha : ContMDiffOn I 𝓘(ℝ,Plane) ∞ a a.source)
  (hai : ContMDiffOn 𝓘(ℝ,Plane) I ∞ a.symm a.target)

include hAt hA hai in
theorem originalMap_smooth : ContMDiffOn 𝓘(ℝ,Plane) I ∞ (originalMap a A) A.source := by
  exact hai.comp (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hA))
    (fun z hz => hAt ▸ A.mapsTo hz)

include hAt hA ha hai in
/-- Nondegeneracy is derived from the two genuine smooth chart inverses. -/
theorem originalMap_deriv_injective {z : Z} (hz : z ∈ A.source) :
    Function.Injective (mfderiv 𝓘(ℝ,Plane) I (originalMap a A) z) := by
  have hma : a.MDifferentiable I 𝓘(ℝ,Plane) :=
    ⟨ha.mdifferentiableOn (by simp),hai.mdifferentiableOn (by simp)⟩
  have hmA : A.MDifferentiable 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) := mdifferentiable_of_mem_atlas hA
  exact (hmA.trans hma.symm).mfderiv_injective ⟨hz,by change A z ∈ a.target; rw [← hAt]; exact A.mapsTo hz⟩

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : X → Type _))

def localInner (z : Z) : TangentSpace 𝓘(ℝ,Plane) z →L[ℝ]
    TangentSpace 𝓘(ℝ,Plane) z →L[ℝ] ℝ :=
  metricPullbackInner g (originalMap a A) z

include hAt hA hai in
theorem localInner_smooth :
    ContMDiffOn 𝓘(ℝ,Plane) (𝓘(ℝ,Plane).prod 𝓘(ℝ,Plane →L[ℝ] Plane →L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (Plane →L[ℝ] Plane →L[ℝ] ℝ) z (localInner I a A g z)) A.source :=
  contMDiffOn_metricPullbackInner g (originalMap a A) A.open_source
    (originalMap_smooth I a A hAt hA hai) (by simp)

include hAt hA ha hai in
theorem localInner_pos {z : Z} (hz : z ∈ A.source)
    (v : TangentSpace 𝓘(ℝ,Plane) z) (hv : v ≠ 0) : 0 < localInner I a A g z v v :=
  metricPullbackInner_pos g (originalMap a A) z
    (originalMap_deriv_injective I a A hAt hA ha hai hz) v hv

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
  have hmA : A.MDifferentiable 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) := mdifferentiable_of_mem_atlas hA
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

include hAs hAt hAr in
/-- Independent original chart choices recover the same local metric on
an actual overlap, including equality of derivatives via equality of germs. -/
theorem localInner_agree (hj : Function.Injective j)
    (b : OpenPartialHomeomorph X Plane) (B : OpenPartialHomeomorph Z Plane)
    (hBs : B.source = j '' b.source) (hBt : B.target = b.target)
    (hBr : ∀ x ∈ b.source, B (j x) = b x)
    {z : Z} (hzA : z ∈ A.source) (hzB : z ∈ B.source) :
    localInner I a A g z = localInner I b B g z := by
  have he : originalMap a A =ᶠ[𝓝 z] originalMap b B := by
    filter_upwards [A.open_source.mem_nhds hzA,B.open_source.mem_nhds hzB] with y hyA hyB
    apply hj
    exact (originalMap_reading j a A hAs hAt hAr hyA).trans
      (originalMap_reading j b B hBs hBt hBr hyB).symm
  ext v w
  simp only [localInner,metricPullbackInner_apply]
  rw [he.eq_of_nhds,he.mfderiv_eq]
  rfl
/-- Retained geometric chart witnesses supply every local metric property
needed by open-cover descent, together with exact recovery of old points. -/
theorem local_metric_at {z : Z} (h : ChartDataAt I j z) :
    ∃ a : OpenPartialHomeomorph X Plane, ∃ A : OpenPartialHomeomorph Z Plane,
      z ∈ A.source ∧ A ∈ atlas Plane Z ∧
      (∀ y ∈ A.source, j (originalMap a A y) = y) ∧
      (∀ y ∈ A.source, ∀ v w, localInner I a A g y v w = localInner I a A g y w v) ∧
      (∀ y ∈ A.source, ∀ v, v ≠ 0 → 0 < localInner I a A g y v v) ∧
      (∀ y ∈ A.source, Bornology.IsVonNBounded ℝ
        {v : TangentSpace 𝓘(ℝ,Plane) y | localInner I a A g y v v < 1}) ∧
      ContMDiffOn 𝓘(ℝ,Plane) (𝓘(ℝ,Plane).prod 𝓘(ℝ,Plane →L[ℝ] Plane →L[ℝ] ℝ)) ∞
        (fun y => TotalSpace.mk' (Plane →L[ℝ] Plane →L[ℝ] ℝ) y (localInner I a A g y)) A.source := by
  obtain ⟨a,A,hz,hA,hAs,hAt,hAr,ha,hai⟩ := h
  exact ⟨a,A,hz,hA,
    fun _ hy => originalMap_reading j a A hAs hAt hAr hy,
    fun y _ v w => localInner_symm I a A g y v w,
    fun _ hy v hv => localInner_pos I a A hAt hA ha hai g hy v hv,
    fun _ hy => localInner_bounded I a A hAt hA ha hai g hy,
    localInner_smooth I a A hAt hA hai g⟩

end SteklovLean.TransferredOriginalMetric

/-- info: 'SteklovLean.TransferredOriginalMetric.localInner_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TransferredOriginalMetric.localInner_smooth
/-- info: 'SteklovLean.TransferredOriginalMetric.localInner_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TransferredOriginalMetric.localInner_pos
/-- info: 'SteklovLean.TransferredOriginalMetric.localInner_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TransferredOriginalMetric.localInner_agree

/-- info: 'SteklovLean.TransferredOriginalMetric.localInner_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TransferredOriginalMetric.localInner_bounded

/-- info: 'SteklovLean.TransferredOriginalMetric.local_metric_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TransferredOriginalMetric.local_metric_at
