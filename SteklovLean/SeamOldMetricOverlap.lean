module

public import SteklovLean.TransferredSeamMetric
public import SteklovLean.PhysicalCapOldOverlap

@[expose] public section

/-! Original Gauss coordinates imply attached seam/old metric agreement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.SeamOldMetricOverlap
abbrev Plane := ℝ × ℝ
open TransferredOriginalMetric SmoothRiemannianMetricPullback

/-- The half-space derivative becomes the ordinary derivative at a strict
old-side point. The original Gauss identity then gives equality on the actual
attached tangent bundle through the literal original-coordinate reading. -/
theorem agree {E H X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Z]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [IsManifold I ∞ X]
    [ChartedSpace Plane Z] [IsManifold 𝓘(ℝ,Plane) ∞ Z]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : X → Type _))
    (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (e : OpenPartialHomeomorph Plane Z)
    (heU : e.source ⊆ FlatCapFullFermiMetric.strip ε c)
    (he : e.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ Z)
    (a : OpenPartialHomeomorph X Plane) (A : OpenPartialHomeomorph Z Plane)
    (C : Plane → X)
    (hC : ContMDiffOn 𝓘(ℝ,Plane) I ∞ C (e.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))))
    (hread : ∀ p ∈ (e.trans A).source,
      p.1 < 0 ∧ C p ∈ a.source ∧ (e.trans A) p = a (C p))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hold : ∀ u ∈ Icc (-ε) 0, ∀ θ, φ (u,θ) ≠ 0)
    (hnew : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u,θ))
    (hGauss : ∀ p ∈ e.source, p.1 ≤ 0 → ∀ v w : Plane,
      g.inner (C p)
        (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ (univ : Set ℝ)) p v)
        (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ (univ : Set ℝ)) p w) =
      v.1*w.1 + φ p ^ 2 * v.2*w.2)
    {z : Z} (hzE : z ∈ e.target) (hzA : z ∈ A.source) :
    TransferredSeamMetric.inner ε c hε hc e φ hφ hold hnew z =
      localInner I a A g z := by
  have hp : e.symm z ∈ (e.trans A).source := by
    refine ⟨e.mapsTo_symm hzE,?_⟩
    change e (e.symm z) ∈ A.source
    rwa [e.right_inv hzE]
  have hneg := (hread _ hp).1
  have hn : Iic (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (e.symm z) := by
    apply Filter.mem_of_superset ((isOpen_Iio.preimage continuous_fst).mem_nhds hneg)
    intro p hp
    change p.1 < 0 at hp
    exact ⟨hp.le,mem_univ _⟩
  have hCm := (hC.contMDiffAt
    (Filter.inter_mem (e.open_source.mem_nhds hp.1) hn)).mdifferentiableAt (by simp)
  have hEm := (contMDiffAt_of_mem_maximalAtlas he hzE).mdifferentiableAt (by simp)
  have hfun : originalMap a A =ᶠ[𝓝 z] (C ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds hzE,A.open_source.mem_nhds hzA] with y hyE hyA
    have hpy : e.symm y ∈ (e.trans A).source := by
      refine ⟨e.mapsTo_symm hyE,?_⟩
      change e (e.symm y) ∈ A.source
      rwa [e.right_inv hyE]
    obtain ⟨_,hCa,hr⟩ := hread _ hpy
    change A (e (e.symm y)) = a (C (e.symm y)) at hr
    rw [e.right_inv hyE] at hr
    change a.symm (A y) = C (e.symm y)
    rw [hr,a.left_inv hCa]
  have hd := mfderiv_comp z hCm hEm
  have hd' : mfderiv 𝓘(ℝ,Plane) I (originalMap a A) z =
      (mfderiv 𝓘(ℝ,Plane) I C (e.symm z)).comp
        (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) e.symm z) :=
    hfun.mfderiv_eq.trans hd
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [TransferredSeamMetric.inner_apply ε c hε hc e heU he φ hφ hold hnew hzE]
  change _ = metricPullbackInner g (originalMap a A) z v w
  rw [metricPullbackInner_apply,hfun.eq_of_nhds,hd']
  have hh := hGauss (e.symm z) hp.1 hneg.le
    (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) e.symm z v)
    (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) e.symm z w)
  rw [mfderivWithin_of_mem_nhds hn] at hh
  rw [FlatCapFullFermiMetric.tensor_old φ c _ _ _ hneg.le]
  exact hh.symm
end SteklovLean.SeamOldMetricOverlap

/-- info: 'SteklovLean.SeamOldMetricOverlap.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SeamOldMetricOverlap.agree
