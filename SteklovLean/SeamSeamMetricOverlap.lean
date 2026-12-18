module

public import SteklovLean.TransferredSeamMetric
public import SteklovLean.SeamMetricTransition

@[expose] public section

/-! Agreement of the attached tensors from two charts of the same periodic seam. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Topology
namespace SteklovLean.SeamSeamMetricOverlap
open PhysicalCapSeamMap
abbrev Plane := ℝ × ℝ

/-- The common physical seam map forces agreement on the attached tangent
bundle; the transition isometry is derived from its periodic fibers. -/
theorem agree {Z : Type*} [TopologicalSpace Z] [ChartedSpace Plane Z]
    [IsManifold 𝓘(ℝ,Plane) ∞ Z] {r η : ℝ}
    (Φ : Domain r η → Z)
    (hΦ : ∀ p q : Domain r η, Φ p = Φ q →
      p.val.1 = q.val.1 ∧ (p.val.2 : AddCircle (2*Real.pi)) = q.val.2)
    (e f : OpenPartialHomeomorph Plane Z)
    (heD : e.source ⊆ Domain r η) (hfD : f.source ⊆ Domain r η)
    (heRead : ∀ q : Domain r η, q.val ∈ e.source → e q.val = Φ q)
    (hfRead : ∀ q : Domain r η, q.val ∈ f.source → f q.val = Φ q)
    (ε δ c : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hc : 0 < c)
    (heU : e.source ⊆ FlatCapFullFermiMetric.strip ε c)
    (hfU : f.source ⊆ FlatCapFullFermiMetric.strip δ c)
    (he : e.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ Z)
    (hf : f.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ Z)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ u θ, φ (u,θ+2*Real.pi) = φ (u,θ))
    (holdE : ∀ u ∈ Icc (-ε) 0, ∀ θ, φ (u,θ) ≠ 0)
    (holdF : ∀ u ∈ Icc (-δ) 0, ∀ θ, φ (u,θ) ≠ 0)
    (hnew : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u,θ))
    {z : Z} (hzE : z ∈ e.target) (hzF : z ∈ f.target) :
    TransferredSeamMetric.inner ε c hε hc e φ hφ holdE hnew z =
      TransferredSeamMetric.inner δ c hδ hc f φ hφ holdF hnew z := by
  let T : Plane → Plane := fun p => f.symm (e p)
  have hp : e.symm z ∈ (e.trans f.symm).source := by
    refine ⟨e.mapsTo_symm hzE,?_⟩
    change e (e.symm z) ∈ f.target
    rwa [e.right_inv hzE]
  have hE := (contMDiffAt_of_mem_maximalAtlas he hzE).mdifferentiableAt (by simp)
  have hF := (contMDiffAt_of_mem_maximalAtlas hf hzF).mdifferentiableAt (by simp)
  have hEi := ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
    (e.open_source.mem_nhds (e.mapsTo_symm hzE))).mdifferentiableAt (by simp)
  have hT : MDifferentiableAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) T (e.symm z) := by
    apply MDifferentiableAt.comp _ ?_ hEi
    change MDifferentiableAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) f.symm (e (e.symm z))
    simpa only [e.right_inv hzE] using hF
  have hfun : (T ∘ e.symm) =ᶠ[𝓝 z] f.symm := by
    filter_upwards [e.open_target.mem_nhds hzE] with y hy
    change f.symm (e (e.symm y)) = f.symm y
    rw [e.right_inv hy]
  have hd := mfderiv_comp z hT hE
  have hd' : mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) f.symm z =
      (fderiv ℝ T (e.symm z)).comp (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) e.symm z) := by
    refine hfun.mfderiv_eq.symm.trans ?_
    rw [hd, mfderiv_eq_fderiv]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [TransferredSeamMetric.inner_apply ε c hε hc e heU he φ hφ holdE hnew hzE,
    TransferredSeamMetric.inner_apply δ c hδ hc f hfU hf φ hφ holdF hnew hzF,hd']
  have hh := SeamMetricTransition.preserves_tensor Φ hΦ e f heD hfD heRead hfRead
    φ c hper hp (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) e.symm z v)
    (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) e.symm z w)
  rw [e.right_inv hzE] at hh
  exact hh.symm
end SteklovLean.SeamSeamMetricOverlap

/-- info: 'SteklovLean.SeamSeamMetricOverlap.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SeamSeamMetricOverlap.agree
