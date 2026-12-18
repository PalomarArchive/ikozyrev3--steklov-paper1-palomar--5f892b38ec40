module

public import SteklovLean.TransferredSeamMetric
public import SteklovLean.TransferredCapMetric
public import SteklovLean.PhysicalCapCartesianTransition

@[expose] public section

/-! The actual seam and cap local tensors agree via their proved Cartesian reading. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.SeamCapMetricOverlap
abbrev Plane := ℝ × ℝ
abbrev Cartesian := WithLp 2 Plane
open FlatCapFullWarping FlatCapFermiSeamMetric ChartLinearCoordinates
variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace Plane Z] [IsManifold 𝓘(ℝ,Plane) ∞ Z]

/-- The coordinate reading, rather than an assumed tensor identity, gives
agreement on the attached tangent bundle by equality of germs and the chain rule. -/
theorem agree (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (e : OpenPartialHomeomorph Plane Z)
    (heU : e.source ⊆ FlatCapFullFermiMetric.strip ε c)
    (he : e.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ Z)
    (A : OpenPartialHomeomorph Z Cartesian)
    (hAt : A.target = Metric.ball 0 (outerRadius c))
    (hA : changeCoordinates A capCoordinates ∈ atlas Plane Z)
    (hread : ∀ p ∈ (e.trans A).source, (e.trans A) p = fermiToCartesian c p)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ u θ, φ (u,θ+2*Real.pi) = φ (u,θ))
    (hold : ∀ u ∈ Icc (-ε) 0, ∀ θ, φ (u,θ) ≠ 0)
    (hnew : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u,θ))
    {z : Z} (hzE : z ∈ e.target) (hzA : z ∈ A.source) :
    TransferredSeamMetric.inner ε c hε hc e φ hφ hold hnew z =
      TransferredCapMetric.inner c hc A φ hφ hper hnew z := by
  have hfun : (A : Z → Cartesian) =ᶠ[𝓝 z] (fermiToCartesian c ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds hzE,A.open_source.mem_nhds hzA] with y hyE hyA
    have hp : e.symm y ∈ (e.trans A).source := by
      refine ⟨e.mapsTo_symm hyE,?_⟩
      change e (e.symm y) ∈ A.source
      rwa [e.right_inv hyE]
    have hh := hread (e.symm y) hp
    change A (e (e.symm y)) = fermiToCartesian c (e.symm y) at hh
    rwa [e.right_inv hyE] at hh
  have hs := (contMDiffAt_of_mem_maximalAtlas he hzE).mdifferentiableAt (by simp)
  have hF : ContDiff ℝ ∞ (fermiToCartesian c) := CartesianSeamInverse.contDiff_toCartesian (outerRadius c)
  have hd := mfderiv_comp z (hF.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hs
  have hder : mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Cartesian) A z =
      (fderiv ℝ (fermiToCartesian c) (e.symm z)).comp
        (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) e.symm z) := by
    refine hfun.mfderiv_eq.trans ?_
    rw [hd, mfderiv_eq_fderiv]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [TransferredSeamMetric.inner_apply ε c hε hc e heU he φ hφ hold hnew hzE,
    TransferredCapMetric.inner_apply c hc A hAt hA φ hφ hper hnew hzA,
    hfun.eq_of_nhds,hder]
  exact (FlatCapFullFermiMetric.cartesian_pullback φ c hper (e.symm z)
    (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) e.symm z v)
    (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) e.symm z w)
    (heU (e.mapsTo_symm hzE)).1.2).symm
end SteklovLean.SeamCapMetricOverlap

/-- info: 'SteklovLean.SeamCapMetricOverlap.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SeamCapMetricOverlap.agree
