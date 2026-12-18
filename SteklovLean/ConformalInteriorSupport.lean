module

public import SteklovLean.RiemannianInteriorSupport
public import SteklovLean.ConformalBoundaryEllipticEquation

@[expose] public section

/-! # Interior support openness with the original metric explicit -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalInteriorSupport
open ConformalDirichletModelTransport ConformalSmoothHarmonicSpace
open FinitePunctureConformalHarmonicity

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- Install the exact supplied metric for the intrinsic chart equation. -/
theorem support_mem_nhds
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 2))
    [IsManifold I ∞ M]
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace I q))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hlap : ∀ q, RiemannianCoordinateLaplacian.intrinsicLaplacianOf I
      { g with contMDiff := g.contMDiff.of_le (by simp) } f q = 0)
    (c : M) (hc : I.IsInteriorPoint c) (hcs : c ∈ tsupport f) : tsupport f ∈ 𝓝 c := by
  subst I
  letI : RiemannianBundle
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  apply RiemannianInteriorSupport.support_mem_nhds e hf _ c hc hcs
  intro q
  exact (RiemannianCoordinateLaplacian.laplacianField_eq_intrinsicLaplacianOf
    ((𝓡∂ 2).transContinuousLinearEquiv e)
    { g with contMDiff := g.contMDiff.of_le (by simp) } (hf.of_le (by simp)) q).trans (hlap q)

variable [IsManifold (𝓡∂ 2) ∞ M]

/-- The literal intrinsic harmonic carrier has relatively open support at
all interior points, with no model equation or uniqueness assumption. -/
theorem support_mem_nhds_of_harmonic
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (u : smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
    (c : M) (hc : (𝓡∂ 2).IsInteriorPoint c) (hcs : c ∈ tsupport u.1) :
    tsupport u.1 ∈ 𝓝 c :=
  support_mem_nhds (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ _) trans_refl_eq.symm
    g u.property.1 u.property.2 c hc hcs

end SteklovLean.ConformalInteriorSupport

/-- info: 'SteklovLean.ConformalInteriorSupport.support_mem_nhds_of_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalInteriorSupport.support_mem_nhds_of_harmonic
