module

public import SteklovLean.ConformalKernelCutoffGreen

@[expose] public section

/-!
# The global Green identity in the literal physical model

The finite-atlas Green theorem is formulated through a transported model and
its pointwise intrinsic measure.  This module specializes it to the standard
two-dimensional half-space model and identifies that measure with the named
physical Riemannian measure used elsewhere in the conformal article.
-/

open Bundle InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
namespace SteklovLean.PhysicalGlobalGreen
open SteklovLean
open SteklovLean.BoundaryInteriorAtlas
open SteklovLean.ConformalDirichletModelTransport
open SteklovLean.ExplicitMetricFiniteGreen
open SteklovLean.FullChartIntrinsicFiniteGreen
open SteklovLean.RiemannianCoordinateLaplacian
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

theorem physical_global_green_zeroBoundary
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (hboundary : IsCompact ((𝓡∂ 2).boundary M))
    {u f : M → ℝ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 u)
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hfc : HasCompactSupport f)
    (hfzero : ∀ q, (𝓡∂ 2).IsBoundaryPoint q → f q = 0) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable (fun q ↦ inner ℝ (ContGrad.grad (𝓡∂ 2) u q)
        (ContGrad.grad (𝓡∂ 2) f q))
      (riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) ∧
    Integrable (fun q ↦ intrinsicLaplacianOf (𝓡∂ 2) g u q * f q)
      (riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) ∧
    (∫ q, inner ℝ (ContGrad.grad (𝓡∂ 2) u q)
        (ContGrad.grad (𝓡∂ 2) f q)
      ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) =
      -∫ q, intrinsicLaplacianOf (𝓡∂ 2) g u q * f q
        ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) := by
  let e : Model2 ≃L[ℝ] Model2 := ContinuousLinearEquiv.refl ℝ Model2
  generalize hIdef : (𝓡∂ 2).transContinuousLinearEquiv e = I'
  have hI : I' = (𝓡∂ 2) := hIdef.symm.trans trans_refl_eq
  letI : IsManifold I' ∞ M := hI.symm ▸ (inferInstance : IsManifold (𝓡∂ 2) ∞ M)
  let g' : ContMDiffRiemannianMetric I' 1 Model2
      (fun q : M ↦ TangentSpace I' q) := by
    cases hI.symm
    exact g
  have hu' : ContMDiff I' 𝓘(ℝ, ℝ) 2 u := by cases hI; exact hu
  have hf' : ContMDiff I' 𝓘(ℝ, ℝ) ∞ f := by cases hI; exact hf
  have hb' : IsCompact (I'.boundary M) := by cases hI; exact hboundary
  have hz' : ∀ q, I'.IsBoundaryPoint q → f q = 0 := by cases hI; exact hfzero
  let gTrans : ContMDiffRiemannianMetric
      ((𝓡∂ 2).transContinuousLinearEquiv e) 1 Model2
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) := by
    cases hIdef
    exact g'
  have huTrans : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 u := by
    cases hIdef; exact hu'
  have hfTrans : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞ f := by
    cases hIdef; exact hf'
  have hbTrans : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) := by
    cases hIdef; exact hb'
  have hzTrans : ∀ q, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint q → f q = 0 := by
    cases hIdef; exact hz'
  obtain ⟨C⟩ := exists_countableChartCover
    (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)
  have hres := global_green_zeroBoundary e C gTrans hbTrans huTrans hfTrans hfc hzTrans
  have hres' :
      letI : RiemannianBundle (fun q : M ↦ TangentSpace I' q) :=
        ⟨g'.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle Model2
          (fun q : M ↦ TangentSpace I' q) :=
        ⟨g'.inner, g'.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      letI : IsContMDiffRiemannianBundle I' 1 Model2
          (fun q : M ↦ TangentSpace I' q) :=
        ⟨g'.inner, g'.contMDiff, fun _ _ _ ↦ rfl⟩
      Integrable (fun q ↦ inner ℝ (ContGrad.grad I' u q) (ContGrad.grad I' f q))
        (Pointwise.riemannianMeasure I'
          (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
          (FullChartAffineWeakJet.halfSpaceBasis e)) ∧
      Integrable (fun q ↦ intrinsicLaplacianOf I' g' u q * f q)
        (Pointwise.riemannianMeasure I'
          (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
          (FullChartAffineWeakJet.halfSpaceBasis e)) ∧
      (∫ q, inner ℝ (ContGrad.grad I' u q) (ContGrad.grad I' f q)
        ∂Pointwise.riemannianMeasure I'
          (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
          (FullChartAffineWeakJet.halfSpaceBasis e)) =
        -∫ q, intrinsicLaplacianOf I' g' u q * f q
          ∂Pointwise.riemannianMeasure I'
            (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
            (FullChartAffineWeakJet.halfSpaceBasis e) := by
    cases hIdef
    exact hres
  cases hI
  have hg : g' = g := by rfl
  have hb : FullChartAffineWeakJet.halfSpaceBasis e =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    ext i j
    simp [FullChartAffineWeakJet.halfSpaceBasis, e,
      EuclideanSpace.basisFun_apply]
  rw [hg, hb] at hres'
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have hhaar : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.addHaar =
      (volume : Measure Model2) := by
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume
  have hm : SteklovLean.Pointwise.riemannianMeasure (M := M) (𝓡∂ 2)
      (volume : Measure Model2) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis =
      riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis :=
    SteklovLean.eq_riemannianMeasure (𝓡∂ 2) volume
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis _
      (SteklovLean.Pointwise.riemannianMeasure_restrict (𝓡∂ 2) volume
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
  simpa only [hhaar, hm] using hres'
end SteklovLean.PhysicalGlobalGreen

/-! Axiom audit. -/

/-- info: 'SteklovLean.PhysicalGlobalGreen.physical_global_green_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalGlobalGreen.physical_global_green_zeroBoundary
