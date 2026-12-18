module

public import SteklovLean.RiemannianSmoothGlobalGreen
public import SteklovLean.ConformalBoundaryMeasure
public import SteklovLean.ConformalSmoothNormalTrace
public import SteklovLean.FinitePunctureConformalHarmonicity

@[expose] public section

/-!
# The global Green identity with physical boundary term

This specializes the smooth finite-atlas Green theorem to the literal
two-dimensional half-space model and identifies both its intrinsic area
measure and boundary length measure with the named measures used by the
conformal article.
-/

open Bundle InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

namespace SteklovLean.PhysicalGlobalGreenBoundary

open SteklovLean
open SteklovLean.BoundaryInteriorAtlas
open SteklovLean.ConformalDirichletModelTransport
open SteklovLean.FinitePunctureConformalHarmonicity
open SteklovLean.FullChartIntrinsicFiniteGreen
open SteklovLean.RiemannianCoordinateLaplacian
open SteklovLean.RiemannianSmoothGreenBoundary

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The full first Green identity on the original physical surface, with
the literal Riemannian area, boundary length, and outward normal derivative. -/
theorem physical_global_green_boundary
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (hboundary : IsCompact ((𝓡∂ 2).boundary M))
    {u f : M → ℝ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f)
    (hfc : HasCompactSupport f) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞ Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable (fun q ↦ inner ℝ (ContGrad.grad (𝓡∂ 2) u q)
        (ContGrad.grad (𝓡∂ 2) f q))
      (riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) ∧
    Integrable (fun q ↦ intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g) u q * f q)
      (riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) ∧
    Integrable (fun q ↦
        ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
          (ContinuousLinearEquiv.refl ℝ Model2) g u q * f q)
      (ConformalBoundaryMeasure.measure (metricAtOne g) hboundary) ∧
    (∫ q, inner ℝ (ContGrad.grad (𝓡∂ 2) u q)
        (ContGrad.grad (𝓡∂ 2) f q)
      ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) =
      (∫ q, ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
          (ContinuousLinearEquiv.refl ℝ Model2) g u q * f q
        ∂ConformalBoundaryMeasure.measure (metricAtOne g) hboundary) -
      ∫ q, intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g) u q * f q
        ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) := by
  let e : Model2 ≃L[ℝ] Model2 := ContinuousLinearEquiv.refl ℝ Model2
  generalize hIdef : (𝓡∂ 2).transContinuousLinearEquiv e = I'
  have hI : I' = (𝓡∂ 2) := hIdef.symm.trans trans_refl_eq
  letI : IsManifold I' ∞ M := hI.symm ▸ (inferInstance : IsManifold (𝓡∂ 2) ∞ M)
  let g' : ContMDiffRiemannianMetric I' ∞ Model2
      (fun q : M ↦ TangentSpace I' q) := by
    cases hI.symm
    exact g
  have hu' : ContMDiff I' 𝓘(ℝ, ℝ) ∞ u := by cases hI; exact hu
  have hf' : ContMDiff I' 𝓘(ℝ, ℝ) 1 f := by cases hI; exact hf
  have hb' : IsCompact (I'.boundary M) := by cases hI; exact hboundary
  let gTrans : ContMDiffRiemannianMetric
      ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ Model2
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) := by
    cases hIdef
    exact g'
  have huTrans : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞ u := by
    cases hIdef
    exact hu'
  have hfTrans : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f := by
    cases hIdef
    exact hf'
  have hbTrans : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) := by
    cases hIdef
    exact hb'
  obtain ⟨C⟩ := exists_countableChartCover
    (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)
  have hres := RiemannianSmoothGlobalGreen.green e C gTrans hbTrans
    huTrans hfTrans hfc
  let gOne' : ContMDiffRiemannianMetric I' 1 Model2
      (fun q : M ↦ TangentSpace I' q) :=
    { g' with contMDiff := g'.contMDiff.of_le (by simp) }
  have hres' :
      letI : RiemannianBundle (fun q : M ↦ TangentSpace I' q) :=
        ⟨g'.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle Model2
          (fun q : M ↦ TangentSpace I' q) :=
        ⟨g'.inner, g'.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      letI : IsContMDiffRiemannianBundle I' ∞ Model2
          (fun q : M ↦ TangentSpace I' q) :=
        ⟨g'.inner, g'.contMDiff, fun _ _ _ ↦ rfl⟩
      Integrable (fun q ↦ inner ℝ (ContGrad.grad I' u q) (ContGrad.grad I' f q))
        (Pointwise.riemannianMeasure I'
          (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
          (FullChartAffineWeakJet.halfSpaceBasis e)) ∧
      Integrable (fun q ↦ intrinsicLaplacianOf I' gOne' u q * f q)
        (Pointwise.riemannianMeasure I'
          (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
          (FullChartAffineWeakJet.halfSpaceBasis e)) ∧
      Integrable (fun q ↦ ConformalSmoothNormalTrace.normalDerivativeRaw
          I' e g' u q * f q)
        (ConformalBoundaryMeasure.measureOf I' e hIdef.symm gOne' hb') ∧
      (∫ q, inner ℝ (ContGrad.grad I' u q) (ContGrad.grad I' f q)
        ∂Pointwise.riemannianMeasure I'
          (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
          (FullChartAffineWeakJet.halfSpaceBasis e)) =
        (∫ q, ConformalSmoothNormalTrace.normalDerivativeRaw I' e g' u q * f q
          ∂ConformalBoundaryMeasure.measureOf I' e hIdef.symm gOne' hb') -
        ∫ q, intrinsicLaplacianOf I' gOne' u q * f q
          ∂Pointwise.riemannianMeasure I'
            (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
            (FullChartAffineWeakJet.halfSpaceBasis e) := by
    cases hIdef
    have hgTrans : gTrans = g' := by rfl
    rw [hgTrans] at hres
    have hbTransEq : hbTrans = hb' := Subsingleton.elim _ _
    rw [hbTransEq] at hres
    letI : RiemannianBundle
        (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
      ⟨g'.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
      ⟨g'.inner, g'.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle
        ((𝓡∂ 2).transContinuousLinearEquiv e) 1 Model2
        (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
      ⟨g'.inner, g'.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
    have hlap (q : M) :
        RiemannianSmoothChartFlux.laplacianField
            ((𝓡∂ 2).transContinuousLinearEquiv e) u q =
          intrinsicLaplacianOf ((𝓡∂ 2).transContinuousLinearEquiv e)
            gOne' u q :=
      RiemannianCoordinateLaplacian.laplacianField_eq_intrinsicLaplacianOf
        _ gOne' (huTrans.of_le (by norm_num)) q
    rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C]
    simpa only [gTrans, gOne',
      FullChartIntrinsicFiniteGreen.intrinsicMeasure,
      RiemannianSmoothPhysicalGreen.metricC1,
      hlap,
      RiemannianSmoothGreenBoundary.normalReading,
      RiemannianBoundaryConormal.globalConormal,
      ConformalSmoothNormalTrace.normalDerivativeRaw] using hres
  cases hI
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have hg : g' = g := by rfl
  subst g'
  have hbasis : FullChartAffineWeakJet.halfSpaceBasis
      (ContinuousLinearEquiv.refl ℝ Model2) =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    ext i j
    simp [FullChartAffineWeakJet.halfSpaceBasis,
      EuclideanSpace.basisFun_apply]
  have hhaar : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.addHaar =
      (volume : Measure Model2) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume
  have hm : SteklovLean.Pointwise.riemannianMeasure (M := M) (𝓡∂ 2)
      (volume : Measure Model2) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis =
      riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis :=
    SteklovLean.eq_riemannianMeasure (𝓡∂ 2) volume
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis _
      (SteklovLean.Pointwise.riemannianMeasure_restrict (𝓡∂ 2) volume
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
  simpa only [e, hbasis, hhaar, hm, gOne', metricAtOne,
    ConformalBoundaryMeasure.measure] using hres'

end SteklovLean.PhysicalGlobalGreenBoundary

/-! Axiom audit. -/

/-- info: 'SteklovLean.PhysicalGlobalGreenBoundary.physical_global_green_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalGlobalGreenBoundary.physical_global_green_boundary
