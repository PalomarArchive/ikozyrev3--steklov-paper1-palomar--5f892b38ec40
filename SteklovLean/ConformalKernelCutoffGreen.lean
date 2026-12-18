module

public import SteklovLean.ConformalCompactCoreCutoff
public import SteklovLean.ConformalPhysicalInteractionMap
public import SteklovLean.ConformalDirichletModelTransport
public import SteklovLean.ExplicitMetricFiniteGreen
public import SteklovLean.CovariantHessianProduct

@[expose] public section

/-!
# A genuine compact-cutoff Green identity for the article kernel

The harmonic functions in the conformal article need not have compact
support. We multiply either one by the compact-core cutoff constructed from
the standing end geometry and apply the genuine global first Green identity.
Antisymmetrizing the two resulting identities gives the bulk identity needed
to compare the physical end flux with the symplectic pairing of asymptotic
coefficients.

No Green formula, exhaustion limit, or flux identity is assumed here.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalKernelCutoffGreen

open BoundaryInteriorAtlas
open ConformalArticleAsymptoticExtraction
open ConformalCompactCoreCutoff
open ConformalDirichletModelTransport
open ConformalPhysicalInteractionMap
open ConformalSmoothHarmonicSpace
open ExplicitMetricFiniteGreen
open FinitePunctureConformalHarmonicity
open FullChartIntrinsicFiniteGreen
open RiemannianCoordinateLaplacian

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The identity Euclidean model equivalence used by the Green API. -/
abbrev identityEquiv : Model2 ≃L[ℝ] Model2 :=
  ContinuousLinearEquiv.refl ℝ Model2

/-- The model in which the existing explicit-metric Green theorem is stated.
It is propositionally equal to the article's standard half-space model. -/
abbrev greenModel : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2) :=
  (𝓡∂ 2).transContinuousLinearEquiv identityEquiv

instance greenModel_isManifold : IsManifold greenModel ∞ M := by
  simpa only [greenModel, identityEquiv, trans_refl_eq] using
    (inferInstance : IsManifold (𝓡∂ 2) ∞ M)

/-- The transported metric together with the exact compatibility of its
intrinsic Laplacian.  Packaging the equality with the metric avoids an opaque
dependent cast through the tangent-bundle instances. -/
structure GreenMetricTransport
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) where
  metric : ContMDiffRiemannianMetric greenModel 1 Model2
    (fun q : M ↦ TangentSpace greenModel q)
  laplacian_eq : ∀ (u : M → ℝ) q,
    intrinsicLaplacianOf greenModel metric u q =
      intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne G.metric) u q

def greenMetricTransport
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) : GreenMetricTransport G := by
  let e : Model2 ≃L[ℝ] Model2 := identityEquiv
  generalize hIdef : (𝓡∂ 2).transContinuousLinearEquiv e = I'
  have hI : I' = (𝓡∂ 2) :=
    hIdef.symm.trans trans_refl_eq
  letI : IsManifold I' ∞ M :=
    hI.symm ▸ (inferInstance : IsManifold (𝓡∂ 2) ∞ M)
  let g' : ContMDiffRiemannianMetric I' 1 Model2
      (fun q : M ↦ TangentSpace I' q) := by
    cases hI.symm
    exact metricAtOne G.metric
  have hlap' : ∀ (u : M → ℝ) q,
      intrinsicLaplacianOf I' g' u q =
        intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne G.metric) u q := by
    cases hI
    intro u q
    rfl
  let gTrans : ContMDiffRiemannianMetric
      ((𝓡∂ 2).transContinuousLinearEquiv e) 1 Model2
      (fun q : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) q) := by
    cases hIdef
    exact g'
  have hlapTrans : ∀ (u : M → ℝ) q,
      intrinsicLaplacianOf ((𝓡∂ 2).transContinuousLinearEquiv e)
          gTrans u q =
        intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne G.metric) u q := by
    cases hIdef
    exact hlap'
  exact ⟨gTrans, hlapTrans⟩

/-- The physical metric in the presentation required by the Green API. -/
def greenMetric {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    ContMDiffRiemannianMetric greenModel 1 Model2
      (fun q : M ↦ TangentSpace greenModel q) :=
  (greenMetricTransport G).metric

theorem greenMetric_laplacian_eq
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : M → ℝ) (q : M) :
    intrinsicLaplacianOf greenModel (greenMetric G) u q =
      intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne G.metric) u q :=
  (greenMetricTransport G).laplacian_eq u q

/-- First Green identity for a physical harmonic field and the compactly
supported product of the article cutoff with another kernel field. -/
theorem green_coreCutoff_mul
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : KernelSpace order G) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace greenModel q) :=
      ⟨(greenMetric G).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace greenModel q) :=
      ⟨(greenMetric G).inner,
        (greenMetric G).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle greenModel 1 Model2
        (fun q : M ↦ TangentSpace greenModel q) :=
      ⟨(greenMetric G).inner,
        (greenMetric G).contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable
        (fun q ↦ inner ℝ (ContGrad.grad greenModel u.1 q)
          (ContGrad.grad greenModel
            (fun x ↦ coreCutoff G.standing x * v.1 x) q))
        (intrinsicMeasure identityEquiv) ∧
      (∫ q, inner ℝ (ContGrad.grad greenModel u.1 q)
          (ContGrad.grad greenModel
            (fun x ↦ coreCutoff G.standing x * v.1 x) q)
          ∂(intrinsicMeasure identityEquiv)) = 0 := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace greenModel q) :=
    ⟨(greenMetric G).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace greenModel q) :=
    ⟨(greenMetric G).inner,
      (greenMetric G).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle greenModel 1 Model2
      (fun q : M ↦ TangentSpace greenModel q) :=
    ⟨(greenMetric G).inner,
      (greenMetric G).contMDiff, fun _ _ _ ↦ rfl⟩
  have hu := (mem_paperZeroBoundaryKernel_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) u.1).mp u.property
  have hv := (mem_paperZeroBoundaryKernel_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) v.1).mp v.property
  have huSmooth : ContMDiff greenModel 𝓘(ℝ, ℝ) ∞ u.1 := by
    simpa only [greenModel, identityEquiv, trans_refl_eq] using hu.1
  have hvSmooth : ContMDiff greenModel 𝓘(ℝ, ℝ) ∞ v.1 := by
    simpa only [greenModel, identityEquiv, trans_refl_eq] using hv.1
  have huHarm : ∀ q, intrinsicLaplacianOf greenModel (greenMetric G) u.1 q = 0 := by
    intro q
    rw [greenMetric_laplacian_eq]
    exact hu.2.1 q
  have hvZero : ∀ q, greenModel.IsBoundaryPoint q → v.1 q = 0 := by
    intro q hq
    exact hv.2.2.2 q (by
      simpa only [ModelWithCorners.boundary, Set.mem_ofPred_eq, greenModel,
        identityEquiv, trans_refl_eq] using hq)
  have hboundary : IsCompact (greenModel.boundary M) := by
    simpa only [greenModel, identityEquiv, trans_refl_eq] using
      G.standing.core_compact.of_isClosed_subset
        ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
        G.standing.boundary_subset_core
  have hcutoffSmooth : ContMDiff greenModel 𝓘(ℝ, ℝ) ∞
      (coreCutoff G.standing) := by
    simpa only [greenModel, identityEquiv, trans_refl_eq] using
      contMDiff_coreCutoff G.standing G.chart_smooth
  have htestSmooth : ContMDiff greenModel 𝓘(ℝ, ℝ) ∞
      (fun x ↦ coreCutoff G.standing x * v.1 x) :=
    hcutoffSmooth.mul hvSmooth
  have htestZero : ∀ q, greenModel.IsBoundaryPoint q →
      coreCutoff G.standing q * v.1 q = 0 := by
    intro q hq
    rw [hvZero q hq, mul_zero]
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover
    (M := M) greenModel
  obtain ⟨hint, -, hgreen⟩ :=
    ExplicitMetricFiniteGreen.global_green_zeroBoundary
      identityEquiv C (greenMetric G) hboundary (huSmooth.of_le (by norm_num))
      htestSmooth (hasCompactSupport_coreCutoff_mul G.standing v.1)
      htestZero
  refine ⟨hint, ?_⟩
  rw [hgreen]
  simp only [huHarm, zero_mul, integral_zero, neg_zero]

/-- Antisymmetrizing the two genuine first Green identities gives a zero
bulk pairing for any two fields in the literal article kernel. -/
theorem antisymmetric_coreCutoff_green
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : KernelSpace order G) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace greenModel q) :=
      ⟨(greenMetric G).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace greenModel q) :=
      ⟨(greenMetric G).inner,
        (greenMetric G).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle greenModel 1 Model2
        (fun q : M ↦ TangentSpace greenModel q) :=
      ⟨(greenMetric G).inner,
        (greenMetric G).contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable
        (fun q ↦ inner ℝ (ContGrad.grad greenModel u.1 q)
            (ContGrad.grad greenModel
              (fun x ↦ coreCutoff G.standing x * v.1 x) q) -
          inner ℝ (ContGrad.grad greenModel v.1 q)
            (ContGrad.grad greenModel
              (fun x ↦ coreCutoff G.standing x * u.1 x) q))
        (intrinsicMeasure identityEquiv) ∧
      (∫ q, (inner ℝ (ContGrad.grad greenModel u.1 q)
            (ContGrad.grad greenModel
              (fun x ↦ coreCutoff G.standing x * v.1 x) q) -
          inner ℝ (ContGrad.grad greenModel v.1 q)
            (ContGrad.grad greenModel
              (fun x ↦ coreCutoff G.standing x * u.1 x) q))
          ∂(intrinsicMeasure identityEquiv)) = 0 := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace greenModel q) :=
    ⟨(greenMetric G).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace greenModel q) :=
    ⟨(greenMetric G).inner,
      (greenMetric G).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle greenModel 1 Model2
      (fun q : M ↦ TangentSpace greenModel q) :=
    ⟨(greenMetric G).inner,
      (greenMetric G).contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨huInt, huZero⟩ := green_coreCutoff_mul order G u v
  obtain ⟨hvInt, hvZero⟩ := green_coreCutoff_mul order G v u
  refine ⟨huInt.sub hvInt, ?_⟩
  rw [integral_sub huInt hvInt, huZero, hvZero, sub_self]

/-- After the product rule, the symmetric gradient-gradient terms cancel.
Thus the global Green identity is supported precisely where the compact-core
cutoff changes along the ends.  This is the form which can be converted to
the physical cylindrical cut flux. -/
theorem cutoffGradient_flux_integral_eq_zero
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : KernelSpace order G) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace greenModel q) :=
      ⟨(greenMetric G).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace greenModel q) :=
      ⟨(greenMetric G).inner,
        (greenMetric G).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle greenModel 1 Model2
        (fun q : M ↦ TangentSpace greenModel q) :=
      ⟨(greenMetric G).inner,
        (greenMetric G).contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable
        (fun q ↦ v.1 q * inner ℝ (ContGrad.grad greenModel u.1 q)
            (ContGrad.grad greenModel (coreCutoff G.standing) q) -
          u.1 q * inner ℝ (ContGrad.grad greenModel v.1 q)
            (ContGrad.grad greenModel (coreCutoff G.standing) q))
        (intrinsicMeasure identityEquiv) ∧
      (∫ q, (v.1 q * inner ℝ (ContGrad.grad greenModel u.1 q)
            (ContGrad.grad greenModel (coreCutoff G.standing) q) -
          u.1 q * inner ℝ (ContGrad.grad greenModel v.1 q)
            (ContGrad.grad greenModel (coreCutoff G.standing) q))
          ∂(intrinsicMeasure identityEquiv)) = 0 := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace greenModel q) :=
    ⟨(greenMetric G).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace greenModel q) :=
    ⟨(greenMetric G).inner,
      (greenMetric G).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle greenModel 1 Model2
      (fun q : M ↦ TangentSpace greenModel q) :=
    ⟨(greenMetric G).inner,
      (greenMetric G).contMDiff, fun _ _ _ ↦ rfl⟩
  have hu := (mem_paperZeroBoundaryKernel_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) u.1).mp u.property
  have hv := (mem_paperZeroBoundaryKernel_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) v.1).mp v.property
  have huSmooth : ContMDiff greenModel 𝓘(ℝ, ℝ) ∞ u.1 := by
    simpa only [greenModel, identityEquiv, trans_refl_eq] using hu.1
  have hvSmooth : ContMDiff greenModel 𝓘(ℝ, ℝ) ∞ v.1 := by
    simpa only [greenModel, identityEquiv, trans_refl_eq] using hv.1
  have hcutoffSmooth : ContMDiff greenModel 𝓘(ℝ, ℝ) ∞
      (coreCutoff G.standing) := by
    simpa only [greenModel, identityEquiv, trans_refl_eq] using
      contMDiff_coreCutoff G.standing G.chart_smooth
  have huDiff := huSmooth.mdifferentiable (by simp)
  have hvDiff := hvSmooth.mdifferentiable (by simp)
  have hcutoffDiff := hcutoffSmooth.mdifferentiable (by simp)
  have heq (q : M) :
      inner ℝ (ContGrad.grad greenModel u.1 q)
          (ContGrad.grad greenModel
            (fun x ↦ coreCutoff G.standing x * v.1 x) q) -
        inner ℝ (ContGrad.grad greenModel v.1 q)
          (ContGrad.grad greenModel
            (fun x ↦ coreCutoff G.standing x * u.1 x) q) =
      v.1 q * inner ℝ (ContGrad.grad greenModel u.1 q)
          (ContGrad.grad greenModel (coreCutoff G.standing) q) -
        u.1 q * inner ℝ (ContGrad.grad greenModel v.1 q)
          (ContGrad.grad greenModel (coreCutoff G.standing) q) := by
    rw [CovariantHessianProduct.grad_mul greenModel hcutoffDiff hvDiff q,
      CovariantHessianProduct.grad_mul greenModel hcutoffDiff huDiff q]
    simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (ContGrad.grad greenModel v.1 q)
      (ContGrad.grad greenModel u.1 q)]
    ring
  obtain ⟨hint, hzero⟩ := antisymmetric_coreCutoff_green order G u v
  refine ⟨hint.congr (Filter.Eventually.of_forall fun q ↦ heq q), ?_⟩
  calc
    (∫ q, (v.1 q * inner ℝ (ContGrad.grad greenModel u.1 q)
          (ContGrad.grad greenModel (coreCutoff G.standing) q) -
        u.1 q * inner ℝ (ContGrad.grad greenModel v.1 q)
          (ContGrad.grad greenModel (coreCutoff G.standing) q))
        ∂(intrinsicMeasure identityEquiv)) =
        ∫ q, (inner ℝ (ContGrad.grad greenModel u.1 q)
            (ContGrad.grad greenModel
              (fun x ↦ coreCutoff G.standing x * v.1 x) q) -
          inner ℝ (ContGrad.grad greenModel v.1 q)
            (ContGrad.grad greenModel
              (fun x ↦ coreCutoff G.standing x * u.1 x) q))
          ∂(intrinsicMeasure identityEquiv) := by
            exact MeasureTheory.integral_congr_ae
              (Filter.Eventually.of_forall fun q ↦ (heq q).symm)
    _ = 0 := hzero

end SteklovLean.ConformalKernelCutoffGreen

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalKernelCutoffGreen.antisymmetric_coreCutoff_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalKernelCutoffGreen.antisymmetric_coreCutoff_green
