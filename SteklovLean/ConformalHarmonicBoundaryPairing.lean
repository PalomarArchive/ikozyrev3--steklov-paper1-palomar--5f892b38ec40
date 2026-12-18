module

public import SteklovLean.PhysicalGlobalGreenBoundary
public import SteklovLean.ConformalKernelCutoffPhysicalGreen
public import SteklovLean.ConformalEndCutoffFluxIntegral

@[expose] public section

/-!
# Boundary Green pairing and asymptotic symplectic data

The compact cutoff argument is carried out for one arbitrary admissible
harmonic field and one zero-boundary kernel field.  Its end contribution is
the already computed coefficient Wronskian, while its physical boundary
contribution is the genuine outward normal pairing.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

open Bundle Filter InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalHarmonicBoundaryPairing

open ConformalArticleAsymptoticExtraction
open ConformalCompactCoreCutoff
open ConformalEndCutoffFluxIntegral
open ConformalKernelCutoffPhysicalGreen
open ConformalPhysicalInteractionMap
open ConformalSmoothHarmonicSpace
open ConformalVariableOrderAsymptoticData
open CovariantHessianProduct
open FinitePunctureConformalHarmonicity
open FinitePunctureStandingGeometry
open PhysicalGlobalGreenBoundary
open RiemannianCoordinateLaplacian

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

def mixedFluxDensity
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G)
    (v : HarmonicSpace order G) (q : M) : ℝ :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  v.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
      (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q) -
    u.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
      (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q)

private theorem grad_coreCutoff_eq_zero_of_mem_core
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    [RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q)]
    [IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q)]
    {q : M} (hq : q ∈ G.standing.core) :
    ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q = 0 := by
  have hev := coreCutoff_eventuallyEq_one_of_mem_core G.standing hq
  have hmf : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ)
      (coreCutoff G.standing) q = 0 := by
    have hone : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun _ : M ↦ (1 : ℝ)) q = 0 :=
      mfderiv_const («I» := (𝓡∂ 2)) (I' := 𝓘(ℝ, ℝ)) (c := (1 : ℝ)) (x := q)
    rw [hev.mfderiv_eq, hone, ContinuousLinearMap.comp_zero]
  have hmvf : mvfderiv (𝓡∂ 2) (coreCutoff G.standing) q = 0 := by
    show (NormedSpace.fromTangentSpace (coreCutoff G.standing q)).toContinuousLinearMap
        ∘L (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (coreCutoff G.standing) q) = 0
    rw [hmf]
    simp
  unfold ContGrad.grad
  rw [hmvf]
  exact LinearEquiv.map_zero _

private theorem mixedFluxDensity_eq_zero_of_mem_core
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G)
    {q : M} (hq : q ∈ G.standing.core) :
    mixedFluxDensity order G u v q = 0 := by
  letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  unfold mixedFluxDensity
  rw [grad_coreCutoff_eq_zero_of_mem_core G hq]
  simp

/-- Antisymmetrizing the zero-boundary and full Green identities leaves the
negative of the physical boundary normal pairing. -/
theorem integral_mixedFluxDensity_eq_neg_boundary
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G)
    (v : KernelSpace order G) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Integrable (mixedFluxDensity order G u (kernelToHarmonic order G v))
      (riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) ∧
    (∫ q, mixedFluxDensity order G u (kernelToHarmonic order G v) q
      ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) =
      -∫ q, ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
          (ContinuousLinearEquiv.refl ℝ Model2) G.metric v.1 q * u.1 q
        ∂ConformalBoundaryMeasure.measure (metricAtOne G.metric)
          (G.standing.core_compact.of_isClosed_subset
            ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
            G.standing.boundary_subset_core) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨G.metric.inner, G.metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let μR := riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let hb : IsCompact ((𝓡∂ 2).boundary M) :=
    G.standing.core_compact.of_isClosed_subset
      ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
      G.standing.boundary_subset_core
  let ν := ConformalBoundaryMeasure.measure (metricAtOne G.metric) hb
  let normal := ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
    (ContinuousLinearEquiv.refl ℝ Model2) G.metric
  have hu := (mem_paperHarmonicSpace_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) u.1).mp u.property
  have hv := (mem_paperZeroBoundaryKernel_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) v.1).mp v.property
  have hcutoffSmooth := contMDiff_coreCutoff G.standing G.chart_smooth
  have htestSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ coreCutoff G.standing x * u.1 x) :=
    hcutoffSmooth.mul hu.1
  obtain ⟨hAuInt, hAuZero⟩ :=
    physical_green_coreCutoff_mul_harmonic_kernel order G u v
  obtain ⟨hWInt, -, hWBoundary, hWGreen⟩ :=
    physical_global_green_boundary G.metric hb hv.1
      (htestSmooth.of_le (by norm_num))
      (hasCompactSupport_coreCutoff_mul G.standing u.1)
  have hvHarm : ∀ q,
      intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne G.metric) v.1 q = 0 := hv.2.1
  have hboundaryEq :
      (fun q ↦ normal v.1 q * (coreCutoff G.standing q * u.1 q)) =ᵐ[ν]
        (fun q ↦ normal v.1 q * u.1 q) := by
    filter_upwards [ConformalBoundaryMeasure.ae_mem_boundary
      (metricAtOne G.metric) hb] with q hq
    rw [coreCutoff_eq_one_on_boundary G.standing hq, one_mul]
  have hWGreen' :
      (∫ q, inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * u.1 x) q) ∂μR) =
        ∫ q, normal v.1 q * u.1 q ∂ν := by
    calc
      (∫ q, inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * u.1 x) q) ∂μR) =
          (∫ q, normal v.1 q * (coreCutoff G.standing q * u.1 q) ∂ν) -
            ∫ q, intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne G.metric)
              v.1 q * (coreCutoff G.standing q * u.1 q) ∂μR := by
        convert hWGreen using 1 <;> rfl
      _ = ∫ q, normal v.1 q * (coreCutoff G.standing q * u.1 q) ∂ν := by
        simp only [hvHarm, zero_mul, integral_zero, sub_zero]
      _ = ∫ q, normal v.1 q * u.1 q ∂ν := integral_congr_ae hboundaryEq
  have huDiff := hu.1.mdifferentiable (by simp)
  have hvDiff := hv.1.mdifferentiable (by simp)
  have hcutoffDiff := hcutoffSmooth.mdifferentiable (by simp)
  have hvval : (kernelToHarmonic order G v).1 = v.1 := rfl
  have heq (q : M) :
      inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * v.1 x) q) -
        inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * u.1 x) q) =
        mixedFluxDensity order G u (kernelToHarmonic order G v) q := by
    rw [grad_mul (𝓡∂ 2) hcutoffDiff hvDiff q,
      grad_mul (𝓡∂ 2) hcutoffDiff huDiff q]
    unfold mixedFluxDensity
    simp only [hvval, inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (ContGrad.grad (𝓡∂ 2) v.1 q)
      (ContGrad.grad (𝓡∂ 2) u.1 q)]
    ring
  have hdiffInt := hAuInt.sub hWInt
  refine ⟨hdiffInt.congr (Filter.Eventually.of_forall heq), ?_⟩
  calc
    (∫ q, mixedFluxDensity order G u (kernelToHarmonic order G v) q ∂μR) =
        ∫ q, (inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * v.1 x) q) -
          inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * u.1 x) q)) ∂μR := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ (heq q).symm)
    _ = (∫ q, inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * v.1 x) q) ∂μR) -
          ∫ q, inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * u.1 x) q) ∂μR :=
      integral_sub hAuInt hWInt
    _ = -(∫ q, normal v.1 q * u.1 q ∂ν) := by
      rw [hAuZero, hWGreen']
      ring

/-- For two arbitrary admissible harmonic fields, the cutoff flux is exactly
the antisymmetric physical boundary form appearing in the article. -/
theorem integral_mixedFluxDensity_eq_boundaryForm
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Integrable (mixedFluxDensity order G u v)
      (riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) ∧
    Integrable (fun q ↦
        v.1 q * ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
            (ContinuousLinearEquiv.refl ℝ Model2) G.metric u.1 q -
          u.1 q * ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
            (ContinuousLinearEquiv.refl ℝ Model2) G.metric v.1 q)
      (ConformalBoundaryMeasure.measure (metricAtOne G.metric)
        (G.standing.core_compact.of_isClosed_subset
          ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
          G.standing.boundary_subset_core)) ∧
    (∫ q, mixedFluxDensity order G u v q
      ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) =
      ∫ q, (v.1 q * ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
            (ContinuousLinearEquiv.refl ℝ Model2) G.metric u.1 q -
          u.1 q * ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
            (ContinuousLinearEquiv.refl ℝ Model2) G.metric v.1 q)
        ∂ConformalBoundaryMeasure.measure (metricAtOne G.metric)
          (G.standing.core_compact.of_isClosed_subset
            ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
            G.standing.boundary_subset_core) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨G.metric.inner, G.metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let μR := riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let hb : IsCompact ((𝓡∂ 2).boundary M) :=
    G.standing.core_compact.of_isClosed_subset
      ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
      G.standing.boundary_subset_core
  let ν := ConformalBoundaryMeasure.measure (metricAtOne G.metric) hb
  let normal := ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
    (ContinuousLinearEquiv.refl ℝ Model2) G.metric
  have hu := (mem_paperHarmonicSpace_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) u.1).mp u.property
  have hv := (mem_paperHarmonicSpace_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) v.1).mp v.property
  have hcutoffSmooth := contMDiff_coreCutoff G.standing G.chart_smooth
  have htestUSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ coreCutoff G.standing x * u.1 x) := hcutoffSmooth.mul hu.1
  have htestVSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ coreCutoff G.standing x * v.1 x) := hcutoffSmooth.mul hv.1
  obtain ⟨huInt, -, huBoundaryCut, huGreen⟩ :=
    physical_global_green_boundary G.metric hb hu.1
      (htestVSmooth.of_le (by norm_num))
      (hasCompactSupport_coreCutoff_mul G.standing v.1)
  obtain ⟨hvInt, -, hvBoundaryCut, hvGreen⟩ :=
    physical_global_green_boundary G.metric hb hv.1
      (htestUSmooth.of_le (by norm_num))
      (hasCompactSupport_coreCutoff_mul G.standing u.1)
  have huBoundaryEq :
      (fun q ↦ normal u.1 q * (coreCutoff G.standing q * v.1 q)) =ᵐ[ν]
        (fun q ↦ normal u.1 q * v.1 q) := by
    filter_upwards [ConformalBoundaryMeasure.ae_mem_boundary
      (metricAtOne G.metric) hb] with q hq
    rw [coreCutoff_eq_one_on_boundary G.standing hq, one_mul]
  have hvBoundaryEq :
      (fun q ↦ normal v.1 q * (coreCutoff G.standing q * u.1 q)) =ᵐ[ν]
        (fun q ↦ normal v.1 q * u.1 q) := by
    filter_upwards [ConformalBoundaryMeasure.ae_mem_boundary
      (metricAtOne G.metric) hb] with q hq
    rw [coreCutoff_eq_one_on_boundary G.standing hq, one_mul]
  have huBoundary : Integrable (fun q ↦ normal u.1 q * v.1 q) ν :=
    huBoundaryCut.congr huBoundaryEq
  have hvBoundary : Integrable (fun q ↦ normal v.1 q * u.1 q) ν :=
    hvBoundaryCut.congr hvBoundaryEq
  have huGreen' :
      (∫ q, inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * v.1 x) q) ∂μR) =
        ∫ q, normal u.1 q * v.1 q ∂ν := by
    calc
      _ = (∫ q, normal u.1 q * (coreCutoff G.standing q * v.1 q) ∂ν) -
          ∫ q, intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne G.metric)
            u.1 q * (coreCutoff G.standing q * v.1 q) ∂μR := by
        convert huGreen using 1 <;> rfl
      _ = ∫ q, normal u.1 q * (coreCutoff G.standing q * v.1 q) ∂ν := by
        simp only [hu.2.1, zero_mul, integral_zero, sub_zero]
      _ = ∫ q, normal u.1 q * v.1 q ∂ν := integral_congr_ae huBoundaryEq
  have hvGreen' :
      (∫ q, inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * u.1 x) q) ∂μR) =
        ∫ q, normal v.1 q * u.1 q ∂ν := by
    calc
      _ = (∫ q, normal v.1 q * (coreCutoff G.standing q * u.1 q) ∂ν) -
          ∫ q, intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne G.metric)
            v.1 q * (coreCutoff G.standing q * u.1 q) ∂μR := by
        convert hvGreen using 1 <;> rfl
      _ = ∫ q, normal v.1 q * (coreCutoff G.standing q * u.1 q) ∂ν := by
        simp only [hv.2.1, zero_mul, integral_zero, sub_zero]
      _ = ∫ q, normal v.1 q * u.1 q ∂ν := integral_congr_ae hvBoundaryEq
  have huDiff := hu.1.mdifferentiable (by simp)
  have hvDiff := hv.1.mdifferentiable (by simp)
  have hcutoffDiff := hcutoffSmooth.mdifferentiable (by simp)
  have heq (q : M) :
      inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * v.1 x) q) -
        inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * u.1 x) q) =
        mixedFluxDensity order G u v q := by
    rw [grad_mul (𝓡∂ 2) hcutoffDiff hvDiff q,
      grad_mul (𝓡∂ 2) hcutoffDiff huDiff q]
    unfold mixedFluxDensity
    simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (ContGrad.grad (𝓡∂ 2) v.1 q)
      (ContGrad.grad (𝓡∂ 2) u.1 q)]
    ring
  have hfluxInt := (huInt.sub hvInt).congr (Filter.Eventually.of_forall heq)
  have hboundaryInt : Integrable
      (fun q ↦ v.1 q * normal u.1 q - u.1 q * normal v.1 q) ν := by
    apply (huBoundary.sub hvBoundary).congr
    exact Filter.Eventually.of_forall (fun q ↦ by simp only [Pi.sub_apply]; ring)
  refine ⟨hfluxInt, hboundaryInt, ?_⟩
  calc
    (∫ q, mixedFluxDensity order G u v q ∂μR) =
        ∫ q, (inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * v.1 x) q) -
          inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * u.1 x) q)) ∂μR := by
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun q ↦ (heq q).symm)
    _ =
        (∫ q, inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * v.1 x) q) ∂μR) -
          ∫ q, inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * u.1 x) q) ∂μR :=
      integral_sub huInt hvInt
    _ = (∫ q, normal u.1 q * v.1 q ∂ν) -
          ∫ q, normal v.1 q * u.1 q ∂ν := by rw [huGreen', hvGreen']
    _ = ∫ q, (normal u.1 q * v.1 q - normal v.1 q * u.1 q) ∂ν := by
      rw [integral_sub huBoundary hvBoundary]
    _ = ∫ q, (v.1 q * normal u.1 q - u.1 q * normal v.1 q) ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun q ↦ by ring)

/-- The asymptotic symplectic pairing with a zero-boundary mode is exactly
its physical boundary normal pairing against the other harmonic field. -/
theorem omega_eq_boundaryPairing
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (u : HarmonicSpace order G) (v : KernelSpace order G) :
    omega J order (asymptoticDataMap order G u)
        (asymptoticDataMap order G (kernelToHarmonic order G v)) =
      ∫ q, ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
          (ContinuousLinearEquiv.refl ℝ Model2) G.metric v.1 q * u.1 q
        ∂ConformalBoundaryMeasure.measure (metricAtOne G.metric)
          (G.standing.core_compact.of_isClosed_subset
            ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
            G.standing.boundary_subset_core) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let μR := riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let hb : IsCompact ((𝓡∂ 2).boundary M) :=
    G.standing.core_compact.of_isClosed_subset
      ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
      G.standing.boundary_subset_core
  let ν := ConformalBoundaryMeasure.measure (metricAtOne G.metric) hb
  let normal := ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
    (ContinuousLinearEquiv.refl ℝ Model2) G.metric
  obtain ⟨hint, hglobal⟩ := integral_mixedFluxDensity_eq_neg_boundary order G u v
  have hcoreMeas : MeasurableSet G.standing.core :=
    G.standing.core_compact.isClosed.measurableSet
  have hcorezero : (∫ q in G.standing.core,
      mixedFluxDensity order G u (kernelToHarmonic order G v) q ∂μR) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hcoreMeas] with q hq
    exact mixedFluxDensity_eq_zero_of_mem_core order G u
      (kernelToHarmonic order G v) hq
  have hsplit := integral_add_compl hcoreMeas hint
  have hcompl : (∫ q in G.standing.coreᶜ,
      mixedFluxDensity order G u (kernelToHarmonic order G v) q ∂μR) =
      -(∫ q, normal v.1 q * u.1 q ∂ν) := by
    linarith [hglobal]
  have hends :
      (∫ q in ⋃ l, (p l).source,
        mixedFluxDensity order G u (kernelToHarmonic order G v) q ∂μR) =
        ∑ l, ∫ q in (p l).source,
          mixedFluxDensity order G u (kernelToHarmonic order G v) q ∂μR := by
    apply integral_iUnion_fintype
    · intro l
      exact (p l).open_source.measurableSet
    · intro l k hlk
      exact G.standing.source_disjoint hlk
    · intro l
      exact hint.integrableOn
  have hsum :
      (∑ l, ∫ q in (p l).source,
        mixedFluxDensity order G u (kernelToHarmonic order G v) q ∂μR) =
        -(∫ q, normal v.1 q * u.1 q ∂ν) := by
    rw [← hends, ← G.standing.outside_core_eq]
    exact hcompl
  have hvval : (kernelToHarmonic order G v).1 = v.1 := rfl
  have hend (l : J) :
      (∫ q in (p l).source,
        mixedFluxDensity order G u (kernelToHarmonic order G v) q ∂μR) =
      -(2 * Real.pi *
        (dotProduct (principalCoefficientMap order G u l)
            (regularCoefficientMap order G (kernelToHarmonic order G v) l) -
          dotProduct (regularCoefficientMap order G u l)
            (principalCoefficientMap order G (kernelToHarmonic order G v) l))) := by
    simpa only [mixedFluxDensity, hvval] using
      integral_physicalAntisymmetricDensity_end_eq_neg_coefficients
        G u (kernelToHarmonic order G v) l (horder l)
  rw [Finset.sum_congr rfl (fun l _ ↦ hend l)] at hsum
  simp only [omega_apply, pairing, asymptoticDataMap_fst,
    asymptoticDataMap_snd]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  simpa only [Finset.sum_neg_distrib, neg_inj] using hsum

/-- The compact-cutoff flux of two arbitrary admissible harmonic fields is
the negative of their explicit asymptotic symplectic pairing. -/
theorem integral_mixedFluxDensity_eq_neg_omega
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (u v : HarmonicSpace order G) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (∫ q, mixedFluxDensity order G u v q
      ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) =
      -omega J order (asymptoticDataMap order G u)
        (asymptoticDataMap order G v) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let μR := riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  obtain ⟨hint, -, -⟩ := integral_mixedFluxDensity_eq_boundaryForm order G u v
  have hcoreMeas : MeasurableSet G.standing.core :=
    G.standing.core_compact.isClosed.measurableSet
  have hcorezero : (∫ q in G.standing.core,
      mixedFluxDensity order G u v q ∂μR) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hcoreMeas] with q hq
    exact mixedFluxDensity_eq_zero_of_mem_core order G u v hq
  have hsplit := integral_add_compl hcoreMeas hint
  have hcompl : (∫ q in G.standing.coreᶜ,
      mixedFluxDensity order G u v q ∂μR) =
      ∫ q, mixedFluxDensity order G u v q ∂μR := by
    linarith
  have hends :
      (∫ q in ⋃ l, (p l).source, mixedFluxDensity order G u v q ∂μR) =
        ∑ l, ∫ q in (p l).source, mixedFluxDensity order G u v q ∂μR := by
    apply integral_iUnion_fintype
    · intro l
      exact (p l).open_source.measurableSet
    · intro l k hlk
      exact G.standing.source_disjoint hlk
    · intro l
      exact hint.integrableOn
  have hsum :
      (∑ l, ∫ q in (p l).source, mixedFluxDensity order G u v q ∂μR) =
        ∫ q, mixedFluxDensity order G u v q ∂μR := by
    rw [← hends, ← G.standing.outside_core_eq]
    exact hcompl
  have hend (l : J) :
      (∫ q in (p l).source, mixedFluxDensity order G u v q ∂μR) =
      -(2 * Real.pi *
        (dotProduct (principalCoefficientMap order G u l)
            (regularCoefficientMap order G v l) -
          dotProduct (regularCoefficientMap order G u l)
            (principalCoefficientMap order G v l))) := by
    simpa only [mixedFluxDensity] using
      integral_physicalAntisymmetricDensity_end_eq_neg_coefficients
        G u v l (horder l)
  rw [Finset.sum_congr rfl (fun l _ ↦ hend l)] at hsum
  simp only [omega_apply, pairing, asymptoticDataMap_fst,
    asymptoticDataMap_snd]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  simpa only [Finset.sum_neg_distrib] using hsum.symm

/-- The exact boundary formula of Proposition `prop:A_symplectic` for two
arbitrary fields in the article's admissible harmonic space. -/
theorem boundaryForm_eq_neg_omega
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (u v : HarmonicSpace order G) :
    (∫ q, (v.1 q * ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
          (ContinuousLinearEquiv.refl ℝ Model2) G.metric u.1 q -
        u.1 q * ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
          (ContinuousLinearEquiv.refl ℝ Model2) G.metric v.1 q)
      ∂ConformalBoundaryMeasure.measure (metricAtOne G.metric)
        (G.standing.core_compact.of_isClosed_subset
          ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
          G.standing.boundary_subset_core)) =
      -omega J order (asymptoticDataMap order G u)
        (asymptoticDataMap order G v) := by
  obtain ⟨hint, -, hboundary⟩ :=
    integral_mixedFluxDensity_eq_boundaryForm order G u v
  exact hboundary.symm.trans
    (integral_mixedFluxDensity_eq_neg_omega order G horder u v)

end SteklovLean.ConformalHarmonicBoundaryPairing

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalHarmonicBoundaryPairing.omega_eq_boundaryPairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalHarmonicBoundaryPairing.omega_eq_boundaryPairing

/-- info: 'SteklovLean.ConformalHarmonicBoundaryPairing.boundaryForm_eq_neg_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalHarmonicBoundaryPairing.boundaryForm_eq_neg_omega
