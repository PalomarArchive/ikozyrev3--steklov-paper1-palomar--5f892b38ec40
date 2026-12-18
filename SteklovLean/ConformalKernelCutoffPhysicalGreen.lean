module

public import SteklovLean.PhysicalGlobalGreen
public import SteklovLean.ConformalKernelCutoffGreen

@[expose] public section

/-!
# The compact-cutoff Green identity in the physical article model

This file restates the global Green argument directly in the standard
half-space model and with the physical Riemannian measure used by the end
integration theorem.  It closes the model/measure interface between the
global compact-cutoff identity and the exact flux computation on each end.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open Bundle InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalKernelCutoffPhysicalGreen

open ConformalArticleAsymptoticExtraction
open ConformalCompactCoreCutoff
open ConformalPhysicalInteractionMap
open ConformalSmoothHarmonicSpace
open CovariantHessianProduct
open FinitePunctureConformalHarmonicity
open PhysicalGlobalGreen
open RiemannianCoordinateLaplacian

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- First Green identity for a physical harmonic field and the compactly
supported product of the article cutoff with another kernel field, stated in
the literal physical model and measure. -/
theorem physical_green_coreCutoff_mul_harmonic_kernel
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G) (v : KernelSpace order G) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable
        (fun q ↦ inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * v.1 x) q))
        (riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) ∧
      (∫ q, inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * v.1 x) q)
          ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) = 0 := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff, fun _ _ _ ↦ rfl⟩
  have hu := (mem_paperHarmonicSpace_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) u.1).mp u.property
  have hv := (mem_paperZeroBoundaryKernel_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) v.1).mp v.property
  have huHarm : ∀ q,
      intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne G.metric) u.1 q = 0 := hu.2.1
  have hvZero : ∀ q, (𝓡∂ 2).IsBoundaryPoint q → v.1 q = 0 := hv.2.2.2
  have hboundary : IsCompact ((𝓡∂ 2).boundary M) :=
    G.standing.core_compact.of_isClosed_subset
      ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
      G.standing.boundary_subset_core
  have hcutoffSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (coreCutoff G.standing) :=
    contMDiff_coreCutoff G.standing G.chart_smooth
  have htestSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ coreCutoff G.standing x * v.1 x) :=
    hcutoffSmooth.mul hv.1
  have htestZero : ∀ q, (𝓡∂ 2).IsBoundaryPoint q →
      coreCutoff G.standing q * v.1 q = 0 := by
    intro q hq
    rw [hvZero q hq, mul_zero]
  obtain ⟨hint, -, hgreen⟩ := physical_global_green_zeroBoundary
    (metricAtOne G.metric) hboundary (hu.1.of_le (by norm_num))
    htestSmooth (hasCompactSupport_coreCutoff_mul G.standing v.1) htestZero
  refine ⟨hint, ?_⟩
  rw [hgreen]
  simp only [huHarm, zero_mul, integral_zero, neg_zero]

/-- Kernel specialization of the mixed harmonic/kernel Green identity. -/
theorem physical_green_coreCutoff_mul
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : KernelSpace order G) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable
        (fun q ↦ inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * v.1 x) q))
        (riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) ∧
      (∫ q, inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * v.1 x) q)
          ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) = 0 := by
  have huval : (kernelToHarmonic order G u).1 = u.1 := rfl
  simpa only [huval] using
    physical_green_coreCutoff_mul_harmonic_kernel order G
      (kernelToHarmonic order G u) v

/-- Antisymmetrizing the two physical first Green identities gives a zero
bulk pairing for any two fields in the literal article kernel. -/
theorem physical_antisymmetric_coreCutoff_green
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : KernelSpace order G) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable
        (fun q ↦ inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * v.1 x) q) -
          inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * u.1 x) q))
        (riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) ∧
      (∫ q, (inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * v.1 x) q) -
          inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * u.1 x) q))
          ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) = 0 := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨huInt, huZero⟩ := physical_green_coreCutoff_mul order G u v
  obtain ⟨hvInt, hvZero⟩ := physical_green_coreCutoff_mul order G v u
  refine ⟨huInt.sub hvInt, ?_⟩
  rw [integral_sub huInt hvInt, huZero, hvZero, sub_self]

/-- The global compact-cutoff flux identity in exactly the physical model and
measure used by the endwise flux formula. -/
theorem physical_cutoffGradient_flux_integral_eq_zero
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : KernelSpace order G) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Integrable
        (fun q ↦ v.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
            (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q) -
          u.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
            (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q))
        (riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) ∧
      (∫ q, (v.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
            (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q) -
          u.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
            (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q))
          ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) = 0 := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff, fun _ _ _ ↦ rfl⟩
  have hu := (mem_paperZeroBoundaryKernel_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) u.1).mp u.property
  have hv := (mem_paperZeroBoundaryKernel_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) v.1).mp v.property
  have huDiff := hu.1.mdifferentiable (by simp)
  have hvDiff := hv.1.mdifferentiable (by simp)
  have hcutoffDiff :=
    (contMDiff_coreCutoff G.standing G.chart_smooth).mdifferentiable (by simp)
  have heq (q : M) :
      inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * v.1 x) q) -
        inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
          (ContGrad.grad (𝓡∂ 2)
            (fun x ↦ coreCutoff G.standing x * u.1 x) q) =
      v.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
          (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q) -
        u.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
          (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q) := by
    rw [grad_mul (𝓡∂ 2) hcutoffDiff hvDiff q,
      grad_mul (𝓡∂ 2) hcutoffDiff huDiff q]
    simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (ContGrad.grad (𝓡∂ 2) v.1 q)
      (ContGrad.grad (𝓡∂ 2) u.1 q)]
    ring
  obtain ⟨hint, hzero⟩ := physical_antisymmetric_coreCutoff_green order G u v
  refine ⟨hint.congr (Filter.Eventually.of_forall fun q ↦ heq q), ?_⟩
  calc
    (∫ q, (v.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
          (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q) -
        u.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
          (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q))
        ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) =
        ∫ q, (inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * v.1 x) q) -
          inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
            (ContGrad.grad (𝓡∂ 2)
              (fun x ↦ coreCutoff G.standing x * u.1 x) q))
          ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) := by
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun q ↦ (heq q).symm)
    _ = 0 := hzero

end SteklovLean.ConformalKernelCutoffPhysicalGreen

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalKernelCutoffPhysicalGreen.physical_cutoffGradient_flux_integral_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalKernelCutoffPhysicalGreen.physical_cutoffGradient_flux_integral_eq_zero
