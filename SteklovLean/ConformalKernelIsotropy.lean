module

public import SteklovLean.ConformalKernelCutoffPhysicalGreen
public import SteklovLean.ConformalEndCutoffFluxIntegral

@[expose] public section

/-!
# Isotropy of the physical zero-boundary kernel

The global compact-cutoff Green identity is decomposed over the finite,
disjoint conformal ends.  The exact one-end flux formula then identifies the
result with the asymptotic symplectic form.  This discharges the isotropy
hypothesis in the symmetry theorem for the physical interaction map.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open Bundle Filter InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalKernelIsotropy

open ConformalArticleAsymptoticExtraction
open ConformalCompactCoreCutoff
open ConformalEndCutoffFluxIntegral
open ConformalKernelCutoffPhysicalGreen
open ConformalPhysicalInteractionMap
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity
open FinitePunctureStandingGeometry

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

def fluxDensity
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : KernelSpace order G) (q : M) : ℝ :=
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

private theorem fluxDensity_eq_zero_of_mem_core
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : KernelSpace order G)
    {q : M} (hq : q ∈ G.standing.core) :
    fluxDensity order G u v q = 0 := by
  letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  unfold fluxDensity
  rw [grad_coreCutoff_eq_zero_of_mem_core G hq]
  simp

/-- The global cutoff-gradient integral is the sum of its integrals over the
genuine conformal end sources. -/
theorem sum_end_flux_integrals_eq_zero
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : KernelSpace order G) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∑ l, ∫ q in (p l).source, fluxDensity order G u v q
        ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) = 0 := by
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
  let μ := riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  obtain ⟨hint, hglobal⟩ :=
    physical_cutoffGradient_flux_integral_eq_zero order G u v
  have hpoint (q : M) :
      (v.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
          (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q) -
        u.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
          (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q)) =
        fluxDensity order G u v q := by
    rfl
  have hint' : Integrable (fluxDensity order G u v) μ :=
    hint.congr (Filter.Eventually.of_forall hpoint)
  have hglobal' : (∫ q, fluxDensity order G u v q ∂μ) = 0 := by
    calc
      (∫ q, fluxDensity order G u v q ∂μ) =
          ∫ q, (v.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q) -
            u.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q)) ∂μ := by
        exact integral_congr_ae
          (Filter.Eventually.of_forall fun q ↦ (hpoint q).symm)
      _ = 0 := by simpa only [μ] using hglobal
  have hcoreMeas : MeasurableSet G.standing.core :=
    G.standing.core_compact.isClosed.measurableSet
  have hcorezero : (∫ q in G.standing.core,
      fluxDensity order G u v q ∂μ) = 0 := by
    calc
      (∫ q in G.standing.core, fluxDensity order G u v q ∂μ) =
          ∫ _q in G.standing.core, (0 : ℝ) ∂μ := by
        exact setIntegral_congr_fun hcoreMeas fun q hq ↦
          fluxDensity_eq_zero_of_mem_core order G u v hq
      _ = 0 := by simp
  have hsplit := integral_add_compl hcoreMeas hint'
  have hcomplzero : (∫ q in G.standing.coreᶜ,
      fluxDensity order G u v q ∂μ) = 0 := by
    linarith [hglobal']
  have hends :
      (∫ q in ⋃ l, (p l).source, fluxDensity order G u v q ∂μ) =
        ∑ l, ∫ q in (p l).source, fluxDensity order G u v q ∂μ := by
    apply integral_iUnion_fintype
    · intro l
      exact (p l).open_source.measurableSet
    · intro l k hlk
      exact G.standing.source_disjoint hlk
    · intro l
      exact hint'.integrableOn
  rw [← hends, ← G.standing.outside_core_eq]
  exact hcomplzero

/-- The asymptotic data of the literal physical kernel are isotropic for the
article's symplectic form. -/
theorem kernel_asymptoticData_isotropic
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (u v : KernelSpace order G) :
    omega J order
      (asymptoticDataMap order G (kernelToHarmonic order G u))
      (asymptoticDataMap order G (kernelToHarmonic order G v)) = 0 := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hsum := sum_end_flux_integrals_eq_zero order G u v
  have hend (l : J) :
      (∫ q in (p l).source, fluxDensity order G u v q
        ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) =
      -(2 * Real.pi *
        (dotProduct
            (principalCoefficientMap order G (kernelToHarmonic order G u) l)
            (regularCoefficientMap order G (kernelToHarmonic order G v) l) -
          dotProduct
            (regularCoefficientMap order G (kernelToHarmonic order G u) l)
            (principalCoefficientMap order G (kernelToHarmonic order G v) l))) := by
    have huval : (kernelToHarmonic order G u).1 = u.1 := rfl
    have hvval : (kernelToHarmonic order G v).1 = v.1 := rfl
    simpa only [fluxDensity, huval, hvval] using
      (integral_physicalAntisymmetricDensity_end_eq_neg_coefficients
        G (kernelToHarmonic order G u) (kernelToHarmonic order G v) l (horder l))
  rw [Finset.sum_congr rfl (fun l _ ↦ hend l)] at hsum
  simp only [omega_apply, pairing, asymptoticDataMap_fst,
    asymptoticDataMap_snd]
  rw [← Finset.sum_sub_distrib]
  have hneg :
      -(2 * Real.pi * ∑ l,
        (dotProduct
            (principalCoefficientMap order G (kernelToHarmonic order G u) l)
            (regularCoefficientMap order G (kernelToHarmonic order G v) l) -
          dotProduct
            (regularCoefficientMap order G (kernelToHarmonic order G u) l)
            (principalCoefficientMap order G (kernelToHarmonic order G v) l))) = 0 := by
    rw [Finset.mul_sum]
    simpa only [Finset.sum_neg_distrib] using hsum
  linarith

/-- The physical interaction map is symmetric.  All geometric and analytic
inputs are now internal; only the article's positive order convention is
required. -/
theorem interactionMap_symmetric
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (D : CorrectedModes order G)
    (horder : ∀ l, 1 ≤ order l) :
    ∀ c d, pairing J order c (interactionMap order G D d) =
      pairing J order (interactionMap order G D c) d := by
  apply interactionMap_symmetric_of_kernel_isotropic order G D
  exact kernel_asymptoticData_isotropic order G horder

end SteklovLean.ConformalKernelIsotropy

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalKernelIsotropy.interactionMap_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalKernelIsotropy.interactionMap_symmetric
