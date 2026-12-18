module

public import SteklovLean.RiemannianBoundaryGreenTransport
public import SteklovLean.BoundaryConormalRellichAbsorption

@[expose] public section

/-! # Intrinsic weak Rellich with the normal trace absorbed
Both boundary first derivatives are bounded by the actual conormal,
interior first derivatives and full divergence. The weak Rellich inequality
is derived rather than required from the caller.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Function MeasureTheory Filter
open scoped ContDiff Manifold Topology BigOperators Matrix ENNReal
namespace SteklovLean.RiemannianRellichConormal
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceLocalFluxDivergence RiemannianBoundaryFrozenNormalizer
open RiemannianBoundaryRellichCoefficient RiemannianRellichWeak
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e



local notation "μ" => volume.restrict upperHalfPlane

/-- The actual outward flux of the first Green traces for the normalized metric. -/
def conormal (P : Patch I C) {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) (t : ℝ) : ℝ :=
  -(∑ j, normalizedCoefficient e C P (boundaryPoint t) 0 j * G.firstTrace j t)

theorem boundaryCoefficient_memLp_top (P : Patch I C)
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1) {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ i j : Fin 2,
      ‖boundaryFluxMatrixAt e C P z i j - frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
    (j : Fin 2) : MemLp (fun t ↦ normalizedCoefficient e C P (boundaryPoint t) 0 j) ⊤ volume := by
  have hb (t : ℝ) : boundaryPoint t ∈ upperHalfPlane := by simp [boundaryPoint, upperHalfPlane]
  have hc : Continuous (fun t ↦ normalizedCoefficient e C P (boundaryPoint t) 0 j) :=
    (contDiffOn_normalizedCoefficient e C P 0 j).continuousOn.comp_continuous
      HalfSpaceWeakTraceOperator.continuous_boundaryPoint hb
  apply memLp_top_of_bound hc.aestronglyMeasurable
    (ConjugateMetricMatrix.boundaryNormalizationErrorConstant (frozenBoundaryFluxMatrix e C P) * err + 1)
  exact .of_forall fun t ↦ by
    have he := norm_normalizedCoefficient_sub_one_apply_le e C P hcut herr hclose (hb t) 0 j
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j‖ ≤ 1 := by fin_cases j <;> norm_num [Matrix.one_apply]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add he h1)

/-- One metric-dependent constant, chosen before every weak Green witness.
The right side contains no unknown normal or tangential derivative trace. -/
theorem exists_uniform_estimate (P : Patch I C)
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1) {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ i j : Fin 2,
      ‖boundaryFluxMatrixAt e C P z i j - frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {f : CoordinatePlane → ℝ}
      {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ},
      (G : UpperGreenW22Data f J H) → ∀ {K : Set CoordinatePlane}, IsCompact K →
      (∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
        f x = 0 ∧ (∀ i, J i x = 0) ∧ ∀ i j, H i j x = 0) →
      (∫ t, G.firstTrace 0 t ^ 2) + (∫ t, G.firstTrace 1 t ^ 2) ≤
        64 * ((∫ t, conormal e C P G t ^ 2) +
          C₁ * ((∫ x, J 0 x ^ 2 ∂μ) + (∫ x, J 1 x ^ 2 ∂μ)) +
          ∫ x, divergence (fun i j x ↦ normalizedCoefficient e C P x i j) J H x ^ 2 ∂μ) := by
  obtain ⟨C₁, hC₁, hb⟩ := exists_uniform_weak_estimate e C P hcut herr hclose hsmall
  refine ⟨C₁, hC₁, ?_⟩
  intro f J H G K hK hz
  have hRellich := hb G hK hz
  let B := C₁ * ((∫ x, J 0 x ^ 2 ∂μ) + (∫ x, J 1 x ^ 2 ∂μ)) +
    ∫ x, divergence (fun i j x ↦ normalizedCoefficient e C P x i j) J H x ^ 2 ∂μ
  have hB : 0 ≤ B := add_nonneg
    (mul_nonneg hC₁ (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _))) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hm (j : Fin 2) : MemLp (fun t ↦ normalizedCoefficient e C P (boundaryPoint t) 0 j *
      G.firstTrace j t) 2 volume :=
    (boundaryCoefficient_memLp_top e C P hcut herr hclose j).fun_mul (G.firstTrace_memLp j)
  have hr : MemLp (conormal e C P G) 2 volume := by
    refine MemLp.ae_eq (Eventually.of_forall (fun t ↦ ?_)) (((hm 0).add (hm 1)).neg)
    simp only [conormal, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply]
  have heighth := BoundaryConormalRellichAbsorption.error_le_eighth
    (mul_nonneg (ConjugateMetricMatrix.boundaryNormalizationErrorConstant_nonneg _) herr) hsmall
  have hcoef : ∀ᵐ t ∂(volume : Measure ℝ),
      1 / 2 ≤ normalizedCoefficient e C P (boundaryPoint t) 0 0 ∧
      |normalizedCoefficient e C P (boundaryPoint t) 0 1| ≤ 1 / 8 := by
    exact .of_forall fun t ↦ by
      have htu : boundaryPoint t ∈ upperHalfPlane := by simp [boundaryPoint, upperHalfPlane]
      have hd := normalizedCoefficient_diagonal_bounds_of_absorption e C P hcut herr hclose hsmall htu
      have he := norm_normalizedCoefficient_sub_one_apply_le e C P hcut herr hclose htu 0 1
      refine ⟨hd.1, ?_⟩
      simpa using he.trans heighth
  have hb' : (∫ t, G.firstTrace 1 t ^ 2) ≤ 3 * (∫ t, G.firstTrace 0 t ^ 2) + 2 * B := by
    dsimp only [B]
    linarith only [hRellich]
  have h := BoundaryConormalRellichAbsorption.integral_absorption
    (G.firstTrace_memLp 0) (G.firstTrace_memLp 1) hr hcoef
    (Eventually.of_forall fun t ↦ by simp only [conormal, Fin.sum_univ_two]) hB hb'
  simpa only [B, add_assoc] using h

end SteklovLean.RiemannianRellichConormal

/-- info: 'SteklovLean.RiemannianRellichConormal.exists_uniform_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRellichConormal.exists_uniform_estimate
