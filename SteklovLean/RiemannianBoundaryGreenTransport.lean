module

public import SteklovLean.RiemannianRellichWeak
public import SteklovLean.BoundaryMatrixGreenTransport
public import SteklovLean.BoundaryNormalizedFluxDivergence

@[expose] public section

/-! # Intrinsic normalization of the same weak Green data
The existing matrix Green constructor is instantiated with the actual metric.
Source and conormal use the exact inverse normal entry and trace Haar factor.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Function MeasureTheory Filter
open scoped ContDiff Manifold Topology BigOperators Matrix ENNReal
namespace SteklovLean.RiemannianBoundaryGreenTransport
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open AffineHaarWeakTransport WholePlaneWeakW22LinearTransport
open HalfSpaceLocalFluxDivergence
open RiemannianBoundaryFrozenNormalizer RiemannianBoundaryRellichCoefficient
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

abbrev normalizedUpperValue (P : Patch I C) (f : CoordinatePlane → ℝ) :=
  BoundaryMatrixGreenTransport.normalizedUpperValue (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P) f

abbrev normalizedUpperFirst (P : Patch I C) (J : Fin 2 → CoordinatePlane → ℝ) :=
  BoundaryMatrixGreenTransport.normalizedUpperFirst (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P) J

abbrev normalizedUpperSecond (P : Patch I C) (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :=
  BoundaryMatrixGreenTransport.normalizedUpperSecond (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P) H

abbrev normalizedTraceScale (P : Patch I C) := BoundaryMatrixGreenTransport.normalizedTraceScale (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P)

abbrev normalizedValueTrace (P : Patch I C) {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) :=
  BoundaryMatrixGreenTransport.normalizedValueTrace (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P) G

abbrev normalizedFirstTrace (P : Patch I C) {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) :=
  BoundaryMatrixGreenTransport.normalizedFirstTrace (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P) G

/-- Genuine Green data, constructed with the transformed fields and both traces. -/
abbrev normalizedUpperGreen (P : Patch I C) {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) :=
  BoundaryMatrixGreenTransport.normalizedUpperGreen (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P) G

theorem localized_contDiff (P : Patch I C) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun x ↦ localizedFluxMatrix e C P x i j) upperHalfPlane := by
  let T := affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
  have hT : ContDiff ℝ ∞ T.symm := by
    change ContDiff ℝ ∞ (fun y ↦ (coordinateFrame e).symm (y - (-coordinateFrame e P.modelPoint)))
    exact (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hc : ContDiffOn ℝ 1 (fun x ↦ P.cutoff (T.symm x)) upperHalfPlane :=
    ((P.smooth_cutoff.of_le (by norm_num)).comp (hT.of_le (by norm_num))).contDiffOn
  exact (RiemannianC1FluxCoefficients.contDiffOn_coefficient e C P i j).add
    ((contDiffOn_const.sub hc).mul contDiffOn_const)

/-- The normalized full source of the same fields is the original full
source composed with the inverse normalizer, times the inverse frozen normal entry. -/
theorem source_transport (P : Patch I C)
    (J : Fin 2 → CoordinatePlane → ℝ) (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    {y : CoordinatePlane} (hy : y ∈ upperHalfPlane) :
    divergence (fun i j z ↦ normalizedCoefficient e C P z i j)
      (normalizedUpperFirst e C P J) (normalizedUpperSecond e C P H) y =
      ((frozenBoundaryFluxMatrix e C P) 0 0)⁻¹ * divergence (fun i j x ↦ localizedFluxMatrix e C P x i j) J H
        ((boundaryNormalizerEquiv e C P).symm y) := by
  have ht := BoundaryNormalizedFluxDivergence.divergence_transport (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P).ne'
    (fun i j x ↦ localizedFluxMatrix e C P x i j) (localized_contDiff e C P) J H hy
  have hfirst : normalizedUpperFirst e C P J = fun i z ↦
      ∑ k, inverseCoeff (boundaryNormalizerEquiv e C P) i k *
        J k ((boundaryNormalizerEquiv e C P).symm z) := by
    funext i z
    simp only [normalizedUpperFirst, BoundaryMatrixGreenTransport.normalizedUpperFirst,
      affine_symm_apply, sub_zero, Fin.sum_univ_two]
    rfl
  have hsecond : normalizedUpperSecond e C P H = fun i j z ↦
      transformedSecondValue (boundaryNormalizerEquiv e C P)
        (fun k l ↦ H k l ((boundaryNormalizerEquiv e C P).symm z)) i j := by
    funext i j z
    simp only [normalizedUpperSecond, BoundaryMatrixGreenTransport.normalizedUpperSecond,
      affine_symm_apply, sub_zero]
    rfl
  rw [hfirst, hsecond]
  simpa only [normalizedCoefficient, boundaryNormalizerEquiv] using ht

/-- Exact outward conormal transport, for the same original Green witness. -/
theorem conormal_transport (P : Patch I C)
    {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) (r : ℝ → ℝ)
    (hr : ∀ᵐ t ∂(volume : Measure ℝ),
      -(∑ j, localizedFluxMatrix e C P (boundaryPoint t) 0 j * G.firstTrace j t) = r t) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      -(∑ j, normalizedCoefficient e C P (boundaryPoint t) 0 j *
        normalizedFirstTrace e C P G j t) =
        (normalizedTraceScale e C P / (frozenBoundaryFluxMatrix e C P) 0 0) * r (t / (frozenBoundaryFluxMatrix e C P) 0 0) := by
  have hr' := QuasiMeasurePreserving.ae
    (BoundaryMatrixGreenTransport.div_quasiMeasurePreserving (frozenBoundaryFluxMatrix e C P)
      (frozenBoundaryFluxMatrix_zero_zero_pos e C P)) hr
  filter_upwards [hr'] with t ht
  have he := BoundaryMatrixGreenTransport.normalized_boundary_flux (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P)
    (localizedFluxMatrix e C P) G t
  change -(∑ j, ConjugateMetricMatrix.boundaryNormalizedMatrix (frozenBoundaryFluxMatrix e C P)
      (localizedFluxMatrix e C P
        ((BoundaryMatrixGreenTransport.boundaryNormalizerEquiv (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P)).symm (boundaryPoint t))) 0 j *
      BoundaryMatrixGreenTransport.normalizedFirstTrace (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P) G j t) = _
  rw [he, neg_mul_eq_mul_neg, ht]

/-- Normalize the actual compact Green witness first, then apply the
derived weak estimate. The constant is fixed before all original fields. -/
theorem exists_uniform_normalized_estimate (P : Patch I C)
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l - (frozenBoundaryFluxMatrix e C P) k l‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {f : CoordinatePlane → ℝ}
      {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ},
      (G : UpperGreenW22Data f J H) → ∀ {K : Set CoordinatePlane}, IsCompact K →
      (∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
        f x = 0 ∧ (∀ i, J i x = 0) ∧ ∀ i j, H i j x = 0) →
      (1 / 2 : ℝ) * (∫ t, normalizedFirstTrace e C P G 1 t ^ 2) ≤
        (3 / 2 : ℝ) * (∫ t, normalizedFirstTrace e C P G 0 t ^ 2) +
        C₁ * ((∫ x, normalizedUpperFirst e C P J 0 x ^ 2 ∂μ) +
          (∫ x, normalizedUpperFirst e C P J 1 x ^ 2 ∂μ)) +
        ∫ x, divergence (fun i j x ↦ normalizedCoefficient e C P x i j)
          (normalizedUpperFirst e C P J) (normalizedUpperSecond e C P H) x ^ 2 ∂μ := by
  obtain ⟨C₁, hC₁, hb⟩ := RiemannianRellichWeak.exists_uniform_weak_estimate e C P
    hcut herr hclose hsmall
  refine ⟨C₁, hC₁, ?_⟩
  intro f J H G K hK hz
  let T := affine (BoundaryMatrixGreenTransport.boundaryNormalizerEquiv (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P)) 0
  exact hb (normalizedUpperGreen e C P G) (hK.image T.continuous)
    (BoundaryMatrixGreenTransport.normalizedUpperGreen_zero_ae_outside_image (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P) G hz)

/-- A fixed reverse Rellich constant controls every compact normalized Green
packet on the given patch.  This named capability can be selected with the
geometry and retained until a sourced packet is constructed. -/
def UniformNormalizedNormalEstimate (P : Patch I C) (C₁ : ℝ) : Prop :=
  ∀ {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ},
    (G : UpperGreenW22Data f J H) → ∀ {K : Set CoordinatePlane}, IsCompact K →
    (∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      f x = 0 ∧ (∀ i, J i x = 0) ∧ ∀ i j, H i j x = 0) →
    (1 / 2 : ℝ) * (∫ t, normalizedFirstTrace e C P G 0 t ^ 2) ≤
      (3 / 2 : ℝ) * (∫ t, normalizedFirstTrace e C P G 1 t ^ 2) +
      C₁ * ((∫ x, normalizedUpperFirst e C P J 0 x ^ 2
          ∂(volume.restrict upperHalfPlane)) +
        (∫ x, normalizedUpperFirst e C P J 1 x ^ 2
          ∂(volume.restrict upperHalfPlane))) +
      ∫ x, divergence (fun i j x ↦ normalizedCoefficient e C P x i j)
        (normalizedUpperFirst e C P J) (normalizedUpperSecond e C P H) x ^ 2
          ∂(volume.restrict upperHalfPlane)

/-- Normalize the same compact Green witness and apply the reverse weak
Rellich estimate, with the normal trace on the left. -/
theorem exists_uniform_normalized_normal_estimate (P : Patch I C)
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l -
        frozenBoundaryFluxMatrix e C P k l‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {f : CoordinatePlane → ℝ}
      {J : Fin 2 → CoordinatePlane → ℝ}
      {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ},
      (G : UpperGreenW22Data f J H) → ∀ {K : Set CoordinatePlane}, IsCompact K →
      (∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
        f x = 0 ∧ (∀ i, J i x = 0) ∧ ∀ i j, H i j x = 0) →
      (1 / 2 : ℝ) * (∫ t, normalizedFirstTrace e C P G 0 t ^ 2) ≤
        (3 / 2 : ℝ) * (∫ t, normalizedFirstTrace e C P G 1 t ^ 2) +
        C₁ * ((∫ x, normalizedUpperFirst e C P J 0 x ^ 2
            ∂(volume.restrict upperHalfPlane)) +
          (∫ x, normalizedUpperFirst e C P J 1 x ^ 2
            ∂(volume.restrict upperHalfPlane))) +
        ∫ x, divergence (fun i j x ↦ normalizedCoefficient e C P x i j)
          (normalizedUpperFirst e C P J) (normalizedUpperSecond e C P H) x ^ 2
            ∂(volume.restrict upperHalfPlane) := by
  obtain ⟨C₁, hC₁, hb⟩ :=
    RiemannianRellichWeak.exists_uniform_weak_normal_estimate e C P
      hcut herr hclose hsmall
  refine ⟨C₁, hC₁, ?_⟩
  intro f J H G K hK hz
  let T := affine
    (BoundaryMatrixGreenTransport.boundaryNormalizerEquiv
      (frozenBoundaryFluxMatrix e C P)
      (frozenBoundaryFluxMatrix_zero_zero_pos e C P)) 0
  exact hb (normalizedUpperGreen e C P G) (hK.image T.continuous)
    (BoundaryMatrixGreenTransport.normalizedUpperGreen_zero_ae_outside_image
      (frozenBoundaryFluxMatrix e C P)
      (frozenBoundaryFluxMatrix_zero_zero_pos e C P) G hz)

/-- Geometry-first packaging of the reverse normalized Rellich estimate. -/
theorem exists_uniformNormalizedNormalEstimate (P : Patch I C)
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l -
        frozenBoundaryFluxMatrix e C P k l‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ UniformNormalizedNormalEstimate e C P C₁ := by
  simpa only [UniformNormalizedNormalEstimate] using
    exists_uniform_normalized_normal_estimate e C P hcut herr hclose hsmall

end SteklovLean.RiemannianBoundaryGreenTransport

/-- info: 'SteklovLean.RiemannianBoundaryGreenTransport.source_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryGreenTransport.source_transport

/-- info: 'SteklovLean.RiemannianBoundaryGreenTransport.conormal_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryGreenTransport.conormal_transport

/-- info: 'SteklovLean.RiemannianBoundaryGreenTransport.exists_uniform_normalized_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryGreenTransport.exists_uniform_normalized_estimate

/-- info: 'SteklovLean.RiemannianBoundaryGreenTransport.exists_uniform_normalized_normal_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryGreenTransport.exists_uniform_normalized_normal_estimate

/-- info: 'SteklovLean.RiemannianBoundaryGreenTransport.exists_uniformNormalizedNormalEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryGreenTransport.exists_uniformNormalizedNormalEstimate
