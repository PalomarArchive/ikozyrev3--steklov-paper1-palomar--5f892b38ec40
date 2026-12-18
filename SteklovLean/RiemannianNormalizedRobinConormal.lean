module

public import SteklovLean.RiemannianRellichConormal
public import SteklovLean.HalfSpaceGreenTraceSupport

@[expose] public section

/-! # The actual Robin conormal under intrinsic normalization
The same Green witness retains the physical cutoff correction, sign,
boundary dilation and Haar factor. The weak Rellich estimate is derived
from the metric and the genuine compact Green data.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology BigOperators Matrix ENNReal
namespace SteklovLean.RiemannianNormalizedRobinConormal
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open FullChartBoundaryParameter HalfSpaceW22Extension HalfSpaceW22SeamClosure
open AffineHaarWeakTransport RiemannianBoundaryFrozenNormalizer
open RiemannianBoundaryRellichCoefficient RiemannianBoundaryGreenTransport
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

/-- Literal physical normal row, before either cutoff or normalization. -/
def physicalRow (P : Patch I C) (j : Fin 2) (t : ℝ) : ℝ :=
  RiemannianChartFlux.fluxCoeff I (halfSpaceBasis e) (C.centres P.chartIndex) 0 j
    (physicalPoint e P.modelPoint (C.centres P.chartIndex) t)

/-- The full outward Robin datum of an inner cutoff, including its value
correction; `R` is the original length-weighted physical flux. -/
def correctedDatum (P : Patch I C) (a : CoordinatePlane → ℝ) (u R : ℝ → ℝ) (t : ℝ) : ℝ :=
  a (boundaryPoint t) * R t -
    (∑ j, physicalRow e C P j t * fderiv ℝ a (boundaryPoint t) (coordinateAxis j)) * u t

/-- The bulk Haar and tangential dilation factors are kept in the actual
normalized conormal datum. -/
def normalizedDatum (P : Patch I C) (a : CoordinatePlane → ℝ) (u R : ℝ → ℝ) (t : ℝ) : ℝ :=
  (normalizedTraceScale e C P / frozenBoundaryFluxMatrix e C P 0 0) *
    correctedDatum e C P a u R (t / frozenBoundaryFluxMatrix e C P 0 0)

/-- Exact localized outward flux. Outside the inner support the genuine
first traces vanish; inside it the localized metric is the physical metric. -/
theorem localized_conormal_eq (P : Patch I C) (a : CoordinatePlane → ℝ)
    (hplateau : ∀ x ∈ tsupport a,
      P.cutoff ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
    {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ} (Q : UpperGreenW22Data f J H)
    (hJ : ∀ i, tsupport (J i) ⊆ tsupport a)
    (hH : ∀ i j, tsupport (H i j) ⊆ tsupport a) (u R : ℝ → ℝ)
    (hflux : ∀ᵐ t ∂(volume : Measure ℝ),
      -(∑ j, physicalRow e C P j t * Q.firstTrace j t) = correctedDatum e C P a u R t) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      -(∑ j, localizedFluxMatrix e C P (boundaryPoint t) 0 j * Q.firstTrace j t) =
        correctedDatum e C P a u R t := by
  have hz (i : Fin 2) := HalfSpaceGreenTraceSupport.firstTrace_zero_off_closed Q
    (isClosed_tsupport a) hJ hH i
  filter_upwards [ae_all_iff.2 hz, hflux] with t ht hf
  have hrow (j : Fin 2) :
      localizedFluxMatrix e C P (boundaryPoint t) 0 j * Q.firstTrace j t =
        physicalRow e C P j t * Q.firstTrace j t := by
    by_cases hs : boundaryPoint t ∈ tsupport a
    · have hc := hplateau _ hs
      simp only [FullChartBoundaryNormalizedCoefficient.centeredChart,
        ← linePoint_eq_inverse_affine] at hc
      simp only [localizedFluxMatrix, RiemannianC1FluxCoefficients.coefficient,
        FullChartSmoothBoundaryScalar.scalar, ← linePoint_eq_inverse_affine,
        hc, one_mul, sub_self, zero_mul, add_zero]
      rfl
    · rw [ht j hs, mul_zero, mul_zero]
  simpa only [hrow] using hf

/-- The exact normalization of that same physical outward flux. -/
theorem normalized_conormal_eq (P : Patch I C) (a : CoordinatePlane → ℝ)
    (hplateau : ∀ x ∈ tsupport a,
      P.cutoff ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
    {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ} (Q : UpperGreenW22Data f J H)
    (hJ : ∀ i, tsupport (J i) ⊆ tsupport a)
    (hH : ∀ i j, tsupport (H i j) ⊆ tsupport a) (u R : ℝ → ℝ)
    (hflux : ∀ᵐ t ∂(volume : Measure ℝ),
      -(∑ j, physicalRow e C P j t * Q.firstTrace j t) = correctedDatum e C P a u R t) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      RiemannianRellichConormal.conormal e C P (normalizedUpperGreen e C P Q) t =
        normalizedDatum e C P a u R t :=
  conormal_transport e C P Q (correctedDatum e C P a u R)
    (localized_conormal_eq e C P a hplateau Q hJ hH u R hflux)

/-- This datum is L² because it equals the bounded coefficient reading of
the same normalized Green first traces. -/
theorem normalizedDatum_memLp (P : Patch I C)
    (hcut : ∀ y, P.cutoff y ∈ Icc (0 : ℝ) 1) {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ y ∈ P.buffer, ∀ i j : Fin 2,
      ‖boundaryFluxMatrixAt e C P y i j - frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
    {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ} (Q : UpperGreenW22Data f J H)
    (a : CoordinatePlane → ℝ) (u R : ℝ → ℝ)
    (heq : ∀ᵐ t ∂(volume : Measure ℝ),
      RiemannianRellichConormal.conormal e C P (normalizedUpperGreen e C P Q) t =
        normalizedDatum e C P a u R t) :
    MemLp (normalizedDatum e C P a u R) 2 volume := by
  have hL (j : Fin 2) : MemLp (fun t ↦ normalizedCoefficient e C P (boundaryPoint t) 0 j *
      normalizedFirstTrace e C P Q j t) 2 volume :=
    (RiemannianRellichConormal.boundaryCoefficient_memLp_top e C P hcut herr hclose j).fun_mul
      ((normalizedUpperGreen e C P Q).firstTrace_memLp j)
  apply (((hL 0).add (hL 1)).neg).ae_eq
  filter_upwards [heq] with t ht
  simpa only [RiemannianRellichConormal.conormal, Pi.neg_apply, Pi.add_apply,
    Fin.sum_univ_two, normalizedUpperGreen,
    BoundaryMatrixGreenTransport.normalizedUpperGreen, normalizedFirstTrace] using ht

private theorem memLp_comp_mul {q : ℝ → ℝ} (hq : MemLp q 2 volume)
    {s : ℝ} (hs : s ≠ 0) : MemLp (fun t ↦ q (s * t)) 2 volume := by
  have hmap : MemLp q 2 (Measure.map (fun t : ℝ ↦ s * t) volume) := by
    rw [show (fun t : ℝ ↦ s * t) = (s • ·) from rfl, Measure.map_addHaar_smul volume hs]
    exact hq.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff hmap.aestronglyMeasurable (by fun_prop)).mp hmap

/-- Invert the actual positive dilation and flux scalar to recover L2
membership of the unnormalized corrected physical datum as well. -/
theorem correctedDatum_memLp (P : Patch I C) (a : CoordinatePlane → ℝ) (u R : ℝ → ℝ)
    (hL : MemLp (normalizedDatum e C P a u R) 2 volume) :
    MemLp (correctedDatum e C P a u R) 2 volume := by
  have hs := frozenBoundaryFluxMatrix_zero_zero_pos e C P
  have hj : 0 < (haarFactor (volume : Measure CoordinatePlane) volume
      (boundaryNormalizerEquiv e C P)).toReal :=
    ENNReal.toReal_pos (haarFactor_pos _ _ _).ne' (haarFactor_ne_top _ _ _)
  have hc : normalizedTraceScale e C P / frozenBoundaryFluxMatrix e C P 0 0 ≠ 0 := by
    unfold normalizedTraceScale BoundaryMatrixGreenTransport.normalizedTraceScale
    exact (div_pos (inv_pos.mpr (mul_pos hj hs)) hs).ne'
  have hm := (memLp_comp_mul hL hs.ne').const_mul
    (normalizedTraceScale e C P / frozenBoundaryFluxMatrix e C P 0 0)⁻¹
  apply hm.ae_eq
  exact .of_forall fun t ↦ by
    simp only [normalizedDatum, mul_div_cancel_left₀ t hs.ne', ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Exact positive factor for the squared boundary datum. It includes the
change of boundary measure as well as the normalization of the flux. -/
def datumFactor (P : Patch I C) : ℝ :=
  (normalizedTraceScale e C P / frozenBoundaryFluxMatrix e C P 0 0)^2 *
    frozenBoundaryFluxMatrix e C P 0 0

theorem datumFactor_pos (P : Patch I C) : 0 < datumFactor e C P := by
  have hs := frozenBoundaryFluxMatrix_zero_zero_pos e C P
  have hj : 0 < (haarFactor (volume : Measure CoordinatePlane) volume
      (boundaryNormalizerEquiv e C P)).toReal :=
    ENNReal.toReal_pos (haarFactor_pos _ _ _).ne' (haarFactor_ne_top _ _ _)
  unfold datumFactor normalizedTraceScale BoundaryMatrixGreenTransport.normalizedTraceScale
  exact mul_pos (pow_pos (div_pos (inv_pos.mpr (mul_pos hj hs)) hs) 2) hs

/-- The squared flux integral in normalized coordinates equals the original
corrected physical flux integral times its exact boundary Jacobian factor. -/
theorem normalizedDatum_integral_sq (P : Patch I C)
    (a : CoordinatePlane → ℝ) (u R : ℝ → ℝ) :
    (∫ t, (normalizedDatum e C P a u R t)^2) =
      datumFactor e C P * ∫ t, (correctedDatum e C P a u R t)^2 := by
  simp only [normalizedDatum, mul_pow]
  rw [integral_const_mul]
  have hi := Measure.integral_comp_div
    (g := fun t : ℝ ↦ (correctedDatum e C P a u R t)^2)
    (frozenBoundaryFluxMatrix e C P 0 0)
  rw [abs_of_pos (frozenBoundaryFluxMatrix_zero_zero_pos e C P)] at hi
  rw [hi]
  simp only [smul_eq_mul, datumFactor, mul_assoc]

/-- One constant before every cutoff, datum and weak Green witness.
The input is the genuine physical conormal equation; the conclusion no
longer contains unknown boundary derivative traces on the right. -/
theorem exists_uniform_estimate (P : Patch I C)
    (hcut : ∀ y, P.cutoff y ∈ Icc (0 : ℝ) 1) {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ y ∈ P.buffer, ∀ i j : Fin 2,
      ‖boundaryFluxMatrixAt e C P y i j - frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (a : CoordinatePlane → ℝ), HasCompactSupport a →
      (∀ x ∈ tsupport a,
        P.cutoff ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1) →
      ∀ {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
        {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ} (Q : UpperGreenW22Data f J H),
      tsupport f ⊆ tsupport a → (∀ i, tsupport (J i) ⊆ tsupport a) →
      (∀ i j, tsupport (H i j) ⊆ tsupport a) → ∀ (u R : ℝ → ℝ),
      (∀ᵐ t ∂(volume : Measure ℝ),
        -(∑ j, physicalRow e C P j t * Q.firstTrace j t) = correctedDatum e C P a u R t) →
      MemLp (correctedDatum e C P a u R) 2 volume ∧
      ((∫ t, normalizedFirstTrace e C P Q 0 t ^ 2) +
        (∫ t, normalizedFirstTrace e C P Q 1 t ^ 2)) ≤
        64 * (datumFactor e C P * (∫ t, correctedDatum e C P a u R t ^ 2) +
          C₁ * ((∫ x, normalizedUpperFirst e C P J 0 x ^ 2 ∂μ) +
            (∫ x, normalizedUpperFirst e C P J 1 x ^ 2 ∂μ)) +
          ∫ x, HalfSpaceLocalFluxDivergence.divergence (fun i j x ↦ normalizedCoefficient e C P x i j)
            (normalizedUpperFirst e C P J) (normalizedUpperSecond e C P H) x ^ 2 ∂μ) := by
  obtain ⟨C₁, hC₁, hb⟩ := RiemannianRellichConormal.exists_uniform_estimate e C P
    hcut herr hclose hsmall
  refine ⟨C₁, hC₁, ?_⟩
  intro a hac hplateau f J H Q hf hJ hH u R hflux
  have heq := normalized_conormal_eq e C P a hplateau Q hJ hH u R hflux
  refine ⟨correctedDatum_memLp e C P a u R
    (normalizedDatum_memLp e C P hcut herr hclose Q a u R heq), ?_⟩
  let T := affine (boundaryNormalizerEquiv e C P) 0
  have hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ tsupport a →
      f x = 0 ∧ (∀ i, J i x = 0) ∧ ∀ i j, H i j x = 0 := .of_forall fun x hx ↦
    ⟨image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hf hm)),
      fun i ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hJ i hm)),
      fun i j ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hH i j hm))⟩
  have h := hb (normalizedUpperGreen e C P Q) (hac.image T.continuous)
    (BoundaryMatrixGreenTransport.normalizedUpperGreen_zero_ae_outside_image
      (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P) Q hz)
  have hi : (∫ t, RiemannianRellichConormal.conormal e C P (normalizedUpperGreen e C P Q) t ^ 2) =
      datumFactor e C P * ∫ t, correctedDatum e C P a u R t ^ 2 := by
    rw [← normalizedDatum_integral_sq]
    apply integral_congr_ae
    filter_upwards [heq] with t ht
    rw [ht]
  rw [hi] at h
  exact h

end SteklovLean.RiemannianNormalizedRobinConormal

/-- info: 'SteklovLean.RiemannianNormalizedRobinConormal.localized_conormal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNormalizedRobinConormal.localized_conormal_eq

/-- info: 'SteklovLean.RiemannianNormalizedRobinConormal.normalized_conormal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNormalizedRobinConormal.normalized_conormal_eq

/-- info: 'SteklovLean.RiemannianNormalizedRobinConormal.correctedDatum_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNormalizedRobinConormal.correctedDatum_memLp

/-- info: 'SteklovLean.RiemannianNormalizedRobinConormal.datumFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNormalizedRobinConormal.datumFactor_pos

/-- info: 'SteklovLean.RiemannianNormalizedRobinConormal.normalizedDatum_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNormalizedRobinConormal.normalizedDatum_integral_sq

/-- info: 'SteklovLean.RiemannianNormalizedRobinConormal.exists_uniform_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNormalizedRobinConormal.exists_uniform_estimate
