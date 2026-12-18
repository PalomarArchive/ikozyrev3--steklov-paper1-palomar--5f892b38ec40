module

public import SteklovLean.RiemannianPoissonGreenNormalizedRellich
public import SteklovLean.RiemannianPoissonConormalDensity
public import SteklovLean.BoundaryPatchParameterSupport

@[expose] public section

/-!
# Physical conormal reading of a normalized Poisson Rellich packet

The localized Rellich packet retains the literal physical flux row.  The
Poisson construction also retains that its plateau lies in the genuine chart
target.  This module combines those facts with the intrinsic boundary-density
identity, so the normalized packet is expressed using the original unit
conormal reading rather than an auxiliary coordinate row.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonGreenPhysicalRellich

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceGreenMultiplier RiemannianChartArea
open RiemannianFixedZeroTraceConormal
open RiemannianFixedZeroTracePoissonGreen
open RiemannianPoissonGreenNormalizedRellich

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- On the retained Poisson plateau, the coordinate row used by the Rellich
packet is exactly physical boundary density times the original unit-conormal
reading.  Chart admissibility is derived from the packet itself. -/
theorem PoissonGreenConormalData.physicalRow_eq_density_reading
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
      {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {s : ℝ}
      (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
        S ρ G v J z₀ s) {t : ℝ},
      boundaryPoint t ∈ D.U →
      -(∑ j, RiemannianNormalizedRobinConormal.physicalRow e C P j t *
          D.Q.firstTrace j t) =
        RiemannianBoundaryLength.density e g P.modelPoint
            (C.centres P.chartIndex) t *
          reading e (C.centres P.chartIndex) P.modelPoint D.Q t := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro C P S ρ G v J z₀ s D t htU
  have ht := D.parameter_mem_of_boundary_mem_U e htU
  have h := RiemannianPoissonConormalDensity.flux_eq_density_reading
    e g D ht htU
  dsimp only at h
  rw [D.a_one _ htU] at h
  simp only [one_mul] at h
  simpa only [RiemannianNormalizedRobinConormal.physicalRow,
    FullChartBoundaryParameter.physicalPoint,
    FullChartBoundaryParameter.linePoint_eq_inverse_affine] using h

/-- The normalized conormal estimated by reverse Rellich is the normalized
cutoff of the original intrinsic unit-conormal reading with its physical
boundary density.  No coordinate flux representative remains in the public
conclusion. -/
theorem PoissonGreenConormalData.normalized_conormal_eq_density_reading
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
      {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {s : ℝ}
      (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
        S ρ G v J z₀ s)
      (η : CoordinatePlane → ℝ) (hηU : tsupport η ⊆ D.U)
      (hηpatch : ∀ x ∈ tsupport η,
        P.cutoff
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
      {fη : CoordinatePlane → ℝ} {Jη : Fin 2 → CoordinatePlane → ℝ}
      {Hη : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
      (Qη : UpperGreenW22Data fη Jη Hη)
      (hJη : ∀ i, tsupport (Jη i) ⊆ tsupport η)
      (hHη : ∀ i j, tsupport (Hη i j) ⊆ tsupport η)
      (hfirstTrace : ∀ i t, Qη.firstTrace i t =
        η (boundaryPoint t) * D.Q.firstTrace i t +
          fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
            D.Q.valueTrace t),
      ∀ᵐ t ∂(volume : Measure ℝ),
        RiemannianRellichConormal.conormal e C P
            (RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Qη) t =
          RiemannianNormalizedRobinConormal.normalizedDatum e C P η 0
            (fun τ ↦ RiemannianBoundaryLength.density e g P.modelPoint
                (C.centres P.chartIndex) τ *
              reading e (C.centres P.chartIndex) P.modelPoint D.Q τ) t := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro C P S ρ G v J z₀ s D η hηU hηpatch fη Jη Hη Qη hJη hHη hfirstTrace
  let R := fun t ↦ -(∑ j,
    RiemannianNormalizedRobinConormal.physicalRow e C P j t *
      D.Q.firstTrace j t)
  let Rg := fun t ↦ RiemannianBoundaryLength.density e g P.modelPoint
      (C.centres P.chartIndex) t *
    reading e (C.centres P.chartIndex) P.modelPoint D.Q t
  have hconormal :=
    RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.normalized_conormal_eq_physicalRow
      e C P D η hηU hηpatch Qη hJη hHη hfirstTrace
  have hdatum (t : ℝ) :
      RiemannianNormalizedRobinConormal.normalizedDatum e C P η 0 R t =
        RiemannianNormalizedRobinConormal.normalizedDatum e C P η 0 Rg t := by
    unfold RiemannianNormalizedRobinConormal.normalizedDatum
      RiemannianNormalizedRobinConormal.correctedDatum
    simp only [Pi.zero_apply, mul_zero, sub_zero]
    by_cases hzero : η (boundaryPoint
        (t / RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P 0 0)) = 0
    · simp only [hzero, zero_mul]
    · dsimp only [R, Rg]
      rw [SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physicalRow_eq_density_reading
        e g C P D (hηU (subset_tsupport η (mem_support.mpr hzero)))]
  filter_upwards [hconormal] with t ht
  exact ht.trans (hdatum t)

/-- One strictly positive density lower bound works for every later cutoff
whose support lies in the unit plateau of a fixed patch.  The constant depends
only on the compact geometric patch and the metric, so it is chosen before
the Poisson datum and the Rellich packet. -/
theorem exists_patch_density_lower_bound
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (η : CoordinatePlane → ℝ),
        (∀ x ∈ tsupport η,
          P.cutoff
            ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1) →
        ∀ t, boundaryPoint t ∈ tsupport η →
          κ ≤ RiemannianBoundaryLength.density e g P.modelPoint
            (C.centres P.chartIndex) t := by
  let B := FullChartBoundaryBuffer.boundaryParameters e P.modelPoint P.buffer
  have hB : IsCompact B :=
    FullChartBoundaryBuffer.isCompact_boundaryParameters e P.modelPoint P.compact_buffer
  have hBD : B ⊆ FullChartBoundaryParameter.parameterDomain e P.modelPoint
      (C.centres P.chartIndex) :=
    FullChartBoundaryBuffer.boundaryParameters_subset_domain e P.modelPoint
      (C.centres P.chartIndex) P.buffer_subset_target
  obtain ⟨κ, _upper, hκ, _horder, hb⟩ :=
    RiemannianBoundaryLength.exists_density_bounds e g P.modelPoint
      (C.centres P.chartIndex) P.modelPoint_mem_frontier hB hBD
  refine ⟨κ, hκ, ?_⟩
  intro η hplateau t ht
  exact (hb t (BoundaryPatchParameterSupport.support_boundary_mem_buffer
    e C P η hplateau ht)).1

/-- The frozen coefficient bound controls the normalized conormal row by the
two normalized first traces for an arbitrary compact Green packet. -/
theorem normalized_conormal_mass_le_traces
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
      (hcut : ∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1)
      {err : ℝ} (herr : 0 ≤ err)
      (hclose : ∀ x ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P x i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
      {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
      (Q : UpperGreenW22Data f J H),
      let Qn := RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Q
      let B := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1
      (∫ t, (RiemannianRellichConormal.conormal e C P Qn t)^2) ≤
        2 * B^2 * ((∫ t, (Qn.firstTrace 0 t)^2) +
          ∫ t, (Qn.firstTrace 1 t)^2) := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro C P hcut err herr hclose f J H Q
  let Qn := RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Q
  let B := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
    (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1
  have hB : 0 ≤ B := add_nonneg
    (mul_nonneg
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant_nonneg _)
      herr) (by norm_num)
  have hcoeff (j : Fin 2) (t : ℝ) :
      ‖RiemannianBoundaryRellichCoefficient.normalizedCoefficient
        e C P (boundaryPoint t) 0 j‖ ≤ B := by
    have ht : boundaryPoint t ∈ upperHalfPlane := by
      simp [boundaryPoint, upperHalfPlane]
    have he :=
      RiemannianBoundaryRellichCoefficient.norm_normalizedCoefficient_sub_one_apply_le
        e C P hcut herr hclose ht 0 j
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j‖ ≤ 1 := by
      fin_cases j <;> norm_num [Matrix.one_apply]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add he h1)
  have hm (j : Fin 2) : MemLp
      (fun t ↦ RiemannianBoundaryRellichCoefficient.normalizedCoefficient
        e C P (boundaryPoint t) 0 j * Qn.firstTrace j t) 2 volume :=
    (RiemannianRellichConormal.boundaryCoefficient_memLp_top
      e C P hcut herr hclose j).fun_mul (Qn.firstTrace_memLp j)
  have hconormal : MemLp
      (RiemannianRellichConormal.conormal e C P Qn) 2 volume := by
    refine MemLp.ae_eq (Filter.Eventually.of_forall (fun t ↦ ?_))
      (((hm 0).add (hm 1)).neg)
    simp only [RiemannianRellichConormal.conormal, Fin.sum_univ_two,
      Pi.add_apply, Pi.neg_apply]
  have hzero : MemLp (Qn.firstTrace 0) 2 volume := Qn.firstTrace_memLp 0
  have hone : MemLp (Qn.firstTrace 1) 2 volume := Qn.firstTrace_memLp 1
  have hpoint (t : ℝ) :
      RiemannianRellichConormal.conormal e C P Qn t ^ 2 ≤
        2 * B^2 * (Qn.firstTrace 0 t ^ 2 + Qn.firstTrace 1 t ^ 2) := by
    let c₀ := RiemannianBoundaryRellichCoefficient.normalizedCoefficient
      e C P (boundaryPoint t) 0 0
    let c₁ := RiemannianBoundaryRellichCoefficient.normalizedCoefficient
      e C P (boundaryPoint t) 0 1
    let x := Qn.firstTrace 0 t
    let y := Qn.firstTrace 1 t
    have hc₀ : c₀^2 ≤ B^2 := by
      calc
        c₀^2 = |c₀|^2 := (sq_abs c₀).symm
        _ ≤ B^2 := (sq_le_sq₀ (abs_nonneg c₀) hB).2
          (by simpa [Real.norm_eq_abs] using hcoeff 0 t)
    have hc₁ : c₁^2 ≤ B^2 := by
      calc
        c₁^2 = |c₁|^2 := (sq_abs c₁).symm
        _ ≤ B^2 := (sq_le_sq₀ (abs_nonneg c₁) hB).2
          (by simpa [Real.norm_eq_abs] using hcoeff 1 t)
    have hx : (c₀ * x)^2 ≤ B^2 * x^2 := by
      simp only [mul_pow]
      exact mul_le_mul_of_nonneg_right hc₀ (sq_nonneg x)
    have hy : (c₁ * y)^2 ≤ B^2 * y^2 := by
      simp only [mul_pow]
      exact mul_le_mul_of_nonneg_right hc₁ (sq_nonneg y)
    have hadd : (c₀ * x + c₁ * y)^2 ≤
        2 * ((c₀ * x)^2 + (c₁ * y)^2) := by
      nlinarith [sq_nonneg (c₀ * x - c₁ * y)]
    unfold RiemannianRellichConormal.conormal
    simp only [Fin.sum_univ_two, neg_sq]
    nlinarith
  have hright : Integrable
      (fun t ↦ 2 * B^2 * (Qn.firstTrace 0 t ^ 2 + Qn.firstTrace 1 t ^ 2))
      volume :=
    (hzero.integrable_sq.add hone.integrable_sq).const_mul (2 * B^2)
  calc
    (∫ t, (RiemannianRellichConormal.conormal e C P Qn t)^2) ≤
        ∫ t, 2 * B^2 * (Qn.firstTrace 0 t ^ 2 + Qn.firstTrace 1 t ^ 2) :=
      integral_mono hconormal.integrable_sq hright hpoint
    _ = 2 * B^2 * ((∫ t, (Qn.firstTrace 0 t)^2) +
        ∫ t, (Qn.firstTrace 1 t)^2) := by
      rw [integral_const_mul, integral_add hzero.integrable_sq hone.integrable_sq]

/-- If the original tangential trace vanishes, the normalized conormal mass
is controlled by the normalized normal trace alone. -/
theorem normalized_conormal_mass_le_normal_of_tangent_zero
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
      (hcut : ∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1)
      {err : ℝ} (herr : 0 ≤ err)
      (hclose : ∀ x ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P x i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
      {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
      (Q : UpperGreenW22Data f J H)
      (htangent : Q.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ)),
      let Qn := RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Q
      let B := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1
      (∫ t, (RiemannianRellichConormal.conormal e C P Qn t)^2) ≤
        2 * B^2 * ∫ t, (Qn.firstTrace 0 t)^2 := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro C P hcut err herr hclose f J H Q htangent
  let Qn := RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Q
  let B := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
    (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1
  have hbase := normalized_conormal_mass_le_traces
    e g C P hcut herr hclose Q
  have htangentN : Qn.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) :=
    BoundaryMatrixGreenTransport.normalizedFirstTrace_one_zero
      (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P)
      (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix_zero_zero_pos
        e C P) Q htangent
  have htangentIntegral : (∫ t, (Qn.firstTrace 1 t)^2) = 0 := by
    rw [integral_congr_ae (htangentN.mono fun _ ht ↦
      congrArg (fun y : ℝ ↦ y^2) ht)]
    simp
  dsimp only [Qn, B] at hbase ⊢
  rw [htangentIntegral, add_zero] at hbase
  exact hbase

/-- The normalized Rellich conormal controls the genuine physical conormal
square mass on the unit plateau of the same cutoff.  Both positive factors in
front of the physical mass depend only on the fixed patch geometry: the
boundary-density lower bound and the exact frozen normalization Jacobian. -/
theorem PoissonGreenConormalData.physical_plateau_mass_le_normalized
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
      (hcut : ∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1)
      {err : ℝ} (herr : 0 ≤ err)
      (hclose : ∀ x ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P x i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
      {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {s : ℝ}
      (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
        S ρ G v J z₀ s)
      (η : CoordinatePlane → ℝ) (hηU : tsupport η ⊆ D.U)
      (hηpatch : ∀ x ∈ tsupport η,
        P.cutoff
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
      {fη : CoordinatePlane → ℝ} {Jη : Fin 2 → CoordinatePlane → ℝ}
      {Hη : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
      (Qη : UpperGreenW22Data fη Jη Hη)
      (hJη : ∀ i, tsupport (Jη i) ⊆ tsupport η)
      (hHη : ∀ i j, tsupport (Hη i j) ⊆ tsupport η)
      (hfirstTrace : ∀ i t, Qη.firstTrace i t =
        η (boundaryPoint t) * D.Q.firstTrace i t +
          fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
            D.Q.valueTrace t),
      let O := interior {x | η x = 1}
      let K := FullChartBoundaryParameter.parameterDomain e P.modelPoint
        (C.centres P.chartIndex) ∩ {t | boundaryPoint t ∈ O}
      ∃ κ : ℝ, 0 < κ ∧
        κ * RiemannianNormalizedRobinConormal.datumFactor e C P *
            (∫ t in K, RiemannianBoundaryLength.density e g P.modelPoint
                (C.centres P.chartIndex) t *
              (reading e (C.centres P.chartIndex) P.modelPoint D.Q t)^2) ≤
          ∫ t, (RiemannianRellichConormal.conormal e C P
            (RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Qη) t)^2 := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro C P hcut err herr hclose S ρ G v J z₀ s D η hηU hηpatch
    fη Jη Hη Qη hJη hHη hfirstTrace
  let d := fun t ↦ RiemannianBoundaryLength.density e g P.modelPoint
    (C.centres P.chartIndex) t
  let r := reading e (C.centres P.chartIndex) P.modelPoint D.Q
  let R := fun t ↦ d t * r t
  let c := RiemannianNormalizedRobinConormal.correctedDatum e C P η 0 R
  let N := RiemannianNormalizedRobinConormal.normalizedDatum e C P η 0 R
  let Qn := RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Qη
  let O := interior {x | η x = 1}
  let K := FullChartBoundaryParameter.parameterDomain e P.modelPoint
    (C.centres P.chartIndex) ∩ {t | boundaryPoint t ∈ O}
  obtain ⟨κ, hκ, hκlower⟩ := exists_patch_density_lower_bound e g C P
  refine ⟨κ, hκ, ?_⟩
  have heq :=
    SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.normalized_conormal_eq_density_reading
      e g C P D η hηU hηpatch Qη hJη hHη hfirstTrace
  have hN : MemLp N 2 volume := by
    exact RiemannianNormalizedRobinConormal.normalizedDatum_memLp
      e C P hcut herr hclose Qη η 0 R (by simpa only [N, R, d, r, Qn] using heq)
  have hc : MemLp c 2 volume :=
    RiemannianNormalizedRobinConormal.correctedDatum_memLp e C P η 0 R hN
  have hK : MeasurableSet K :=
    (FullChartBoundaryParameter.isOpen_parameterDomain e P.modelPoint
      (C.centres P.chartIndex) P.modelPoint_mem_frontier).measurableSet.inter
      ((isOpen_interior.preimage
        HalfSpaceWeakTraceOperator.continuous_boundaryPoint).measurableSet)
  have hlocal :
      (∫ t in K, κ * (d t * (r t)^2)) ≤ ∫ t in K, (c t)^2 := by
    apply integral_mono_of_nonneg
    · filter_upwards [ae_restrict_mem hK] with t ht
      exact mul_nonneg hκ.le (mul_nonneg
        (RiemannianBoundaryLength.density_pos e g P.modelPoint
          (C.centres P.chartIndex) ht.1).le (sq_nonneg _))
    · exact hc.integrable_sq.integrableOn
    · filter_upwards [ae_restrict_mem hK] with t ht
      have hηone : η (boundaryPoint t) = 1 :=
        (interior_subset : O ⊆ {x | η x = 1}) ht.2
      have hs : boundaryPoint t ∈ tsupport η :=
        subset_tsupport η (mem_support.mpr (by rw [hηone]; norm_num))
      have hlower := hκlower η hηpatch t hs
      have hd : 0 ≤ d t :=
        (RiemannianBoundaryLength.density_pos e g P.modelPoint
          (C.centres P.chartIndex) ht.1).le
      have hκd : κ * d t ≤ d t * d t :=
        mul_le_mul_of_nonneg_right hlower hd
      have hcd : c t = d t * r t := by
        simp only [c, R, RiemannianNormalizedRobinConormal.correctedDatum,
          Pi.zero_apply, mul_zero, sub_zero, hηone, one_mul]
      rw [hcd]
      calc
        κ * (d t * (r t)^2) = (κ * d t) * (r t)^2 := by ring
        _ ≤ (d t * d t) * (r t)^2 :=
          mul_le_mul_of_nonneg_right hκd (sq_nonneg _)
        _ = (d t * r t)^2 := by ring
  have hbase :
      κ * (∫ t in K, d t * (r t)^2) ≤ ∫ t, (c t)^2 := by
    calc
      κ * (∫ t in K, d t * (r t)^2) =
          ∫ t in K, κ * (d t * (r t)^2) := by
            rw [integral_const_mul]
      _ ≤ ∫ t in K, (c t)^2 := hlocal
      _ ≤ ∫ t, (c t)^2 :=
        setIntegral_le_integral hc.integrable_sq
          (Filter.Eventually.of_forall fun t ↦ sq_nonneg (c t))
  have hnorm :
      (∫ t, (N t)^2) =
        RiemannianNormalizedRobinConormal.datumFactor e C P *
          ∫ t, (c t)^2 := by
    simpa only [N, c] using
      RiemannianNormalizedRobinConormal.normalizedDatum_integral_sq
        e C P η 0 R
  have hmass :
      (∫ t, (N t)^2) =
        ∫ t, (RiemannianRellichConormal.conormal e C P Qn t)^2 := by
    apply integral_congr_ae
    filter_upwards [heq] with t ht
    exact congrArg (fun x : ℝ ↦ x ^ 2) ht.symm
  dsimp only [d, r, Qn] at hmass ⊢
  calc
    κ * RiemannianNormalizedRobinConormal.datumFactor e C P *
          (∫ t in K, RiemannianBoundaryLength.density e g P.modelPoint
              (C.centres P.chartIndex) t *
            (reading e (C.centres P.chartIndex) P.modelPoint D.Q t)^2) =
        RiemannianNormalizedRobinConormal.datumFactor e C P *
          (κ * ∫ t in K, d t * (r t)^2) := by ring
    _ ≤ RiemannianNormalizedRobinConormal.datumFactor e C P *
        ∫ t, (c t)^2 :=
      mul_le_mul_of_nonneg_left hbase
        (RiemannianNormalizedRobinConormal.datumFactor_pos e C P).le
    _ = ∫ t, (N t)^2 := hnorm.symm
    _ = _ := hmass

/-- A prescribed positive lower bound for the boundary density gives the
physical estimate on any measurable parameter subset of the unit plateau.
Keeping this number as an input is essential when the same fixed geometric
weight is used later in a finite-cover endpoint. -/
theorem PoissonGreenConormalData.physical_parameter_subset_mass_le_normalized_with_density
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
      (hcut : ∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1)
      {err : ℝ} (herr : 0 ≤ err)
      (hclose : ∀ x ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P x i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
      {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {s : ℝ}
      (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
        S ρ G v J z₀ s)
      (η : CoordinatePlane → ℝ) (hηU : tsupport η ⊆ D.U)
      (hηpatch : ∀ x ∈ tsupport η,
        P.cutoff
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
      (κ : ℝ) (hκ : 0 < κ)
      (hκlower : ∀ t, boundaryPoint t ∈ tsupport η →
        κ ≤ RiemannianBoundaryLength.density e g P.modelPoint
          (C.centres P.chartIndex) t)
      {fη : CoordinatePlane → ℝ} {Jη : Fin 2 → CoordinatePlane → ℝ}
      {Hη : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
      (Qη : UpperGreenW22Data fη Jη Hη)
      (hJη : ∀ i, tsupport (Jη i) ⊆ tsupport η)
      (hHη : ∀ i j, tsupport (Hη i j) ⊆ tsupport η)
      (hfirstTrace : ∀ i t, Qη.firstTrace i t =
        η (boundaryPoint t) * D.Q.firstTrace i t +
          fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
            D.Q.valueTrace t)
      (K₀ : Set ℝ) (hK₀ : MeasurableSet K₀)
      (hK₀subset : K₀ ⊆
        FullChartBoundaryParameter.parameterDomain e P.modelPoint
            (C.centres P.chartIndex) ∩
          {t | boundaryPoint t ∈ interior {x | η x = 1}}),
      κ * RiemannianNormalizedRobinConormal.datumFactor e C P *
            (∫ t in K₀, RiemannianBoundaryLength.density e g P.modelPoint
                (C.centres P.chartIndex) t *
              (reading e (C.centres P.chartIndex) P.modelPoint D.Q t)^2) ≤
          ∫ t, (RiemannianRellichConormal.conormal e C P
            (RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Qη) t)^2 := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro C P hcut err herr hclose S ρ G v J z₀ s D η hηU hηpatch
    κ hκ hκlower fη Jη Hη Qη hJη hHη hfirstTrace K₀ hK₀ hK₀subset
  let d := fun t ↦ RiemannianBoundaryLength.density e g P.modelPoint
    (C.centres P.chartIndex) t
  let r := reading e (C.centres P.chartIndex) P.modelPoint D.Q
  let R := fun t ↦ d t * r t
  let c := RiemannianNormalizedRobinConormal.correctedDatum e C P η 0 R
  let N := RiemannianNormalizedRobinConormal.normalizedDatum e C P η 0 R
  let Qn := RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Qη
  have heq :=
    SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.normalized_conormal_eq_density_reading
      e g C P D η hηU hηpatch Qη hJη hHη hfirstTrace
  have hN : MemLp N 2 volume := by
    exact RiemannianNormalizedRobinConormal.normalizedDatum_memLp
      e C P hcut herr hclose Qη η 0 R (by simpa only [N, R, d, r, Qn] using heq)
  have hc : MemLp c 2 volume :=
    RiemannianNormalizedRobinConormal.correctedDatum_memLp e C P η 0 R hN
  have hlocal :
      (∫ t in K₀, κ * (d t * (r t)^2)) ≤ ∫ t in K₀, (c t)^2 := by
    apply integral_mono_of_nonneg
    · filter_upwards [ae_restrict_mem hK₀] with t ht
      have htD := (hK₀subset ht).1
      exact mul_nonneg hκ.le (mul_nonneg
        (RiemannianBoundaryLength.density_pos e g P.modelPoint
          (C.centres P.chartIndex) htD).le (sq_nonneg _))
    · exact hc.integrable_sq.integrableOn
    · filter_upwards [ae_restrict_mem hK₀] with t ht
      have htK := hK₀subset ht
      have hηone : η (boundaryPoint t) = 1 :=
        (interior_subset : interior {x | η x = 1} ⊆ {x | η x = 1}) htK.2
      have hs : boundaryPoint t ∈ tsupport η :=
        subset_tsupport η (mem_support.mpr (by rw [hηone]; norm_num))
      have hlower := hκlower t hs
      have hd : 0 ≤ d t :=
        (RiemannianBoundaryLength.density_pos e g P.modelPoint
          (C.centres P.chartIndex) htK.1).le
      have hκd : κ * d t ≤ d t * d t :=
        mul_le_mul_of_nonneg_right hlower hd
      have hcd : c t = d t * r t := by
        simp only [c, R, RiemannianNormalizedRobinConormal.correctedDatum,
          Pi.zero_apply, mul_zero, sub_zero, hηone, one_mul]
      rw [hcd]
      calc
        κ * (d t * (r t)^2) = (κ * d t) * (r t)^2 := by ring
        _ ≤ (d t * d t) * (r t)^2 :=
          mul_le_mul_of_nonneg_right hκd (sq_nonneg _)
        _ = (d t * r t)^2 := by ring
  have hbase :
      κ * (∫ t in K₀, d t * (r t)^2) ≤ ∫ t, (c t)^2 := by
    calc
      κ * (∫ t in K₀, d t * (r t)^2) =
          ∫ t in K₀, κ * (d t * (r t)^2) := by rw [integral_const_mul]
      _ ≤ ∫ t in K₀, (c t)^2 := hlocal
      _ ≤ ∫ t, (c t)^2 :=
        setIntegral_le_integral hc.integrable_sq
          (Filter.Eventually.of_forall fun t ↦ sq_nonneg (c t))
  have hnorm :
      (∫ t, (N t)^2) =
        RiemannianNormalizedRobinConormal.datumFactor e C P *
          ∫ t, (c t)^2 := by
    simpa only [N, c] using
      RiemannianNormalizedRobinConormal.normalizedDatum_integral_sq
        e C P η 0 R
  have hmass :
      (∫ t, (N t)^2) =
        ∫ t, (RiemannianRellichConormal.conormal e C P Qn t)^2 := by
    apply integral_congr_ae
    filter_upwards [heq] with t ht
    exact congrArg (fun x : ℝ ↦ x ^ 2) ht.symm
  dsimp only [d, r, Qn] at hmass ⊢
  calc
    κ * RiemannianNormalizedRobinConormal.datumFactor e C P *
          (∫ t in K₀, RiemannianBoundaryLength.density e g P.modelPoint
              (C.centres P.chartIndex) t *
            (reading e (C.centres P.chartIndex) P.modelPoint D.Q t)^2) =
        RiemannianNormalizedRobinConormal.datumFactor e C P *
          (κ * ∫ t in K₀, d t * (r t)^2) := by ring
    _ ≤ RiemannianNormalizedRobinConormal.datumFactor e C P *
        ∫ t, (c t)^2 :=
      mul_le_mul_of_nonneg_left hbase
        (RiemannianNormalizedRobinConormal.datumFactor_pos e C P).le
    _ = ∫ t, (N t)^2 := hnorm.symm
    _ = _ := hmass

/-- The same physical estimate holds on any measurable parameter subset of
the unit plateau.  This form is suited to a compact physical core whose exact
coordinate image is known to lie in the plateau. -/
theorem PoissonGreenConormalData.physical_parameter_subset_mass_le_normalized
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
      (hcut : ∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1)
      {err : ℝ} (herr : 0 ≤ err)
      (hclose : ∀ x ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P x i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
      {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {s : ℝ}
      (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
        S ρ G v J z₀ s)
      (η : CoordinatePlane → ℝ) (hηU : tsupport η ⊆ D.U)
      (hηpatch : ∀ x ∈ tsupport η,
        P.cutoff
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
      {fη : CoordinatePlane → ℝ} {Jη : Fin 2 → CoordinatePlane → ℝ}
      {Hη : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
      (Qη : UpperGreenW22Data fη Jη Hη)
      (hJη : ∀ i, tsupport (Jη i) ⊆ tsupport η)
      (hHη : ∀ i j, tsupport (Hη i j) ⊆ tsupport η)
      (hfirstTrace : ∀ i t, Qη.firstTrace i t =
        η (boundaryPoint t) * D.Q.firstTrace i t +
          fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
            D.Q.valueTrace t)
      (K₀ : Set ℝ) (hK₀ : MeasurableSet K₀)
      (hK₀subset : K₀ ⊆
        FullChartBoundaryParameter.parameterDomain e P.modelPoint
            (C.centres P.chartIndex) ∩
          {t | boundaryPoint t ∈ interior {x | η x = 1}}),
      ∃ κ : ℝ, 0 < κ ∧
        κ * RiemannianNormalizedRobinConormal.datumFactor e C P *
            (∫ t in K₀, RiemannianBoundaryLength.density e g P.modelPoint
                (C.centres P.chartIndex) t *
              (reading e (C.centres P.chartIndex) P.modelPoint D.Q t)^2) ≤
          ∫ t, (RiemannianRellichConormal.conormal e C P
            (RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Qη) t)^2 := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro C P hcut err herr hclose S ρ G v J z₀ s D η hηU hηpatch
    fη Jη Hη Qη hJη hHη hfirstTrace K₀ hK₀ hK₀subset
  let d := fun t ↦ RiemannianBoundaryLength.density e g P.modelPoint
    (C.centres P.chartIndex) t
  let r := reading e (C.centres P.chartIndex) P.modelPoint D.Q
  let R := fun t ↦ d t * r t
  let c := RiemannianNormalizedRobinConormal.correctedDatum e C P η 0 R
  let N := RiemannianNormalizedRobinConormal.normalizedDatum e C P η 0 R
  let Qn := RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Qη
  obtain ⟨κ, hκ, hκlower⟩ := exists_patch_density_lower_bound e g C P
  refine ⟨κ, hκ, ?_⟩
  have heq :=
    SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.normalized_conormal_eq_density_reading
      e g C P D η hηU hηpatch Qη hJη hHη hfirstTrace
  have hN : MemLp N 2 volume := by
    exact RiemannianNormalizedRobinConormal.normalizedDatum_memLp
      e C P hcut herr hclose Qη η 0 R (by simpa only [N, R, d, r, Qn] using heq)
  have hc : MemLp c 2 volume :=
    RiemannianNormalizedRobinConormal.correctedDatum_memLp e C P η 0 R hN
  have hlocal :
      (∫ t in K₀, κ * (d t * (r t)^2)) ≤ ∫ t in K₀, (c t)^2 := by
    apply integral_mono_of_nonneg
    · filter_upwards [ae_restrict_mem hK₀] with t ht
      have htD := (hK₀subset ht).1
      exact mul_nonneg hκ.le (mul_nonneg
        (RiemannianBoundaryLength.density_pos e g P.modelPoint
          (C.centres P.chartIndex) htD).le (sq_nonneg _))
    · exact hc.integrable_sq.integrableOn
    · filter_upwards [ae_restrict_mem hK₀] with t ht
      have htK := hK₀subset ht
      have hηone : η (boundaryPoint t) = 1 :=
        (interior_subset : interior {x | η x = 1} ⊆ {x | η x = 1}) htK.2
      have hs : boundaryPoint t ∈ tsupport η :=
        subset_tsupport η (mem_support.mpr (by rw [hηone]; norm_num))
      have hlower := hκlower η hηpatch t hs
      have hd : 0 ≤ d t :=
        (RiemannianBoundaryLength.density_pos e g P.modelPoint
          (C.centres P.chartIndex) htK.1).le
      have hκd : κ * d t ≤ d t * d t :=
        mul_le_mul_of_nonneg_right hlower hd
      have hcd : c t = d t * r t := by
        simp only [c, R, RiemannianNormalizedRobinConormal.correctedDatum,
          Pi.zero_apply, mul_zero, sub_zero, hηone, one_mul]
      rw [hcd]
      calc
        κ * (d t * (r t)^2) = (κ * d t) * (r t)^2 := by ring
        _ ≤ (d t * d t) * (r t)^2 :=
          mul_le_mul_of_nonneg_right hκd (sq_nonneg _)
        _ = (d t * r t)^2 := by ring
  have hbase :
      κ * (∫ t in K₀, d t * (r t)^2) ≤ ∫ t, (c t)^2 := by
    calc
      κ * (∫ t in K₀, d t * (r t)^2) =
          ∫ t in K₀, κ * (d t * (r t)^2) := by rw [integral_const_mul]
      _ ≤ ∫ t in K₀, (c t)^2 := hlocal
      _ ≤ ∫ t, (c t)^2 :=
        setIntegral_le_integral hc.integrable_sq
          (Filter.Eventually.of_forall fun t ↦ sq_nonneg (c t))
  have hnorm :
      (∫ t, (N t)^2) =
        RiemannianNormalizedRobinConormal.datumFactor e C P *
          ∫ t, (c t)^2 := by
    simpa only [N, c] using
      RiemannianNormalizedRobinConormal.normalizedDatum_integral_sq
        e C P η 0 R
  have hmass :
      (∫ t, (N t)^2) =
        ∫ t, (RiemannianRellichConormal.conormal e C P Qn t)^2 := by
    apply integral_congr_ae
    filter_upwards [heq] with t ht
    exact congrArg (fun x : ℝ ↦ x ^ 2) ht.symm
  dsimp only [d, r, Qn] at hmass ⊢
  calc
    κ * RiemannianNormalizedRobinConormal.datumFactor e C P *
          (∫ t in K₀, RiemannianBoundaryLength.density e g P.modelPoint
              (C.centres P.chartIndex) t *
            (reading e (C.centres P.chartIndex) P.modelPoint D.Q t)^2) =
        RiemannianNormalizedRobinConormal.datumFactor e C P *
          (κ * ∫ t in K₀, d t * (r t)^2) := by ring
    _ ≤ RiemannianNormalizedRobinConormal.datumFactor e C P *
        ∫ t, (c t)^2 :=
      mul_le_mul_of_nonneg_left hbase
        (RiemannianNormalizedRobinConormal.datumFactor_pos e C P).le
    _ = ∫ t, (N t)^2 := hnorm.symm
    _ = _ := hmass

/-- On a localized Green packet with zero tangential trace, the genuine
physical conormal square mass on any measurable part of the unit plateau is
controlled directly by the normalized normal trace. -/
theorem PoissonGreenConormalData.physical_parameter_subset_mass_le_normal_trace
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
      (hcut : ∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1)
      {err : ℝ} (herr : 0 ≤ err)
      (hclose : ∀ x ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P x i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
      {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {s : ℝ}
      (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
        S ρ G v J z₀ s)
      (η : CoordinatePlane → ℝ) (hηU : tsupport η ⊆ D.U)
      (hηpatch : ∀ x ∈ tsupport η,
        P.cutoff
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
      {fη : CoordinatePlane → ℝ} {Jη : Fin 2 → CoordinatePlane → ℝ}
      {Hη : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
      (Qη : UpperGreenW22Data fη Jη Hη)
      (hJη : ∀ i, tsupport (Jη i) ⊆ tsupport η)
      (hHη : ∀ i j, tsupport (Hη i j) ⊆ tsupport η)
      (hfirstTrace : ∀ i t, Qη.firstTrace i t =
        η (boundaryPoint t) * D.Q.firstTrace i t +
          fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
            D.Q.valueTrace t)
      (htangent : Qη.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ))
      (K₀ : Set ℝ) (hK₀ : MeasurableSet K₀)
      (hK₀subset : K₀ ⊆
        FullChartBoundaryParameter.parameterDomain e P.modelPoint
            (C.centres P.chartIndex) ∩
          {t | boundaryPoint t ∈ interior {x | η x = 1}}),
      let Qn := RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Qη
      let B := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1
      ∃ κ : ℝ, 0 < κ ∧
        κ * RiemannianNormalizedRobinConormal.datumFactor e C P *
            (∫ t in K₀, RiemannianBoundaryLength.density e g P.modelPoint
                (C.centres P.chartIndex) t *
              (reading e (C.centres P.chartIndex) P.modelPoint D.Q t)^2) ≤
          2 * B^2 * ∫ t, (Qn.firstTrace 0 t)^2 := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro C P hcut err herr hclose S ρ G v J z₀ s D η hηU hηpatch
    fη Jη Hη Qη hJη hHη hfirstTrace htangent K₀ hK₀ hK₀subset
  obtain ⟨κ, hκ, hphysical⟩ :=
    SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_parameter_subset_mass_le_normalized
      e g C P hcut herr hclose D η hηU hηpatch Qη hJη hHη hfirstTrace
        K₀ hK₀ hK₀subset
  refine ⟨κ, hκ, hphysical.trans ?_⟩
  exact normalized_conormal_mass_le_normal_of_tangent_zero
    e g C P hcut herr hclose Qη htangent

/-- On a localized Green packet with zero tangential trace, the genuine
physical conormal square mass on the plateau is controlled directly by the
normalized normal trace.  This is the chartwise physical output needed by the
reverse Rellich argument. -/
theorem PoissonGreenConormalData.physical_plateau_mass_le_normal_trace
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
      (hcut : ∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1)
      {err : ℝ} (herr : 0 ≤ err)
      (hclose : ∀ x ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P x i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
      {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {s : ℝ}
      (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
        S ρ G v J z₀ s)
      (η : CoordinatePlane → ℝ) (hηU : tsupport η ⊆ D.U)
      (hηpatch : ∀ x ∈ tsupport η,
        P.cutoff
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
      {fη : CoordinatePlane → ℝ} {Jη : Fin 2 → CoordinatePlane → ℝ}
      {Hη : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
      (Qη : UpperGreenW22Data fη Jη Hη)
      (hJη : ∀ i, tsupport (Jη i) ⊆ tsupport η)
      (hHη : ∀ i j, tsupport (Hη i j) ⊆ tsupport η)
      (hfirstTrace : ∀ i t, Qη.firstTrace i t =
        η (boundaryPoint t) * D.Q.firstTrace i t +
          fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
            D.Q.valueTrace t)
      (htangent : Qη.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ)),
      let O := interior {x | η x = 1}
      let K := FullChartBoundaryParameter.parameterDomain e P.modelPoint
        (C.centres P.chartIndex) ∩ {t | boundaryPoint t ∈ O}
      let Qn := RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Qη
      let B := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1
      ∃ κ : ℝ, 0 < κ ∧
        κ * RiemannianNormalizedRobinConormal.datumFactor e C P *
            (∫ t in K, RiemannianBoundaryLength.density e g P.modelPoint
                (C.centres P.chartIndex) t *
              (reading e (C.centres P.chartIndex) P.modelPoint D.Q t)^2) ≤
          2 * B^2 * ∫ t, (Qn.firstTrace 0 t)^2 := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro C P hcut err herr hclose S ρ G v J z₀ s D η hηU hηpatch
    fη Jη Hη Qη hJη hHη hfirstTrace htangent
  obtain ⟨κ, hκ, hphysical⟩ :=
    SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_plateau_mass_le_normalized
      e g C P hcut herr hclose D η hηU hηpatch Qη hJη hHη hfirstTrace
  refine ⟨κ, hκ, hphysical.trans ?_⟩
  exact normalized_conormal_mass_le_normal_of_tangent_zero
    e g C P hcut herr hclose Qη htangent

/-- The sourced reverse Rellich estimate controls the genuine physical
conormal mass on one cutoff plateau.  The right-hand side is exactly the two
bulk first-order masses and the localized physical-source bound returned by
`NormalizedSourceEstimate.exists_normal_trace_bound`; no auxiliary boundary
row remains. -/
theorem NormalizedSourceEstimate.exists_physical_plateau_bound
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
      (hcut : ∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1)
      {err : ℝ} (herr : 0 ≤ err)
      (hclose : ∀ x ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P x i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
      (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err) ≤
            1 / 2)
      {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {s : ℝ}
      (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
        S ρ G v J z₀ s)
      (η : CoordinatePlane → ℝ) (hηc : HasCompactSupport η)
      (hηU : tsupport η ⊆ D.U)
      (hηpatch : ∀ x ∈ tsupport η,
        P.cutoff
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
      (h : NormalizedSourceEstimate e C P D η),
      let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
      let r := fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
        (coordinateAxis i) (coordinateAxis j)
      let Kₛ := tsupport D.a ∩ upperHalfPlane
      let rawSource := fun x ↦ area (I e) (halfSpaceBasis e)
        (C.centres P.chartIndex)
        ((extChartAt (I e) (C.centres P.chartIndex)).symm
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) *
        (S.indicator ρ)
          ((extChartAt (I e) (C.centres P.chartIndex)).symm
            ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x))
      let R := Kₛ.indicator (fun x ↦ D.a x * rawSource x)
      let O := interior {x | η x = 1}
      let K := FullChartBoundaryParameter.parameterDomain e P.modelPoint
        (C.centres P.chartIndex) ∩ {t | boundaryPoint t ∈ O}
      let B := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1
      ∃ C₁ C₀ κ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 < κ ∧
        κ * RiemannianNormalizedRobinConormal.datumFactor e C P *
            (∫ t in K, RiemannianBoundaryLength.density e g P.modelPoint
                (C.centres P.chartIndex) t *
              (reading e (C.centres P.chartIndex) P.modelPoint D.Q t)^2) ≤
          4 * B^2 *
            (C₁ * ((∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
                  e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 0 x ^ 2
                    ∂(volume.restrict upperHalfPlane)) +
                (∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
                  e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 1 x ^ 2
                    ∂(volume.restrict upperHalfPlane))) +
              RiemannianRellichSourceNorm.factor e C P *
                (2 * ((∫ x, (R x)^2 ∂(volume.restrict upperHalfPlane)) +
                  C₀ * ((∫ x in tsupport η, (D.χ x * v x)^2
                        ∂(volume.restrict upperHalfPlane)) +
                    ∑ i, ∫ x in tsupport η, (q i x)^2
                      ∂(volume.restrict upperHalfPlane))))) := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro C P hcut err herr hclose hsmall S ρ G v J z₀ s D η hηc hηU hηpatch h
  let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
  let r := fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
    (coordinateAxis i) (coordinateAxis j)
  let Kₛ := tsupport D.a ∩ upperHalfPlane
  let rawSource := fun x ↦ area (I e) (halfSpaceBasis e)
    (C.centres P.chartIndex)
    ((extChartAt (I e) (C.centres P.chartIndex)).symm
      ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) *
    (S.indicator ρ)
      ((extChartAt (I e) (C.centres P.chartIndex)).symm
        ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x))
  let R := Kₛ.indicator (fun x ↦ D.a x * rawSource x)
  let B := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
    (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1
  obtain ⟨C₁, C₀, Qη, hC₁, hC₀, _hvalue, htangent, hfirstTrace,
      hJη, hHη, htrace⟩ :=
    NormalizedSourceEstimate.exists_normal_trace_bound
      e C P hcut herr hclose hsmall D η hηc h
  obtain ⟨κ, hκ, hphysical⟩ :=
    SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_plateau_mass_le_normal_trace
      e g C P hcut herr hclose D η hηU hηpatch Qη hJη hHη hfirstTrace htangent
  refine ⟨C₁, C₀, κ, hC₁, hC₀, hκ, hphysical.trans ?_⟩
  dsimp only [B] at htrace ⊢
  calc
    2 *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
              (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1) ^ 2 *
        ∫ t, (RiemannianBoundaryGreenTransport.normalizedFirstTrace e C P Qη 0 t)^2 =
      (4 *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
              (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1) ^ 2) *
        ((1 / 2 : ℝ) *
          ∫ t, (RiemannianBoundaryGreenTransport.normalizedFirstTrace e C P Qη 0 t)^2) := by
            ring
    _ ≤ (4 *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
              (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1) ^ 2) *
        (C₁ * ((∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
              e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 0 x ^ 2
                ∂(volume.restrict upperHalfPlane)) +
            (∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
              e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 1 x ^ 2
                ∂(volume.restrict upperHalfPlane))) +
          RiemannianRellichSourceNorm.factor e C P *
            (2 * ((∫ x, (R x)^2 ∂(volume.restrict upperHalfPlane)) +
              C₀ * ((∫ x in tsupport η, (D.χ x * v x)^2
                    ∂(volume.restrict upperHalfPlane)) +
                ∑ i, ∫ x in tsupport η, (q i x)^2
                  ∂(volume.restrict upperHalfPlane))))) :=
      mul_le_mul_of_nonneg_left (by simpa only [q, Kₛ, rawSource, R] using htrace)
        (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = _ := by ring

/-- The sourced reverse Rellich estimate on an arbitrary measurable subset of
the unit plateau.  This is the form used for the exact coordinate image of a
compact physical core. -/
theorem NormalizedSourceEstimate.exists_physical_parameter_subset_bound
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
      (hcut : ∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1)
      {err : ℝ} (herr : 0 ≤ err)
      (hclose : ∀ x ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P x i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
      (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err) ≤
            1 / 2)
      {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {s : ℝ}
      (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
        S ρ G v J z₀ s)
      (η : CoordinatePlane → ℝ) (hηc : HasCompactSupport η)
      (hηU : tsupport η ⊆ D.U)
      (hηpatch : ∀ x ∈ tsupport η,
        P.cutoff
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
      (h : NormalizedSourceEstimate e C P D η)
      (K₀ : Set ℝ) (hK₀ : MeasurableSet K₀)
      (hK₀subset : K₀ ⊆
        FullChartBoundaryParameter.parameterDomain e P.modelPoint
            (C.centres P.chartIndex) ∩
          {t | boundaryPoint t ∈ interior {x | η x = 1}}),
      let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
      let Kₛ := tsupport D.a ∩ upperHalfPlane
      let rawSource := fun x ↦ area (I e) (halfSpaceBasis e)
        (C.centres P.chartIndex)
        ((extChartAt (I e) (C.centres P.chartIndex)).symm
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) *
        (S.indicator ρ)
          ((extChartAt (I e) (C.centres P.chartIndex)).symm
            ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x))
      let R := Kₛ.indicator (fun x ↦ D.a x * rawSource x)
      let B := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1
      ∃ C₁ C₀ κ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 < κ ∧
        κ * RiemannianNormalizedRobinConormal.datumFactor e C P *
            (∫ t in K₀, RiemannianBoundaryLength.density e g P.modelPoint
                (C.centres P.chartIndex) t *
              (reading e (C.centres P.chartIndex) P.modelPoint D.Q t)^2) ≤
          4 * B^2 *
            (C₁ * ((∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
                  e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 0 x ^ 2
                    ∂(volume.restrict upperHalfPlane)) +
                (∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
                  e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 1 x ^ 2
                    ∂(volume.restrict upperHalfPlane))) +
              RiemannianRellichSourceNorm.factor e C P *
                (2 * ((∫ x, (R x)^2 ∂(volume.restrict upperHalfPlane)) +
                  C₀ * ((∫ x in tsupport η, (D.χ x * v x)^2
                        ∂(volume.restrict upperHalfPlane)) +
                    ∑ i, ∫ x in tsupport η, (q i x)^2
                      ∂(volume.restrict upperHalfPlane))))) := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro C P hcut err herr hclose hsmall S ρ G v J z₀ s D η hηc hηU hηpatch h
    K₀ hK₀ hK₀subset
  let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
  let Kₛ := tsupport D.a ∩ upperHalfPlane
  let rawSource := fun x ↦ area (I e) (halfSpaceBasis e)
    (C.centres P.chartIndex)
    ((extChartAt (I e) (C.centres P.chartIndex)).symm
      ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) *
    (S.indicator ρ)
      ((extChartAt (I e) (C.centres P.chartIndex)).symm
        ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x))
  let R := Kₛ.indicator (fun x ↦ D.a x * rawSource x)
  let B := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
    (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1
  obtain ⟨C₁, C₀, Qη, hC₁, hC₀, _hvalue, htangent, hfirstTrace,
      hJη, hHη, htrace⟩ :=
    NormalizedSourceEstimate.exists_normal_trace_bound
      e C P hcut herr hclose hsmall D η hηc h
  obtain ⟨κ, hκ, hphysical⟩ :=
    SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_parameter_subset_mass_le_normal_trace
      e g C P hcut herr hclose D η hηU hηpatch Qη hJη hHη hfirstTrace htangent
        K₀ hK₀ hK₀subset
  refine ⟨C₁, C₀, κ, hC₁, hC₀, hκ, hphysical.trans ?_⟩
  dsimp only [B] at htrace ⊢
  calc
    2 *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
              (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1) ^ 2 *
        ∫ t, (RiemannianBoundaryGreenTransport.normalizedFirstTrace e C P Qη 0 t)^2 =
      (4 *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
              (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1) ^ 2) *
        ((1 / 2 : ℝ) *
          ∫ t, (RiemannianBoundaryGreenTransport.normalizedFirstTrace e C P Qη 0 t)^2) := by
            ring
    _ ≤ (4 *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
              (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1) ^ 2) *
        (C₁ * ((∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
              e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 0 x ^ 2
                ∂(volume.restrict upperHalfPlane)) +
            (∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
              e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 1 x ^ 2
                ∂(volume.restrict upperHalfPlane))) +
          RiemannianRellichSourceNorm.factor e C P *
            (2 * ((∫ x, (R x)^2 ∂(volume.restrict upperHalfPlane)) +
              C₀ * ((∫ x in tsupport η, (D.χ x * v x)^2
                    ∂(volume.restrict upperHalfPlane)) +
                ∑ i, ∫ x in tsupport η, (q i x)^2
                  ∂(volume.restrict upperHalfPlane))))) :=
      mul_le_mul_of_nonneg_left (by simpa only [q, Kₛ, rawSource, R] using htrace)
        (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = _ := by ring

/-- The physical subset estimate with both Rellich constants prescribed by
the fixed geometry.  This is the form needed to compare the identified
correction conormal with the previously bounded fixed-cover right-hand side. -/
theorem NormalizedSourceEstimateAt.physical_parameter_subset_bound_with_fixed_constants
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
      (hcut : ∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1)
      {err : ℝ} (herr : 0 ≤ err)
      (hclose : ∀ x ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P x i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
      (C₁ C₀ : ℝ)
      (hRellich : RiemannianBoundaryGreenTransport.UniformNormalizedNormalEstimate
        e C P C₁)
      {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {s : ℝ}
      (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
        S ρ G v J z₀ s)
      (η : CoordinatePlane → ℝ) (hηc : HasCompactSupport η)
      (hηU : tsupport η ⊆ D.U)
      (hηpatch : ∀ x ∈ tsupport η,
        P.cutoff
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
      (κ : ℝ) (hκ : 0 < κ)
      (hκlower : ∀ t, boundaryPoint t ∈ tsupport η →
        κ ≤ RiemannianBoundaryLength.density e g P.modelPoint
          (C.centres P.chartIndex) t)
      (h : NormalizedSourceEstimateAt e C P D η C₀)
      (K₀ : Set ℝ) (hK₀ : MeasurableSet K₀)
      (hK₀subset : K₀ ⊆
        FullChartBoundaryParameter.parameterDomain e P.modelPoint
            (C.centres P.chartIndex) ∩
          {t | boundaryPoint t ∈ interior {x | η x = 1}}),
      let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
      let Kₛ := tsupport D.a ∩ upperHalfPlane
      let rawSource := fun x ↦ area (I e) (halfSpaceBasis e)
        (C.centres P.chartIndex)
        ((extChartAt (I e) (C.centres P.chartIndex)).symm
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) *
        (S.indicator ρ)
          ((extChartAt (I e) (C.centres P.chartIndex)).symm
            ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x))
      let R := Kₛ.indicator (fun x ↦ D.a x * rawSource x)
      let B := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1
      κ * RiemannianNormalizedRobinConormal.datumFactor e C P *
            (∫ t in K₀, RiemannianBoundaryLength.density e g P.modelPoint
                (C.centres P.chartIndex) t *
              (reading e (C.centres P.chartIndex) P.modelPoint D.Q t)^2) ≤
          4 * B^2 *
            (C₁ * ((∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
                  e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 0 x ^ 2
                    ∂(volume.restrict upperHalfPlane)) +
                (∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
                  e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 1 x ^ 2
                    ∂(volume.restrict upperHalfPlane))) +
              RiemannianRellichSourceNorm.factor e C P *
                (2 * ((∫ x, (R x)^2 ∂(volume.restrict upperHalfPlane)) +
                  C₀ * ((∫ x in tsupport η, (D.χ x * v x)^2
                        ∂(volume.restrict upperHalfPlane)) +
                    ∑ i, ∫ x in tsupport η, (q i x)^2
                      ∂(volume.restrict upperHalfPlane))))) := by
  intro instMetric instContinuous instContDiff C P hcut err herr hclose
    C₁ C₀ hRellich S ρ G v J z₀ s D η hηc hηU hηpatch κ hκ hκlower
      h K₀ hK₀ hK₀subset
  let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
  let Kₛ := tsupport D.a ∩ upperHalfPlane
  let rawSource := fun x ↦ area (I e) (halfSpaceBasis e)
    (C.centres P.chartIndex)
    ((extChartAt (I e) (C.centres P.chartIndex)).symm
      ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) *
    (S.indicator ρ)
      ((extChartAt (I e) (C.centres P.chartIndex)).symm
        ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x))
  let R := Kₛ.indicator (fun x ↦ D.a x * rawSource x)
  let B := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
    (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1
  obtain ⟨Qη, _hvalue, htangent, hfirstTrace, hJη, hHη, htrace⟩ :=
    NormalizedSourceEstimateAt.exists_normal_trace_bound_with_constant
      e C P C₁ C₀ hRellich D η hηc h
  have hphysical :=
    SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_parameter_subset_mass_le_normalized_with_density
      e g C P hcut herr hclose D η hηU hηpatch κ hκ hκlower
        Qη hJη hHη hfirstTrace K₀ hK₀ hK₀subset
  exact hphysical.trans (by
    apply normalized_conormal_mass_le_normal_of_tangent_zero
      e g C P hcut herr hclose Qη htangent |>.trans
    dsimp only [B] at htrace ⊢
    calc
      2 *
            (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
                (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1) ^ 2 *
          ∫ t, (RiemannianBoundaryGreenTransport.normalizedFirstTrace e C P Qη 0 t)^2 =
        (4 *
            (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
                (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1) ^ 2) *
          ((1 / 2 : ℝ) *
            ∫ t, (RiemannianBoundaryGreenTransport.normalizedFirstTrace e C P Qη 0 t)^2) := by
              ring
      _ ≤ (4 *
            (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
                (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err + 1) ^ 2) *
          (C₁ * ((∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
                e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 0 x ^ 2
                  ∂(volume.restrict upperHalfPlane)) +
              (∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
                e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 1 x ^ 2
                  ∂(volume.restrict upperHalfPlane))) +
            RiemannianRellichSourceNorm.factor e C P *
              (2 * ((∫ x, (R x)^2 ∂(volume.restrict upperHalfPlane)) +
                C₀ * ((∫ x in tsupport η, (D.χ x * v x)^2
                      ∂(volume.restrict upperHalfPlane)) +
                  ∑ i, ∫ x in tsupport η, (q i x)^2
                    ∂(volume.restrict upperHalfPlane))))) :=
        mul_le_mul_of_nonneg_left (by simpa only [q, Kₛ, rawSource, R] using htrace)
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by ring)

end SteklovLean.RiemannianPoissonGreenPhysicalRellich

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physicalRow_eq_density_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physicalRow_eq_density_reading

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.normalized_conormal_eq_density_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.normalized_conormal_eq_density_reading

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.exists_patch_density_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.exists_patch_density_lower_bound

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.normalized_conormal_mass_le_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.normalized_conormal_mass_le_traces

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.normalized_conormal_mass_le_normal_of_tangent_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.normalized_conormal_mass_le_normal_of_tangent_zero

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_plateau_mass_le_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_plateau_mass_le_normalized

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_parameter_subset_mass_le_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_parameter_subset_mass_le_normalized

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_parameter_subset_mass_le_normalized_with_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_parameter_subset_mass_le_normalized_with_density

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_parameter_subset_mass_le_normal_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_parameter_subset_mass_le_normal_trace

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_plateau_mass_le_normal_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.PoissonGreenConormalData.physical_plateau_mass_le_normal_trace

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.NormalizedSourceEstimate.exists_physical_plateau_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.NormalizedSourceEstimate.exists_physical_plateau_bound

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.NormalizedSourceEstimate.exists_physical_parameter_subset_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.NormalizedSourceEstimate.exists_physical_parameter_subset_bound

/-- info: 'SteklovLean.RiemannianPoissonGreenPhysicalRellich.NormalizedSourceEstimateAt.physical_parameter_subset_bound_with_fixed_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenPhysicalRellich.NormalizedSourceEstimateAt.physical_parameter_subset_bound_with_fixed_constants
