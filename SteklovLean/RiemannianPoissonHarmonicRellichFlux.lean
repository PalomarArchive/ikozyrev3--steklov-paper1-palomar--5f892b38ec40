module

public import SteklovLean.RiemannianPoissonHarmonicRellichEstimate
public import SteklovLean.RiemannianPoissonHarmonicRellichMeasure
public import SteklovLean.RiemannianNormalizedRobinConormal
public import SteklovLean.BoundaryPatchParameterSupport

@[expose] public section

/-!
# Physical flux and normalized Rellich conormal

This file identifies the normal-row flux in the physical boundary parameter
with the localized flux used by the normalized Rellich argument.  It also
records the exact square-mass scaling under the frozen boundary normalizer
and supplies a positive lower bound for the genuine boundary density on the
compact parameter buffer of each retained packet.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology BigOperators ENNReal

namespace SteklovLean.RiemannianPoissonHarmonicRellichFlux

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryParameter FullChartBoundaryBuffer
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open RiemannianPoissonHarmonicRellichPatch
open RiemannianBoundaryRellichCoefficient
open RiemannianBoundaryFrozenNormalizer
open RiemannianBoundaryGreenTransport
open RiemannianPoissonHarmonicRellichEstimate
open RiemannianNormalizedRobinConormal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

/-- The outward normal-row flux in the genuine physical chart. -/
def physicalFlux
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) (t : ℝ) : ℝ :=
  -(∑ j, physicalRow e C L.base.P j t *
    L.localization.packet.firstTrace j t)

/-- The same row after extending the physical coefficient by its frozen
value away from the patch. -/
def localizedFlux
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) (t : ℝ) : ℝ :=
  -(∑ j, localizedFluxMatrix e C L.base.P (boundaryPoint t) 0 j *
    L.localization.packet.firstTrace j t)

/-- The unweighted square mass of the physical normal-row flux. -/
def physicalFluxMass
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) : ℝ :=
  ∫ t, physicalFlux e L t ^ 2

/-- The frozen extension does not alter the normal-row trace.  On the
support of the packet this is the unit-cutoff identity; off that support
both first traces vanish. -/
theorem localizedFlux_ae_eq_physicalFlux
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    localizedFlux e L =ᵐ[volume] physicalFlux e L := by
  have hz (i : Fin 2) := HalfSpaceGreenTraceSupport.firstTrace_zero_off_closed
    L.localization.packet (isClosed_tsupport L.localization.a)
      L.localization.first_support L.localization.second_support i
  filter_upwards [ae_all_iff.2 hz] with t ht
  have hrow (j : Fin 2) :
      localizedFluxMatrix e C L.base.P (boundaryPoint t) 0 j *
          L.localization.packet.firstTrace j t =
        physicalRow e C L.base.P j t *
          L.localization.packet.firstTrace j t := by
    by_cases hs : boundaryPoint t ∈ tsupport L.localization.a
    · have hc := L.patch_one (boundaryPoint t)
        (L.localization.support_region hs)
      simp only [RiemannianPoissonHarmonicDifferenceGreen.centeredMap,
        ← FullChartBoundaryParameter.linePoint_eq_inverse_affine] at hc
      simp only [localizedFluxMatrix, RiemannianC1FluxCoefficients.coefficient,
        FullChartSmoothBoundaryScalar.scalar,
        ← FullChartBoundaryParameter.linePoint_eq_inverse_affine,
        hc, one_mul, sub_self, zero_mul, add_zero]
      rfl
    · rw [ht j hs, mul_zero, mul_zero]
  simp only [localizedFlux, physicalFlux, hrow]

/-- Exact positive normalization factor relating the physical flux square
mass to the normalized conormal square mass. -/
theorem normalizedConormalMass_eq
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    normalizedConormalMass e L =
      datumFactor e C L.base.P * physicalFluxMass e L := by
  let P := L.base.P
  let Q := L.localization.packet
  have heq := conormal_transport e C P Q (localizedFlux e L)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hnormalized :
      (∫ t, RiemannianRellichConormal.conormal e C P
          (normalizedUpperGreen e C P Q) t ^ 2) =
        datumFactor e C P * ∫ t, localizedFlux e L t ^ 2 := by
    rw [show (∫ t, RiemannianRellichConormal.conormal e C P
        (normalizedUpperGreen e C P Q) t ^ 2) =
        ∫ t, ((normalizedTraceScale e C P /
          frozenBoundaryFluxMatrix e C P 0 0) *
            localizedFlux e L
              (t / frozenBoundaryFluxMatrix e C P 0 0)) ^ 2 by
      apply integral_congr_ae
      filter_upwards [heq] with t ht
      simpa only [RiemannianRellichConormal.conormal, normalizedUpperGreen,
        BoundaryMatrixGreenTransport.normalizedUpperGreen, normalizedFirstTrace] using
        congrArg (fun z : ℝ ↦ z ^ 2) ht]
    simp only [mul_pow]
    rw [integral_const_mul]
    have hi := Measure.integral_comp_div
      (g := fun t : ℝ ↦ localizedFlux e L t ^ 2)
      (frozenBoundaryFluxMatrix e C P 0 0)
    rw [abs_of_pos (frozenBoundaryFluxMatrix_zero_zero_pos e C P)] at hi
    rw [hi]
    simp only [smul_eq_mul, datumFactor]
    ring
  calc
    normalizedConormalMass e L =
        datumFactor e C L.base.P * ∫ t, localizedFlux e L t ^ 2 := by
      simpa only [P, Q, normalizedConormalMass] using hnormalized
    _ = datumFactor e C L.base.P * physicalFluxMass e L := by
      congr 1
      apply integral_congr_ae
      filter_upwards [localizedFlux_ae_eq_physicalFlux e L] with t ht
      rw [ht]

private theorem memLp_comp_mul {q : ℝ → ℝ} (hq : MemLp q 2 volume)
    {s : ℝ} (hs : s ≠ 0) : MemLp (fun t ↦ q (s * t)) 2 volume := by
  have hmap : MemLp q 2 (Measure.map (fun t : ℝ ↦ s * t) volume) := by
    rw [show (fun t : ℝ ↦ s * t) = (s • ·) from rfl,
      Measure.map_addHaar_smul volume hs]
    exact hq.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff hmap.aestronglyMeasurable (by fun_prop)).mp hmap

/-- The physical normal-row flux is genuinely in `L²`; this is recovered
from the normalized conormal by inverting the positive boundary dilation
and the nonzero flux scale. -/
theorem physicalFlux_memLp
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    MemLp (physicalFlux e L) 2 volume := by
  let P := L.base.P
  let Q := L.localization.packet
  let Qn := normalizedUpperGreen e C P Q
  have hm (j : Fin 2) : MemLp
      (fun t ↦ normalizedCoefficient e C P (boundaryPoint t) 0 j *
        Qn.firstTrace j t) 2 volume :=
    (RiemannianRellichConormal.boundaryCoefficient_memLp_top
      e C P L.base.cutoff_range L.base.error_nonneg
      L.base.coefficient_close j).fun_mul (Qn.firstTrace_memLp j)
  have hq : MemLp (RiemannianRellichConormal.conormal e C P Qn) 2 volume := by
    refine MemLp.ae_eq (Filter.Eventually.of_forall (fun t ↦ ?_))
      (((hm 0).add (hm 1)).neg)
    simp only [RiemannianRellichConormal.conormal, Fin.sum_univ_two,
      Pi.add_apply, Pi.neg_apply]
  have hA : frozenBoundaryFluxMatrix e C P 0 0 ≠ 0 :=
    (frozenBoundaryFluxMatrix_zero_zero_pos e C P).ne'
  have hscale : normalizedTraceScale e C P /
      frozenBoundaryFluxMatrix e C P 0 0 ≠ 0 := by
    have hj : 0 < (AffineHaarWeakTransport.haarFactor
        (volume : Measure CoordinatePlane) volume
          (boundaryNormalizerEquiv e C P)).toReal :=
      ENNReal.toReal_pos
        (AffineHaarWeakTransport.haarFactor_pos _ _ _).ne'
        (AffineHaarWeakTransport.haarFactor_ne_top _ _ _)
    have htrace : 0 < normalizedTraceScale e C P := by
      unfold normalizedTraceScale
        BoundaryMatrixGreenTransport.normalizedTraceScale
      exact inv_pos.mpr (mul_pos hj
        (frozenBoundaryFluxMatrix_zero_zero_pos e C P))
    exact div_ne_zero htrace.ne' hA
  have heq := conormal_transport e C P Q (localizedFlux e L)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  have heq' := (Measure.quasiMeasurePreserving_smul volume hA).ae heq
  have hscaled := (memLp_comp_mul hq hA).const_mul
    (normalizedTraceScale e C P /
      frozenBoundaryFluxMatrix e C P 0 0)⁻¹
  have hlocal : MemLp (localizedFlux e L) 2 volume := by
    apply hscaled.ae_eq
    filter_upwards [heq'] with t ht
    change (normalizedTraceScale e C P /
        frozenBoundaryFluxMatrix e C P 0 0)⁻¹ *
          RiemannianRellichConormal.conormal e C P Qn
            (frozenBoundaryFluxMatrix e C P 0 0 * t) = localizedFlux e L t
    have ht' := ht
    simp only [smul_eq_mul, mul_div_cancel_left₀ t hA] at ht'
    have htq : RiemannianRellichConormal.conormal e C P Qn
        (frozenBoundaryFluxMatrix e C P 0 0 * t) =
          (normalizedTraceScale e C P /
            frozenBoundaryFluxMatrix e C P 0 0) * localizedFlux e L t := by
      simpa only [RiemannianRellichConormal.conormal, Qn,
        normalizedUpperGreen,
        BoundaryMatrixGreenTransport.normalizedUpperGreen,
        normalizedFirstTrace] using ht'
    rw [htq]
    exact inv_mul_cancel_left₀ hscale _
  exact hlocal.ae_eq (localizedFlux_ae_eq_physicalFlux e L)

/-- Once a geometric patch is fixed, its boundary length density has one
strictly positive lower bound on the support of every later compatible
Rellich packet.  In particular, the number is selected before the harmonic
datum and its localized carrier. -/
theorem exists_fixed_patch_density_lower_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    {C : CountableChartCover (M := M) (I e)}
    (P : Patch (I e) C) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p),
        L.base.P = P →
        ∀ t, boundaryPoint t ∈ tsupport L.localization.a →
          κ ≤ RiemannianBoundaryLength.density e metric L.base.P.modelPoint
            (C.centres L.base.P.chartIndex) t := by
  let B := boundaryParameters e P.modelPoint P.buffer
  have hB : IsCompact B :=
    isCompact_boundaryParameters e P.modelPoint P.compact_buffer
  have hBD : B ⊆ parameterDomain e P.modelPoint
      (C.centres P.chartIndex) :=
    boundaryParameters_subset_domain e P.modelPoint
      (C.centres P.chartIndex) P.buffer_subset_target
  obtain ⟨κ, _upper, hκ, _horder, hb⟩ :=
    RiemannianBoundaryLength.exists_density_bounds e metric
      P.modelPoint (C.centres P.chartIndex)
      P.modelPoint_mem_frontier hB hBD
  refine ⟨κ, hκ, ?_⟩
  intro hE S f G p L hLP t ht
  subst P
  apply (hb t ?_).1
  apply BoundaryPatchParameterSupport.support_boundary_mem_buffer
    e C L.base.P L.localization.a
  · intro x hx
    simpa only [FullChartBoundaryNormalizedCoefficient.centeredChart,
      RiemannianPoissonHarmonicDifferenceGreen.centeredMap] using
        L.patch_one x (L.localization.support_region hx)
  · exact ht

/-- The genuine boundary length density has a strictly positive lower bound
on every boundary parameter at which the compact packet can be nonzero. -/
theorem exists_density_lower_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t, boundaryPoint t ∈ tsupport L.localization.a →
      κ ≤ RiemannianBoundaryLength.density e metric L.base.P.modelPoint
        (C.centres L.base.P.chartIndex) t := by
  let B := boundaryParameters e L.base.P.modelPoint L.base.P.buffer
  have hB : IsCompact B :=
    isCompact_boundaryParameters e L.base.P.modelPoint L.base.P.compact_buffer
  have hBD : B ⊆ parameterDomain e L.base.P.modelPoint
      (C.centres L.base.P.chartIndex) :=
    boundaryParameters_subset_domain e L.base.P.modelPoint
      (C.centres L.base.P.chartIndex) L.base.P.buffer_subset_target
  obtain ⟨κ, _upper, hκ, _horder, hb⟩ :=
    RiemannianBoundaryLength.exists_density_bounds e metric
      L.base.P.modelPoint (C.centres L.base.P.chartIndex)
      L.base.P.modelPoint_mem_frontier hB hBD
  refine ⟨κ, hκ, ?_⟩
  intro t ht
  apply (hb t ?_).1
  apply BoundaryPatchParameterSupport.support_boundary_mem_buffer
    e C L.base.P L.localization.a
  · intro x hx
    simpa only [FullChartBoundaryNormalizedCoefficient.centeredChart,
      RiemannianPoissonHarmonicDifferenceGreen.centeredMap] using
        L.patch_one x (L.localization.support_region hx)
  · exact ht

/-- A finite fixed patch family receives all of its density lower bounds
simultaneously, before any localized harmonic family is constructed. -/
theorem exists_fixed_family_density_lower_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    {C : CountableChartCover (M := M) (I e)}
    {r : ℕ} (P : Fin r → Patch (I e) C) :
    ∃ κ : Fin r → ℝ, (∀ i, 0 < κ i) ∧
      ∀ i {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p),
        L.base.P = P i →
        ∀ t, boundaryPoint t ∈ tsupport L.localization.a →
          κ i ≤ RiemannianBoundaryLength.density e metric
            L.base.P.modelPoint (C.centres L.base.P.chartIndex) t := by
  choose κ hκ hbound using fun i ↦
    exists_fixed_patch_density_lower_bound e metric (P i)
  exact ⟨κ, hκ, hbound⟩

/-- A prescribed positive density lower bound controls the inverse-density
physical flux mass on the actual unit plateau. -/
theorem inverseDensityFlux_le_of_density_lower_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p)
    {κ : ℝ} (hκ : 0 < κ)
    (hκlower : ∀ t, boundaryPoint t ∈ tsupport L.localization.a →
      κ ≤ RiemannianBoundaryLength.density e metric L.base.P.modelPoint
        (C.centres L.base.P.chartIndex) t) :
    let O := interior {q | L.localization.a q = 1}
    let K := parameterDomain e L.base.P.modelPoint
      (C.centres L.base.P.chartIndex) ∩ {t | boundaryPoint t ∈ O}
    (∫ t in K, physicalFlux e L t ^ 2 /
      RiemannianBoundaryLength.density e metric L.base.P.modelPoint
        (C.centres L.base.P.chartIndex) t) ≤
      κ⁻¹ * physicalFluxMass e L := by
  intro O K
  have hK : MeasurableSet K :=
    (isOpen_parameterDomain e L.base.P.modelPoint
      (C.centres L.base.P.chartIndex)
        L.base.P.modelPoint_mem_frontier).measurableSet.inter
      ((isOpen_interior.preimage
        HalfSpaceWeakTraceOperator.continuous_boundaryPoint).measurableSet)
  have hright : Integrable
      (fun t ↦ κ⁻¹ * physicalFlux e L t ^ 2) volume :=
    (physicalFlux_memLp e L).integrable_sq.const_mul κ⁻¹
  calc
    (∫ t in K, physicalFlux e L t ^ 2 /
        RiemannianBoundaryLength.density e metric L.base.P.modelPoint
          (C.centres L.base.P.chartIndex) t) ≤
        ∫ t in K, κ⁻¹ * physicalFlux e L t ^ 2 := by
      apply integral_mono_of_nonneg
      · filter_upwards [ae_restrict_mem hK] with t ht
        exact div_nonneg (sq_nonneg _) (RiemannianBoundaryLength.density_pos
          e metric L.base.P.modelPoint
            (C.centres L.base.P.chartIndex) ht.1).le
      · exact hright.integrableOn
      · filter_upwards [ae_restrict_mem hK] with t ht
        have ha : L.localization.a (boundaryPoint t) = 1 :=
          (interior_subset : O ⊆ {q | L.localization.a q = 1}) ht.2
        have hs : boundaryPoint t ∈ tsupport L.localization.a :=
          subset_tsupport _ (mem_support.mpr (by rw [ha]; norm_num))
        have hlower := hκlower t hs
        have hd := RiemannianBoundaryLength.density_pos
          e metric L.base.P.modelPoint (C.centres L.base.P.chartIndex) ht.1
        by_cases hz : physicalFlux e L t = 0
        · rw [hz]
          norm_num
        · calc
            physicalFlux e L t ^ 2 /
                RiemannianBoundaryLength.density e metric L.base.P.modelPoint
                  (C.centres L.base.P.chartIndex) t ≤
              physicalFlux e L t ^ 2 / κ :=
                (div_le_div_iff_of_pos_left
                  (sq_pos_of_ne_zero hz) hd hκ).2 hlower
            _ = κ⁻¹ * physicalFlux e L t ^ 2 :=
              (inv_mul_eq_div κ (physicalFlux e L t ^ 2)).symm
    _ ≤ ∫ t, κ⁻¹ * physicalFlux e L t ^ 2 :=
      setIntegral_le_integral hright
        (Filter.Eventually.of_forall fun t ↦
          mul_nonneg (inv_nonneg.mpr hκ.le) (sq_nonneg _))
    _ = κ⁻¹ * physicalFluxMass e L := by
      rw [integral_const_mul]
      rfl

/-- On the actual unit plateau, the inverse-density physical flux mass is
bounded by the full unweighted flux mass.  The constant is obtained from
the fixed compact patch buffer and therefore precedes the harmonic data. -/
theorem exists_inverseDensityFlux_le
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    let O := interior {q | L.localization.a q = 1}
    let K := parameterDomain e L.base.P.modelPoint
      (C.centres L.base.P.chartIndex) ∩ {t | boundaryPoint t ∈ O}
    ∃ κ : ℝ, 0 < κ ∧
      (∫ t in K, physicalFlux e L t ^ 2 /
        RiemannianBoundaryLength.density e metric L.base.P.modelPoint
          (C.centres L.base.P.chartIndex) t) ≤
        κ⁻¹ * physicalFluxMass e L := by
  intro O K
  obtain ⟨κ, hκ, hκlower⟩ := exists_density_lower_bound e metric L
  refine ⟨κ, hκ, ?_⟩
  have hK : MeasurableSet K :=
    (isOpen_parameterDomain e L.base.P.modelPoint
      (C.centres L.base.P.chartIndex)
        L.base.P.modelPoint_mem_frontier).measurableSet.inter
      ((isOpen_interior.preimage
        HalfSpaceWeakTraceOperator.continuous_boundaryPoint).measurableSet)
  have hright : Integrable
      (fun t ↦ κ⁻¹ * physicalFlux e L t ^ 2) volume :=
    (physicalFlux_memLp e L).integrable_sq.const_mul κ⁻¹
  calc
    (∫ t in K, physicalFlux e L t ^ 2 /
        RiemannianBoundaryLength.density e metric L.base.P.modelPoint
          (C.centres L.base.P.chartIndex) t) ≤
        ∫ t in K, κ⁻¹ * physicalFlux e L t ^ 2 := by
      apply integral_mono_of_nonneg
      · filter_upwards [ae_restrict_mem hK] with t ht
        exact div_nonneg (sq_nonneg _) (RiemannianBoundaryLength.density_pos
          e metric L.base.P.modelPoint
            (C.centres L.base.P.chartIndex) ht.1).le
      · exact hright.integrableOn
      · filter_upwards [ae_restrict_mem hK] with t ht
        have ha : L.localization.a (boundaryPoint t) = 1 :=
          (interior_subset : O ⊆ {q | L.localization.a q = 1}) ht.2
        have hs : boundaryPoint t ∈ tsupport L.localization.a :=
          subset_tsupport _ (mem_support.mpr (by rw [ha]; norm_num))
        have hlower := hκlower t hs
        have hd := RiemannianBoundaryLength.density_pos
          e metric L.base.P.modelPoint (C.centres L.base.P.chartIndex) ht.1
        by_cases hz : physicalFlux e L t = 0
        · rw [hz]
          norm_num
        · calc
            physicalFlux e L t ^ 2 /
                RiemannianBoundaryLength.density e metric L.base.P.modelPoint
                  (C.centres L.base.P.chartIndex) t ≤
              physicalFlux e L t ^ 2 / κ :=
                (div_le_div_iff_of_pos_left
                  (sq_pos_of_ne_zero hz) hd hκ).2 hlower
            _ = κ⁻¹ * physicalFlux e L t ^ 2 :=
              (inv_mul_eq_div κ (physicalFlux e L t ^ 2)).symm
    _ ≤ ∫ t, κ⁻¹ * physicalFlux e L t ^ 2 :=
      setIntegral_le_integral hright
        (Filter.Eventually.of_forall fun t ↦
          mul_nonneg (inv_nonneg.mpr hκ.le) (sq_nonneg _))
    _ = κ⁻¹ * physicalFluxMass e L := by
      rw [integral_const_mul]
      rfl

/-- Fixed density bounds for a finite plateau cover control the global
physical conormal mass with the same preselected weights. -/
theorem FiniteConormalEstimatedData.integral_sq_le_sum_normalized_of_density_lower_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hb)}
    (F : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (κ : Fin F.data.r → ℝ) (hκ : ∀ i, 0 < κ i)
    (hκlower : ∀ i t,
      boundaryPoint t ∈ tsupport (F.data.localized i).localization.a →
      κ i ≤ RiemannianBoundaryLength.density e metric
        (F.data.localized i).base.P.modelPoint
        (C.centres (F.data.localized i).base.P.chartIndex) t) :
    (∫ x, ((n : M → ℝ) x) ^ 2
        ∂RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hb) ≤
      ∑ i, (κ i * datumFactor e C (F.data.localized i).base.P)⁻¹ *
        normalizedConormalMass e (F.data.localized i) := by
  have hlocal (i : Fin F.data.r) :=
    inverseDensityFlux_le_of_density_lower_bound e metric
      (F.data.localized i) (hκ i) (hκlower i)
  calc
    (∫ x, ((n : M → ℝ) x) ^ 2
        ∂RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hb) ≤
      ∑ i,
        let L := F.data.localized i
        let c := C.centres L.base.P.chartIndex
        let z := L.base.P.modelPoint
        let O := interior {q | L.localization.a q = 1}
        let K := parameterDomain e z c ∩ {t | boundaryPoint t ∈ O}
        ∫ t in K, physicalFlux e L t ^ 2 /
          RiemannianBoundaryLength.density e metric z c t := by
      simpa only [physicalFlux, physicalRow,
        RiemannianFullChartAffineWeakJet.halfSpaceBasis,
        FullChartAffineWeakJet.halfSpaceBasis] using
        RiemannianPoissonHarmonicRellichMeasure.FiniteConormalEstimatedData.integral_sq_le_sum_flux
          e metric C hb F
    _ ≤ ∑ i, (κ i)⁻¹ * physicalFluxMass e (F.data.localized i) := by
      apply Finset.sum_le_sum
      intro i _hi
      exact hlocal i
    _ = ∑ i, (κ i * datumFactor e C (F.data.localized i).base.P)⁻¹ *
        normalizedConormalMass e (F.data.localized i) := by
      apply Finset.sum_congr rfl
      intro i _hi
      let L := F.data.localized i
      have hfactor : datumFactor e C L.base.P ≠ 0 :=
        (datumFactor_pos e C L.base.P).ne'
      have hnorm := normalizedConormalMass_eq e L
      change (κ i)⁻¹ * physicalFluxMass e L =
        (κ i * datumFactor e C L.base.P)⁻¹ * normalizedConormalMass e L
      rw [hnorm]
      field_simp [hκ i |>.ne', hfactor]

/-- After the finite plateau cover, the global physical conormal mass is
bounded by a finite sum of normalized local conormal masses.  Every weight
is positive and depends only on the already fixed metric patch. -/
theorem FiniteConormalEstimatedData.exists_integral_sq_le_sum_normalized
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hb)}
    (F : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n) :
    ∃ κ : Fin F.data.r → ℝ, (∀ i, 0 < κ i) ∧
      (∫ x, ((n : M → ℝ) x) ^ 2
          ∂RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hb) ≤
        ∑ i, (κ i * datumFactor e C (F.data.localized i).base.P)⁻¹ *
          normalizedConormalMass e (F.data.localized i) := by
  have hlocal (i : Fin F.data.r) :=
    exists_inverseDensityFlux_le e metric (F.data.localized i)
  let κ : Fin F.data.r → ℝ := fun i ↦ (hlocal i).choose
  have hκ (i : Fin F.data.r) : 0 < κ i := (hlocal i).choose_spec.1
  refine ⟨κ, hκ, ?_⟩
  calc
    (∫ x, ((n : M → ℝ) x) ^ 2
        ∂RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hb) ≤
      ∑ i,
        let L := F.data.localized i
        let c := C.centres L.base.P.chartIndex
        let z := L.base.P.modelPoint
        let O := interior {q | L.localization.a q = 1}
        let K := parameterDomain e z c ∩ {t | boundaryPoint t ∈ O}
        ∫ t in K, physicalFlux e L t ^ 2 /
          RiemannianBoundaryLength.density e metric z c t := by
      simpa only [physicalFlux, physicalRow,
        RiemannianFullChartAffineWeakJet.halfSpaceBasis,
        FullChartAffineWeakJet.halfSpaceBasis] using
        RiemannianPoissonHarmonicRellichMeasure.FiniteConormalEstimatedData.integral_sq_le_sum_flux
          e metric C hb F
    _ ≤ ∑ i, (κ i)⁻¹ * physicalFluxMass e (F.data.localized i) := by
      apply Finset.sum_le_sum
      intro i _hi
      exact (hlocal i).choose_spec.2
    _ = ∑ i, (κ i * datumFactor e C (F.data.localized i).base.P)⁻¹ *
        normalizedConormalMass e (F.data.localized i) := by
      apply Finset.sum_congr rfl
      intro i _hi
      let L := F.data.localized i
      have hfactor : datumFactor e C L.base.P ≠ 0 :=
        (datumFactor_pos e C L.base.P).ne'
      have hnorm := normalizedConormalMass_eq e L
      change (κ i)⁻¹ * physicalFluxMass e L =
        (κ i * datumFactor e C L.base.P)⁻¹ * normalizedConormalMass e L
      rw [hnorm]
      field_simp [hκ i |>.ne', hfactor]

/-- Combining the measure transport with the coefficient estimate removes
the physical flux altogether: the global conormal mass is controlled by the
two normalized first traces in the fixed finite family. -/
theorem FiniteConormalEstimatedData.exists_integral_sq_le_sum_trace
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hb)}
    (F : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n) :
    ∃ κ : Fin F.data.r → ℝ, (∀ i, 0 < κ i) ∧
      (∫ x, ((n : M → ℝ) x) ^ 2
          ∂RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hb) ≤
        ∑ i,
          let L := F.data.localized i
          let D := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
              (frozenBoundaryFluxMatrix e C L.base.P) * L.base.err + 1
          (κ i * datumFactor e C L.base.P)⁻¹ *
            (2 * D ^ 2 * (normalMass e L + tangentialMass e L)) := by
  obtain ⟨κ, hκ, hglobal⟩ :=
    FiniteConormalEstimatedData.exists_integral_sq_le_sum_normalized
      e metric C hb F
  refine ⟨κ, hκ, hglobal.trans ?_⟩
  apply Finset.sum_le_sum
  intro i _hi
  let L := F.data.localized i
  let D := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
      (frozenBoundaryFluxMatrix e C L.base.P) * L.base.err + 1
  have hw : 0 ≤ (κ i * datumFactor e C L.base.P)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (hκ i).le
      (datumFactor_pos e C L.base.P).le)
  exact mul_le_mul_of_nonneg_left
    (normalizedConormalMass_le e L) hw

/-- The reverse Rellich estimate eliminates the normalized normal trace.
The remaining terms are the tangential trace, the normalized bulk first
derivatives, and the compact physical zeroth/first-order remainder. -/
theorem FiniteConormalEstimatedData.exists_integral_sq_le_sum_remainder
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hb)}
    (F : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n) :
    ∃ κ : Fin F.data.r → ℝ, (∀ i, 0 < κ i) ∧
      (∫ x, ((n : M → ℝ) x) ^ 2
          ∂RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hb) ≤
        ∑ i,
          let L := F.data.localized i
          let D := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
              (frozenBoundaryFluxMatrix e C L.base.P) * L.base.err + 1
          (κ i * datumFactor e C L.base.P)⁻¹ * (2 * D ^ 2 *
            (4 * tangentialMass e L +
              2 * F.data.C₁ i * normalizedBulkMass e L +
              2 * RiemannianRellichSourceNorm.factor e C L.base.P *
                (L.localization.C * physicalCompactMass e L))) := by
  obtain ⟨κ, hκ, htrace⟩ :=
    FiniteConormalEstimatedData.exists_integral_sq_le_sum_trace
      e metric C hb F
  refine ⟨κ, hκ, htrace.trans ?_⟩
  apply Finset.sum_le_sum
  intro i _hi
  let L := F.data.localized i
  let D := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
      (frozenBoundaryFluxMatrix e C L.base.P) * L.base.err + 1
  have hw : 0 ≤ (κ i * datumFactor e C L.base.P)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (hκ i).le
      (datumFactor_pos e C L.base.P).le)
  have hnormal := normalMass_le e L (F.data.C₁ i) (F.data.estimate i)
  have hsum : normalMass e L + tangentialMass e L ≤
      4 * tangentialMass e L +
        2 * F.data.C₁ i * normalizedBulkMass e L +
        2 * RiemannianRellichSourceNorm.factor e C L.base.P *
          (L.localization.C * physicalCompactMass e L) := by
    linarith
  have hD : 0 ≤ 2 * D ^ 2 := mul_nonneg (by norm_num) (sq_nonneg D)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum hD) hw

/-- Prescribed density bounds propagate through the normalized conormal and
reverse Rellich estimates.  In contrast with the existential version above,
the weights here may be selected from a fixed geometric cover before the
harmonic datum. -/
theorem FiniteConormalEstimatedData.integral_sq_le_sum_remainder_of_density_lower_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hb)}
    (F : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (kappa : Fin F.data.r → ℝ) (hkappa : ∀ i, 0 < kappa i)
    (hlower : ∀ i t,
      boundaryPoint t ∈ tsupport (F.data.localized i).localization.a →
      kappa i ≤ RiemannianBoundaryLength.density e metric
        (F.data.localized i).base.P.modelPoint
        (C.centres (F.data.localized i).base.P.chartIndex) t) :
    (∫ x, ((n : M → ℝ) x) ^ 2
        ∂RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hb) ≤
      ∑ i,
        let L := F.data.localized i
        let D := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
            (frozenBoundaryFluxMatrix e C L.base.P) * L.base.err + 1
        (kappa i * datumFactor e C L.base.P)⁻¹ * (2 * D ^ 2 *
          (4 * tangentialMass e L +
            2 * F.data.C₁ i * normalizedBulkMass e L +
            2 * RiemannianRellichSourceNorm.factor e C L.base.P *
              (L.localization.C * physicalCompactMass e L))) := by
  have hnormalized :=
    FiniteConormalEstimatedData.integral_sq_le_sum_normalized_of_density_lower_bound
      e metric C hb F kappa hkappa hlower
  refine hnormalized.trans ?_
  apply Finset.sum_le_sum
  intro i _hi
  let L := F.data.localized i
  let D := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
      (frozenBoundaryFluxMatrix e C L.base.P) * L.base.err + 1
  have hw : 0 ≤ (kappa i * datumFactor e C L.base.P)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (hkappa i).le
      (datumFactor_pos e C L.base.P).le)
  have hnormal := normalMass_le e L (F.data.C₁ i) (F.data.estimate i)
  have hsum : normalMass e L + tangentialMass e L ≤
      4 * tangentialMass e L +
        2 * F.data.C₁ i * normalizedBulkMass e L +
        2 * RiemannianRellichSourceNorm.factor e C L.base.P *
          (L.localization.C * physicalCompactMass e L) := by
    linarith
  have hD : 0 ≤ 2 * D ^ 2 := mul_nonneg (by norm_num) (sq_nonneg D)
  exact mul_le_mul_of_nonneg_left
    ((normalizedConormalMass_le e L).trans
      (mul_le_mul_of_nonneg_left hsum hD)) hw

end SteklovLean.RiemannianPoissonHarmonicRellichFlux

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.FiniteConormalEstimatedData.integral_sq_le_sum_remainder_of_density_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.FiniteConormalEstimatedData.integral_sq_le_sum_remainder_of_density_lower_bound


/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.exists_fixed_patch_density_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.exists_fixed_patch_density_lower_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.exists_fixed_family_density_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.exists_fixed_family_density_lower_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.inverseDensityFlux_le_of_density_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.inverseDensityFlux_le_of_density_lower_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.FiniteConormalEstimatedData.integral_sq_le_sum_normalized_of_density_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.FiniteConormalEstimatedData.integral_sq_le_sum_normalized_of_density_lower_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.localizedFlux_ae_eq_physicalFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.localizedFlux_ae_eq_physicalFlux

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.normalizedConormalMass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.normalizedConormalMass_eq

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.physicalFlux_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.physicalFlux_memLp

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.exists_density_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.exists_density_lower_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.exists_inverseDensityFlux_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.exists_inverseDensityFlux_le

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.FiniteConormalEstimatedData.exists_integral_sq_le_sum_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.FiniteConormalEstimatedData.exists_integral_sq_le_sum_normalized

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.FiniteConormalEstimatedData.exists_integral_sq_le_sum_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.FiniteConormalEstimatedData.exists_integral_sq_le_sum_trace

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichFlux.FiniteConormalEstimatedData.exists_integral_sq_le_sum_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichFlux.FiniteConormalEstimatedData.exists_integral_sq_le_sum_remainder
