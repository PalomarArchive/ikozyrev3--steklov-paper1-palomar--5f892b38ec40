module

public import SteklovLean.RiemannianPoissonFiniteBoundaryGreen
public import SteklovLean.RiemannianBoundaryConormalReturn
public import SteklovLean.RiemannianPhysicalBoundaryPair

@[expose] public section

/-! # Physical L² form of the finite local Poisson Green identity

The two canonical coordinate first traces are returned to the canonical
boundary `L²(ds_g)`.  Against a physical test supported in the patch core,
the metric-length boundary integral is exactly the global `L²` pairing.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonFinitePhysicalGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartBoundaryParameter
open FullChartBoundaryBuffer FullChartBoundaryTransition FullChartAffineWeakJet
open FullChartSmoothBoundaryScalar FullChartIntrinsicC1FluxCoefficients
open FullChartIntrinsicPoissonBoundaryGreen
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open RiemannianPoissonFirstTraceLimit RiemannianChartConormal
open RiemannianBoundaryLengthMeasure RiemannianGlobalBoundaryMeasure
open FullChartGlobalBoundaryMeasure
open RiemannianBoundaryPieceL2
open FullChartPhysicalBoundaryMeasure (isCompact_coordinate_image)
open RiemannianPoissonFiniteBoundaryGreen

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

/-- The finite pair of canonical first traces has a genuine physical
unit-conormal contraction in the canonical boundary `L²`. -/
theorem exists_localConormal
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q)
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    ∃ n : BoundaryL2 e C metric hboundary,
      (n : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
        (coreBoundary e C (P i)).indicator (fun p ↦
          ∑ j, conormalCoeff (I e) (b e) (C.centres (P i).chartIndex) j p *
            (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ)
              (boundaryCoordinate e (P i).modelPoint
                (C.centres (P i).chartIndex) p)) := by
  intro instMetric
  obtain ⟨T, hT⟩ :=
    RiemannianBoundaryConormalReturn.exists_conormalPairReturn
      e C metric hboundary (P i)
  let traces : Fin 2 → Lp ℝ 2 (volume : Measure ℝ) := fun j ↦
    localFirstTrace e C P Q R ha scale g N i j
  refine ⟨T traces, ?_⟩
  exact hT traces
    (fun j ↦ (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ))
    (fun _ ↦ EventuallyEq.rfl)

/-- On a core-supported physical test, the physical conormal pairing is
exactly the local intrinsic length integral used by the finite Green
identity. -/
theorem integral_localConormal_mul_eq_length
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q)
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    ∀ (n : BoundaryL2 e C metric hboundary),
    (n : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
      (coreBoundary e C (P i)).indicator (fun p ↦
        ∑ j, conormalCoeff (I e) (b e) (C.centres (P i).chartIndex) j p *
          (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ)
            (boundaryCoordinate e (P i).modelPoint
              (C.centres (P i).chartIndex) p)) →
    ∀ {v : M → ℝ}, Continuous v → tsupport v ⊆ (P i).core →
    let c := C.centres (P i).chartIndex
    let z := (P i).modelPoint
    let S := boundaryParameters e z (P i).buffer
    let φ := scalar e C (P i) v
    Integrable (fun p ↦ (n : M → ℝ) p * v p)
        (boundaryMeasure e C metric hboundary) ∧
      (∫ p, (n : M → ℝ) p * v p
          ∂boundaryMeasure e C metric hboundary) =
        MeasureTheory.integral (lengthMeasure e z c metric S) (fun t ↦
          (∑ j, conormalCoeff (I e) (b e) c j (physicalPoint e z c t) *
            (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ) t) *
              φ (boundaryPoint t)) := by
  intro instMetric n hn v hv hvS c z S φ
  let q : ℝ → ℝ := fun t ↦
    ∑ j, conormalCoeff (I e) (b e) c j (physicalPoint e z c t) *
      (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ) t
  have hnB : (n : M → ℝ) =ᵐ[
      (boundaryMeasure e C metric hboundary).restrict
        (coreBoundary e C (P i))]
      q ∘ boundaryCoordinate e z c := by
    have hB := isCompact_coreBoundary e C (P i)
    filter_upwards [ae_restrict_of_ae hn, ae_restrict_mem hB.measurableSet]
      with p hp hpB
    rw [hp, indicator_of_mem hpB]
    have hpS := coreBoundary_subset_source e C (P i) hpB
    have hpbd : (I e).IsBoundaryPoint p := hpB.2
    have hpoint := physicalPoint_boundaryCoordinate e z c
      (P i).modelPoint_mem_frontier hpS hpbd
    simp only [Function.comp_apply, q]
    rw [hpoint]
  have H := RiemannianPhysicalBoundaryPair.integral_pair_eq_buffer
    e C metric hboundary (P i) n q hnB hv hvS
  refine ⟨H.1, H.2.trans ?_⟩
  apply integral_congr_ae
  have hS : IsCompact S := isCompact_boundaryParameters e z (P i).compact_buffer
  have hSD : S ⊆ parameterDomain e z c :=
    boundaryParameters_subset_domain e z c (P i).buffer_subset_target
  have hmem : ∀ᵐ t ∂lengthMeasure e z c metric S, t ∈ S := by
    unfold lengthMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem hS.measurableSet)
  filter_upwards [hmem] with t ht
  have htD := hSD ht
  have hscalar : φ (boundaryPoint t) = v (physicalPoint e z c t) := by
    rw [show φ (boundaryPoint t) = (P i).cutoff (linePoint e z t) *
        v (physicalPoint e z c t) from scalar_boundary e C (P i) v t]
    by_cases hpC : physicalPoint e z c t ∈ (P i).core
    · have hcut := (P i).cutoff_one_on_core (physicalPoint e z c t) hpC
      rw [physicalPoint_coordinates e z c htD] at hcut
      have hc : (P i).cutoff (linePoint e z t) = 1 := by
        simpa using hcut.self_of_nhds
      rw [hc, one_mul]
    · have hv0 : v (physicalPoint e z c t) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hs ↦ hpC (hvS hs))
      rw [hv0, mul_zero]
  rw [hscalar]

/-- The same pairing identity holds for an arbitrary compact physical test.
Here support of the conormal, rather than support of the test, removes the
complement of the patch core. -/
theorem integral_localConormal_mul_eq_length_global
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q)
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (n : BoundaryL2 e C metric hboundary),
    (n : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
      (coreBoundary e C (P i)).indicator (fun p ↦
        ∑ j, conormalCoeff (I e) (b e) (C.centres (P i).chartIndex) j p *
          (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ)
            (boundaryCoordinate e (P i).modelPoint
              (C.centres (P i).chartIndex) p)) →
    ∀ {v : M → ℝ}, Continuous v → HasCompactSupport v →
    let c := C.centres (P i).chartIndex
    let z := (P i).modelPoint
    let S := boundaryParameters e z (P i).buffer
    let φ := scalar e C (P i) v
    Integrable (fun p ↦ (n : M → ℝ) p * v p)
        (boundaryMeasure e C metric hboundary) ∧
      (∫ p, (n : M → ℝ) p * v p
          ∂boundaryMeasure e C metric hboundary) =
        MeasureTheory.integral (lengthMeasure e z c metric S) (fun t ↦
          (∑ j, conormalCoeff (I e) (b e) c j (physicalPoint e z c t) *
            (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ) t) *
              φ (boundaryPoint t)) := by
  intro instMetric instContinuous instContDiff n hn v hv hvc c z S φ
  let ν := boundaryMeasure e C metric hboundary
  let B := coreBoundary e C (P i)
  let K := boundaryCoordinate e z c '' B
  let q : ℝ → ℝ := fun t ↦
    ∑ j, conormalCoeff (I e) (b e) c j (physicalPoint e z c t) *
      (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ) t
  letI : IsFiniteMeasure ν := (boundaryMeasure_spec e C metric hboundary).1
  have hfm : MemLp v 2 ν := hv.memLp_of_hasCompactSupport hvc
  have hi : Integrable (fun p ↦ (n : M → ℝ) p * v p) ν :=
    (Lp.memLp n).integrable_mul hfm
  have hB : IsCompact B := isCompact_coreBoundary e C (P i)
  have hBc : B ⊆ (I e).boundary M := inter_subset_right
  have hBS := coreBoundary_subset_source e C (P i)
  have hK : IsCompact K := isCompact_coordinate_image e z c hB hBS
  have hKD : K ⊆ parameterDomain e z c := by
    rintro _ ⟨p, hp, rfl⟩
    exact boundaryCoordinate_mem_domain e z c (P i).modelPoint_mem_frontier
      (hBS hp) hp.2
  have hSD : S ⊆ parameterDomain e z c :=
    boundaryParameters_subset_domain e z c (P i).buffer_subset_target
  have hKS : K ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    have hd := boundaryCoordinate_mem_domain e z c
      (P i).modelPoint_mem_frontier (hBS hp) hp.2
    change linePoint e z (boundaryCoordinate e z c p) ∈ (P i).buffer
    rw [← physicalPoint_coordinates e z c hd,
      physicalPoint_boundaryCoordinate e z c (P i).modelPoint_mem_frontier
        (hBS hp) hp.2]
    exact (P i).model_image_core_subset_buffer ⟨p, hp.1, rfl⟩
  have hgmap : AEMeasurable (physicalPoint e z c)
      (lengthMeasure e z c metric K) :=
    ((show ContinuousOn (physicalPoint e z c) K from fun _ ht ↦
      (contMDiffAt_physicalPoint_smooth e z c (P i).modelPoint_mem_frontier
        (hKD ht)).continuousAt.continuousWithinAt).aemeasurable
          hK.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hmap : Measure.map (physicalPoint e z c)
      (lengthMeasure e z c metric K) = ν.restrict B := by
    rw [← RiemannianPhysicalBoundaryMeasure.restrict_piece
      e z c metric (P i).modelPoint_mem_frontier hB.measurableSet hBS hBc,
      ← (boundaryMeasure_spec e C metric hboundary).2.2 c z
        (P i).modelPoint_mem_frontier,
      Measure.restrict_restrict_of_subset hBS]
  have hnB : (n : M → ℝ) =ᵐ[ν.restrict B]
      q ∘ boundaryCoordinate e z c := by
    filter_upwards [ae_restrict_of_ae hn, ae_restrict_mem hB.measurableSet]
      with p hp hpB
    rw [hp, indicator_of_mem hpB]
    have hpoint := physicalPoint_boundaryCoordinate e z c
      (P i).modelPoint_mem_frontier (hBS hpB) hpB.2
    simp only [Function.comp_apply, q]
    rw [hpoint]
  have hparam := (RiemannianBoundaryPieceL2.ae_physicalPoint_iff
    e C metric hboundary z c (P i).modelPoint_mem_frontier hB hBS hBc
      (fun p ↦ (n : M → ℝ) p = q (boundaryCoordinate e z c p))).mp hnB
  have hread : (fun t ↦ (n : M → ℝ) (physicalPoint e z c t) *
      v (physicalPoint e z c t)) =ᵐ[lengthMeasure e z c metric K]
      (fun t ↦ q t * v (physicalPoint e z c t)) := by
    have hk : ∀ᵐ t ∂lengthMeasure e z c metric K, t ∈ K := by
      unfold lengthMeasure
      exact (withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem hK.measurableSet)
    filter_upwards [hparam, hk] with t ht htK
    rw [ht, boundaryCoordinate_physicalPoint e z c (hKD htK)]
  have hzero : ∀ᵐ p ∂ν, p ∉ B → (n : M → ℝ) p * v p = 0 := by
    filter_upwards [hn] with p hp
    intro hpB
    rw [hp, indicator_of_notMem hpB, zero_mul]
  have htrace (j : Fin 2) := localFirstTrace_zero_off_core_ae
    e C P Q R ha scale g N i j
  have h0 : ∀ᵐ t ∂lengthMeasure e z c metric S,
      t ∈ parameterDomain e z c →
      physicalPoint e z c t ∉ (P i).core →
      (localFirstTrace e C P Q R ha scale g N i 0 : ℝ → ℝ) t = 0 := by
    unfold lengthMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_of_ae (htrace 0))
  have h1 : ∀ᵐ t ∂lengthMeasure e z c metric S,
      t ∈ parameterDomain e z c →
      physicalPoint e z c t ∉ (P i).core →
      (localFirstTrace e C P Q R ha scale g N i 1 : ℝ → ℝ) t = 0 := by
    unfold lengthMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_of_ae (htrace 1))
  have hzeroK : ∀ᵐ t ∂lengthMeasure e z c metric S,
      t ∈ S \ K → q t * v (physicalPoint e z c t) = 0 := by
    filter_upwards [h0, h1] with t ht0 ht1 htSK
    have htD := hSD htSK.1
    have hpC : physicalPoint e z c t ∉ (P i).core := by
      intro hp
      apply htSK.2
      refine ⟨physicalPoint e z c t, ⟨hp, ?_⟩, ?_⟩
      · exact physicalPoint_isBoundaryPoint e z c
          (P i).modelPoint_mem_frontier htD
      · exact boundaryCoordinate_physicalPoint e z c htD
    have hz0 := ht0 htD hpC
    have hz1 := ht1 htD hpC
    simp only [q, Fin.sum_univ_two, hz0, hz1, mul_zero, add_zero, zero_mul]
  have hSmeas : MeasurableSet S :=
    (isCompact_boundaryParameters e z (P i).compact_buffer).measurableSet
  have hzeroKBase : ∀ᵐ t
      ∂volume.withDensity
        (fun t ↦ ENNReal.ofReal (RiemannianBoundaryLength.density e metric z c t)),
      t ∈ S \ K → q t * v (physicalPoint e z c t) = 0 := by
    have hrestricted : ∀ᵐ t
        ∂(Measure.restrict
          (volume.withDensity (fun t ↦ ENNReal.ofReal
            (RiemannianBoundaryLength.density e metric z c t))) S),
        t ∈ S \ K → q t * v (physicalPoint e z c t) = 0 := by
      rw [restrict_withDensity']
      exact hzeroK
    have himp := (ae_restrict_iff' hSmeas).mp hrestricted
    filter_upwards [himp] with t ht
    intro htSK
    exact ht htSK.1 htSK
  refine ⟨hi, ?_⟩
  calc
    (∫ p, (n : M → ℝ) p * v p ∂ν) =
        ∫ p in B, (n : M → ℝ) p * v p ∂ν :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hzero).symm
    _ = ∫ t, (n : M → ℝ) (physicalPoint e z c t) *
        v (physicalPoint e z c t) ∂lengthMeasure e z c metric K := by
      rw [← hmap]
      exact integral_map hgmap (hmap.symm ▸ hi.restrict.aestronglyMeasurable)
    _ = ∫ t, q t * v (physicalPoint e z c t)
        ∂lengthMeasure e z c metric K := integral_congr_ae hread
    _ = ∫ t, q t * v (physicalPoint e z c t)
        ∂lengthMeasure e z c metric S := by
      simp only [lengthMeasure, ← restrict_withDensity']
      exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        hSmeas.nullMeasurableSet hKS hzeroKBase).symm
    _ = ∫ t, q t * φ (boundaryPoint t)
        ∂lengthMeasure e z c metric S := by
      apply integral_congr_ae
      have hmem : ∀ᵐ t ∂lengthMeasure e z c metric S, t ∈ S := by
        unfold lengthMeasure
        exact (withDensity_absolutelyContinuous _ _).ae_le
          (ae_restrict_mem
            (isCompact_boundaryParameters e z (P i).compact_buffer).measurableSet)
      filter_upwards [hmem, h0, h1] with t ht ht0 ht1
      have htD := hSD ht
      rw [show φ (boundaryPoint t) = (P i).cutoff (linePoint e z t) *
          v (physicalPoint e z c t) from scalar_boundary e C (P i) v t]
      by_cases hpC : physicalPoint e z c t ∈ (P i).core
      · have hcut := (P i).cutoff_one_on_core (physicalPoint e z c t) hpC
        rw [physicalPoint_coordinates e z c htD] at hcut
        have hc : (P i).cutoff (linePoint e z t) = 1 := by
          simpa using hcut.self_of_nhds
        rw [hc, one_mul]
      · have hz0 := ht0 htD hpC
        have hz1 := ht1 htD hpC
        simp only [q, Fin.sum_univ_two, hz0, hz1, mul_zero, add_zero, zero_mul]

/-- A finite local Poisson field has a physical boundary `L²` conormal whose
pairing occurs literally in Green's identity for every core-supported smooth
test. -/
theorem exists_localConormal_green
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q)
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∃ n : BoundaryL2 e C metric hboundary,
      (n : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
        (coreBoundary e C (P i)).indicator (fun p ↦
          ∑ j, conormalCoeff (I e) (b e) (C.centres (P i).chartIndex) j p *
            (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ)
              (boundaryCoordinate e (P i).modelPoint
                (C.centres (P i).chartIndex) p)) ∧
      ∀ {v : M → ℝ}, ContMDiff (I e) 𝓘(ℝ, ℝ) 2 v →
        tsupport v ⊆ (P i).core →
        Integrable (fun p ↦ (n : M → ℝ) p * v p)
          (boundaryMeasure e C metric hboundary) ∧
        let u := FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
          e C P Q R ha scale g N i
        let A := coefficient e C (P i)
        let φ := scalar e C (P i) v
        Eq
          (∫ x, ∑ k, ∑ l,
            A k l x * HalfSpaceWithinGreen.withinPartial
              (scalar e C (P i) u) l x *
                HalfSpaceWithinGreen.withinPartial φ k x
            ∂(volume.restrict upperHalfPlane))
          ((∫ p, (n : M → ℝ) p * v p
              ∂boundaryMeasure e C metric hboundary) -
            ∫ x, ∑ k, ∑ l,
              (A k l x * HalfSpaceWithinGreen.withinPartial
                  (HalfSpaceWithinGreen.withinPartial
                    (scalar e C (P i) u) l) k x +
                HalfSpaceWithinGreen.withinPartial (A k l) k x *
                  HalfSpaceWithinGreen.withinPartial
                    (scalar e C (P i) u) l x) * φ x
              ∂(volume.restrict upperHalfPlane)) := by
  intro instMetric instContinuous instContDiff
  obtain ⟨n, hn⟩ := exists_localConormal
    e metric C hboundary P Q R ha scale g N i
  refine ⟨n, hn, ?_⟩
  intro v hv hvS
  have hp := integral_localConormal_mul_eq_length
    e metric C hboundary P Q R ha scale g N i n hn hv.continuous hvS
  refine ⟨hp.1, ?_⟩
  have hg := green_surfacePlateauLocalPoisson_length
    e metric C P Q R ha scale g N i hv
  dsimp only at hp hg ⊢
  rw [hp.2] at ⊢
  exact hg

/-- A finite local Poisson field has a physical boundary `L²` conormal whose
pairing occurs literally in Green's identity for every compactly supported
global smooth test. -/
theorem exists_localConormal_green_global
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q)
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∃ n : BoundaryL2 e C metric hboundary,
      (n : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
        (coreBoundary e C (P i)).indicator (fun p ↦
          ∑ j, conormalCoeff (I e) (b e) (C.centres (P i).chartIndex) j p *
            (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ)
              (boundaryCoordinate e (P i).modelPoint
                (C.centres (P i).chartIndex) p)) ∧
      ∀ {v : M → ℝ}, ContMDiff (I e) 𝓘(ℝ, ℝ) 2 v →
        HasCompactSupport v →
        Integrable (fun p ↦ (n : M → ℝ) p * v p)
          (boundaryMeasure e C metric hboundary) ∧
        let u := FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
          e C P Q R ha scale g N i
        let A := coefficient e C (P i)
        let φ := scalar e C (P i) v
        Eq
          (∫ x, ∑ k, ∑ l,
            A k l x * HalfSpaceWithinGreen.withinPartial
              (scalar e C (P i) u) l x *
                HalfSpaceWithinGreen.withinPartial φ k x
            ∂(volume.restrict upperHalfPlane))
          ((∫ p, (n : M → ℝ) p * v p
              ∂boundaryMeasure e C metric hboundary) -
            ∫ x, ∑ k, ∑ l,
              (A k l x * HalfSpaceWithinGreen.withinPartial
                  (HalfSpaceWithinGreen.withinPartial
                    (scalar e C (P i) u) l) k x +
                HalfSpaceWithinGreen.withinPartial (A k l) k x *
                  HalfSpaceWithinGreen.withinPartial
                    (scalar e C (P i) u) l x) * φ x
              ∂(volume.restrict upperHalfPlane)) := by
  intro instMetric instContinuous instContDiff
  obtain ⟨n, hn⟩ := exists_localConormal
    e metric C hboundary P Q R ha scale g N i
  refine ⟨n, hn, ?_⟩
  intro v hv hvc
  have hp := integral_localConormal_mul_eq_length_global
    e metric C hboundary P Q R ha scale g N i n hn hv.continuous hvc
  refine ⟨hp.1, ?_⟩
  have hg := green_surfacePlateauLocalPoisson_length
    e metric C P Q R ha scale g N i hv
  dsimp only at hp hg ⊢
  rw [hp.2] at ⊢
  exact hg

/-- The finitely many patch conormals assemble into one global physical
`L²(ds_g)` class.  Its representative and every fixed `L²` pairing are the
literal finite sums of the patchwise ones. -/
theorem exists_finiteConormalAssembly
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    ∃ n : BoundaryL2 e C metric hboundary,
    ∃ nloc : Fin r → BoundaryL2 e C metric hboundary,
      n = ∑ i, nloc i ∧
      (∀ i, (nloc i : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
        (coreBoundary e C (P i)).indicator (fun p ↦
          ∑ j, conormalCoeff (I e) (b e) (C.centres (P i).chartIndex) j p *
            (localFirstTrace e C P Q R (ha i) scale g N i j : ℝ → ℝ)
              (boundaryCoordinate e (P i).modelPoint
                (C.centres (P i).chartIndex) p))) ∧
      (n : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary] (fun p ↦ ∑ i,
        (coreBoundary e C (P i)).indicator (fun x ↦
          ∑ j, conormalCoeff (I e) (b e) (C.centres (P i).chartIndex) j x *
            (localFirstTrace e C P Q R (ha i) scale g N i j : ℝ → ℝ)
              (boundaryCoordinate e (P i).modelPoint
                (C.centres (P i).chartIndex) x)) p) ∧
      ∀ w : BoundaryL2 e C metric hboundary,
        Integrable (fun p ↦ (n : M → ℝ) p * (w : M → ℝ) p)
          (boundaryMeasure e C metric hboundary) ∧
        (∫ p, (n : M → ℝ) p * (w : M → ℝ) p
            ∂boundaryMeasure e C metric hboundary) =
          ∑ i, ∫ p, (nloc i : M → ℝ) p * (w : M → ℝ) p
            ∂boundaryMeasure e C metric hboundary := by
  intro instMetric
  classical
  choose nloc hnloc using fun i ↦ exists_localConormal
    e metric C hboundary P Q R (ha i) scale g N i
  let n : BoundaryL2 e C metric hboundary := ∑ i, nloc i
  refine ⟨n, nloc, rfl, hnloc, ?_, ?_⟩
  · have hread : ∀ᵐ p ∂boundaryMeasure e C metric hboundary, ∀ i,
      (nloc i : M → ℝ) p =
        (coreBoundary e C (P i)).indicator (fun x ↦
          ∑ j, conormalCoeff (I e) (b e) (C.centres (P i).chartIndex) j x *
            (localFirstTrace e C P Q R (ha i) scale g N i j : ℝ → ℝ)
              (boundaryCoordinate e (P i).modelPoint
                (C.centres (P i).chartIndex) x)) p :=
      ae_all_iff.mpr hnloc
    filter_upwards [Lp.coeFn_finsetSum Finset.univ nloc, hread]
      with p hp hreadp
    change ((∑ i, nloc i : BoundaryL2 e C metric hboundary) : M → ℝ) p = _
    rw [hp, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ ↦ hreadp i)
  · intro w
    have hlocInt (i : Fin r) : Integrable
        (fun p ↦ (nloc i : M → ℝ) p * (w : M → ℝ) p)
        (boundaryMeasure e C metric hboundary) := by
      simpa only [Real.inner_apply] using
        L2.integrable_inner (𝕜 := ℝ) (nloc i) w
    have hnInt : Integrable
        (fun p ↦ (n : M → ℝ) p * (w : M → ℝ) p)
        (boundaryMeasure e C metric hboundary) := by
      simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) n w
    refine ⟨hnInt, ?_⟩
    have hcoe := Lp.coeFn_finsetSum Finset.univ nloc
    calc
      (∫ p, (n : M → ℝ) p * (w : M → ℝ) p
          ∂boundaryMeasure e C metric hboundary) =
          ∫ p, ∑ i, (nloc i : M → ℝ) p * (w : M → ℝ) p
            ∂boundaryMeasure e C metric hboundary := by
        apply integral_congr_ae
        filter_upwards [hcoe] with p hp
        change ((∑ i, nloc i : BoundaryL2 e C metric hboundary) : M → ℝ) p *
            (w : M → ℝ) p = _
        rw [hp, Finset.sum_apply, Finset.sum_mul]
      _ = _ := integral_finsetSum Finset.univ (fun i _ ↦ hlocInt i)

/-- The literal physical conormal reading of a finite plateau-Poisson family. -/
def finiteConormalReading
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) : M → ℝ :=
  fun p ↦ ∑ i, (coreBoundary e C (P i)).indicator (fun x ↦
    ∑ j, conormalCoeff (I e) (b e) (C.centres (P i).chartIndex) j x *
      (localFirstTrace e C P Q R (ha i) scale g N i j : ℝ → ℝ)
        (boundaryCoordinate e (P i).modelPoint
          (C.centres (P i).chartIndex) x)) p

/-- The finite family of local Green identities has one physical boundary
conormal against every global compact smooth test.  The remaining two sides
are still displayed as finite sums of their intrinsic coordinate integrals. -/
theorem exists_finiteConormal_coordinateGreen_global
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∃ n : BoundaryL2 e C metric hboundary,
      (n : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
          finiteConormalReading e C P Q R a ha scale g N ∧
      ∀ {v : M → ℝ}, ContMDiff (I e) 𝓘(ℝ, ℝ) 2 v →
        HasCompactSupport v →
        Integrable (fun p ↦ (n : M → ℝ) p * v p)
          (boundaryMeasure e C metric hboundary) ∧
        (∑ i, ∫ x, ∑ k, ∑ l,
          coefficient e C (P i) k l x *
            HalfSpaceWithinGreen.withinPartial
              (scalar e C (P i)
                (FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
                  e C P Q R (ha i) scale g N i)) l x *
            HalfSpaceWithinGreen.withinPartial (scalar e C (P i) v) k x
          ∂(volume.restrict upperHalfPlane)) =
          (∫ p, (n : M → ℝ) p * v p
            ∂boundaryMeasure e C metric hboundary) -
          ∑ i, ∫ x, ∑ k, ∑ l,
            (coefficient e C (P i) k l x *
                HalfSpaceWithinGreen.withinPartial
                  (HalfSpaceWithinGreen.withinPartial
                    (scalar e C (P i)
                      (FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
                        e C P Q R (ha i) scale g N i)) l) k x +
              HalfSpaceWithinGreen.withinPartial
                  (coefficient e C (P i) k l) k x *
                HalfSpaceWithinGreen.withinPartial
                  (scalar e C (P i)
                    (FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
                      e C P Q R (ha i) scale g N i)) l x) *
              scalar e C (P i) v x
            ∂(volume.restrict upperHalfPlane) := by
  intro instMetric instContinuous instContDiff
  obtain ⟨n, nloc, hn, hnloc, hnread, _hpair⟩ :=
    exists_finiteConormalAssembly
      e metric C hboundary P Q R a ha scale g N
  refine ⟨n, ?_, ?_⟩
  · change (n : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
      (fun p ↦ ∑ i, (coreBoundary e C (P i)).indicator (fun x ↦
        ∑ j, conormalCoeff (I e) (b e) (C.centres (P i).chartIndex) j x *
          (localFirstTrace e C P Q R (ha i) scale g N i j : ℝ → ℝ)
            (boundaryCoordinate e (P i).modelPoint
              (C.centres (P i).chartIndex) x)) p)
    exact hnread
  intro v hv hvc
  let ν := boundaryMeasure e C metric hboundary
  letI : IsFiniteMeasure ν := (boundaryMeasure_spec e C metric hboundary).1
  have hvL : MemLp v 2 ν := hv.continuous.memLp_of_hasCompactSupport hvc
  have hnInt : Integrable (fun p ↦ (n : M → ℝ) p * v p) ν :=
    (Lp.memLp n).integrable_mul hvL
  have hp (i : Fin r) := integral_localConormal_mul_eq_length_global
    e metric C hboundary P Q R (ha i) scale g N i (nloc i) (hnloc i)
      hv.continuous hvc
  have hg (i : Fin r) := green_surfacePlateauLocalPoisson_length
    e metric C P Q R (ha i) scale g N i hv
  have hlocal (i : Fin r) :
      (∫ x, ∑ k, ∑ l,
        coefficient e C (P i) k l x *
          HalfSpaceWithinGreen.withinPartial
            (scalar e C (P i)
              (FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
                e C P Q R (ha i) scale g N i)) l x *
          HalfSpaceWithinGreen.withinPartial (scalar e C (P i) v) k x
        ∂(volume.restrict upperHalfPlane)) =
        (∫ p, (nloc i : M → ℝ) p * v p ∂ν) -
        ∫ x, ∑ k, ∑ l,
          (coefficient e C (P i) k l x *
              HalfSpaceWithinGreen.withinPartial
                (HalfSpaceWithinGreen.withinPartial
                  (scalar e C (P i)
                    (FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
                      e C P Q R (ha i) scale g N i)) l) k x +
            HalfSpaceWithinGreen.withinPartial
                (coefficient e C (P i) k l) k x *
              HalfSpaceWithinGreen.withinPartial
                (scalar e C (P i)
                  (FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
                    e C P Q R (ha i) scale g N i)) l x) *
            scalar e C (P i) v x
          ∂(volume.restrict upperHalfPlane) := by
    have hpi := hp i
    have hgi := hg i
    dsimp only at hpi hgi ⊢
    rw [← hpi.2] at hgi
    exact hgi
  have hlocInt (i : Fin r) :
      Integrable (fun p ↦ (nloc i : M → ℝ) p * v p) ν := (hp i).1
  have hcoe := Lp.coeFn_finsetSum Finset.univ nloc
  have hpair : (∫ p, (n : M → ℝ) p * v p ∂ν) =
      ∑ i, ∫ p, (nloc i : M → ℝ) p * v p ∂ν := by
    rw [hn]
    calc
      (∫ p, ((∑ i, nloc i : BoundaryL2 e C metric hboundary) : M → ℝ) p *
          v p ∂ν) =
          ∫ p, ∑ i, (nloc i : M → ℝ) p * v p ∂ν := by
        apply integral_congr_ae
        filter_upwards [hcoe] with p hpcoe
        rw [hpcoe, Finset.sum_apply, Finset.sum_mul]
      _ = _ := integral_finsetSum Finset.univ (fun i _ ↦ hlocInt i)
  refine ⟨hnInt, ?_⟩
  calc
    _ = ∑ i, ((∫ p, (nloc i : M → ℝ) p * v p ∂ν) -
        ∫ x, ∑ k, ∑ l,
          (coefficient e C (P i) k l x *
              HalfSpaceWithinGreen.withinPartial
                (HalfSpaceWithinGreen.withinPartial
                  (scalar e C (P i)
                    (FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
                      e C P Q R (ha i) scale g N i)) l) k x +
            HalfSpaceWithinGreen.withinPartial
                (coefficient e C (P i) k l) k x *
              HalfSpaceWithinGreen.withinPartial
                (scalar e C (P i)
                  (FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
                    e C P Q R (ha i) scale g N i)) l x) *
            scalar e C (P i) v x
          ∂(volume.restrict upperHalfPlane)) :=
      Finset.sum_congr rfl (fun i _ ↦ hlocal i)
    _ = (∑ i, ∫ p, (nloc i : M → ℝ) p * v p ∂ν) -
        ∑ i, ∫ x, ∑ k, ∑ l,
          (coefficient e C (P i) k l x *
              HalfSpaceWithinGreen.withinPartial
                (HalfSpaceWithinGreen.withinPartial
                  (scalar e C (P i)
                    (FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
                      e C P Q R (ha i) scale g N i)) l) k x +
            HalfSpaceWithinGreen.withinPartial
                (coefficient e C (P i) k l) k x *
              HalfSpaceWithinGreen.withinPartial
                (scalar e C (P i)
                  (FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
                    e C P Q R (ha i) scale g N i)) l x) *
            scalar e C (P i) v x
          ∂(volume.restrict upperHalfPlane) := by
      rw [Finset.sum_sub_distrib]
    _ = _ := by rw [← hpair]

end SteklovLean.RiemannianPoissonFinitePhysicalGreen

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianPoissonFinitePhysicalGreen.exists_localConormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFinitePhysicalGreen.exists_localConormal

/-- info: 'SteklovLean.RiemannianPoissonFinitePhysicalGreen.integral_localConormal_mul_eq_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFinitePhysicalGreen.integral_localConormal_mul_eq_length

/-- info: 'SteklovLean.RiemannianPoissonFinitePhysicalGreen.integral_localConormal_mul_eq_length_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFinitePhysicalGreen.integral_localConormal_mul_eq_length_global

/-- info: 'SteklovLean.RiemannianPoissonFinitePhysicalGreen.exists_localConormal_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFinitePhysicalGreen.exists_localConormal_green

/-- info: 'SteklovLean.RiemannianPoissonFinitePhysicalGreen.exists_localConormal_green_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFinitePhysicalGreen.exists_localConormal_green_global

/-- info: 'SteklovLean.RiemannianPoissonFinitePhysicalGreen.exists_finiteConormalAssembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFinitePhysicalGreen.exists_finiteConormalAssembly

/-- info: 'SteklovLean.RiemannianPoissonFinitePhysicalGreen.exists_finiteConormal_coordinateGreen_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFinitePhysicalGreen.exists_finiteConormal_coordinateGreen_global
