module

public import SteklovLean.FullChartIntrinsicCoreGreen
public import SteklovLean.FullChartCorePhysicalTest

@[expose] public section

/-! # Intrinsic Green identity for physical local tests

The compact coordinate test constructed from a physical `C¹` function has
the same first derivatives on the chart target.  Consequently the intrinsic
coordinate energy is the genuine Riemannian gradient pairing.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.FullChartIntrinsicPhysicalTestGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport FullChartCoreDomain FullChartIntrinsicCoreDomain
open FullChartIntrinsicCoreLaplacian FullChartIntrinsicC1FluxCoefficients
open FullChartSmoothBoundaryScalar FullChartBoundaryPullbackApprox
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWithinApprox RiemannianChartFlux ClosableManifold
open FullChartCenteredAreaMeasure FullChartCoreAreaPair
open RiemannianCenteredAreaIntegration FullChartCorePhysicalTest
open FullChartIntrinsicCoreGreen FullChartPhysicalScalarPullback
open FullChartBoundaryParameter

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  [RiemannianBundle (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "c" => C.centres P.chartIndex
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
local notation "A" => coefficient e C P
local notation "D" => planeTarget e P.modelPoint c
local notation "pt" => point e P.modelPoint c

/-- Pointwise identification of the localized coordinate energy with the
physical Riemannian gradient pairing.  Only the two coordinate derivatives
of the test at the point under consideration are needed. -/
theorem energy_eq_at {u f : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (φ : CoordinatePlane → ℝ)
    {y : CoordinatePlane} (hyD : y ∈ domain e C P)
    (hyU : y ∈ openUpperHalfPlane)
    (hφd : ∀ i : Fin 2, withinPartial φ i y =
      ChartDirectionalDerivative.D I b c i f
        ((extChartAt I c).symm ((T).symm y))) :
    (∑ i, ∑ j, A i j y * withinPartial (scalar e C P u) j y *
      withinPartial φ i y) =
      RiemannianChartArea.area I b c (pt y) *
        inner ℝ (ContGrad.grad I u (pt y)) (ContGrad.grad I f (pt y)) := by
  have hyT : y ∈ D := core_upper_mem_target e C P hyD (open_upper_subset hyU)
  have ht := inverse_mem_target e P.modelPoint c hyT
  have hp : (extChartAt I c).symm ((T).symm y) ∈
      (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target ht
  have h := RiemannianChartFlux.covector_grad_eq I b c _ hp
    (mvfderiv I u ((extChartAt I c).symm ((T).symm y))) f
  have huD (j : Fin 2) :
      withinPartial (scalar e C P u) j y =
        ChartDirectionalDerivative.D I b c j u
          ((extChartAt I c).symm ((T).symm y)) := by
    rw [withinFirst_scalar_eq_chart e C P hu hyD hyU]
    rw [ClassicalWeakChartDerivative.fderiv_chartRep_reading I c isOpen_univ
      (hu.contMDiffOn.of_le (by norm_num))
      (show (T).symm y ∈ ClassicalWeakChartDerivative.modelDomain I c Set.univ from
        ⟨inverse_mem_chartU e C P hyD hyU, mem_univ _⟩)]
    simp only [ChartDirectionalDerivative.D, ImmersionChartConormal.axis,
      chartFrameFib, chartFrame_eq_symmL I hp]
    rfl
  have hframe (j : Fin 2) :
      mvfderiv I u ((extChartAt I c).symm ((T).symm y))
          (chartFrameFib I c ((extChartAt I c).symm ((T).symm y)) (b j)) =
        ChartDirectionalDerivative.D I b c j u
          ((extChartAt I c).symm ((T).symm y)) := by
    unfold ChartDirectionalDerivative.D ImmersionChartConormal.axis chartFrameFib
    rw [chartFrame_eq_symmL I hp]
    rfl
  rw [point_eq_inverse e P.modelPoint c hyT] at ⊢
  rw [ContGrad.mvfderiv_eq_inner_grad] at h
  simp_rw [hframe] at h
  simp_rw [hφd, coefficient_eq e C P hyD, huD]
  simp only [RiemannianChartFlux.fluxCoeff]
  calc
    _ = RiemannianChartArea.area I b c
          ((extChartAt I c).symm ((T).symm y)) *
        (∑ i, ∑ j, (chartGram I b c
          ((extChartAt I c).symm ((T).symm y)))⁻¹ i j *
          ChartDirectionalDerivative.D I b c j u
            ((extChartAt I c).symm ((T).symm y)) *
          ChartDirectionalDerivative.D I b c i f
            ((extChartAt I c).symm ((T).symm y))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := congrArg
      (fun r : ℝ ↦ RiemannianChartArea.area I b c
        ((extChartAt I c).symm ((T).symm y)) * r) h.symm

/-- The previous chart-wide derivative interface is retained for callers
that already carry a coordinate representative on the whole target. -/
theorem energy_eq {u f : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (φ : CoordinatePlane → ℝ)
    (hφd : ∀ y ∈ D, ∀ i : Fin 2, withinPartial φ i y =
      ChartDirectionalDerivative.D I b c i f ((extChartAt I c).symm ((T).symm y)))
    {y : CoordinatePlane} (hyD : y ∈ domain e C P)
    (hyU : y ∈ openUpperHalfPlane) :
    (∑ i, ∑ j, A i j y * withinPartial (scalar e C P u) j y *
      withinPartial φ i y) =
      RiemannianChartArea.area I b c (pt y) *
        inner ℝ (ContGrad.grad I u (pt y)) (ContGrad.grad I f (pt y)) := by
  exact energy_eq_at e C P hu φ hyD hyU
    (fun i ↦ hφd y (core_upper_mem_target e C P hyD (open_upper_subset hyU)) i)

/-- A coordinate test supported in the unit domain inherits the zero physical
boundary values of the physical function it reads on the chart target. -/
theorem test_boundary_zero {f : M → ℝ} {φ : CoordinatePlane → ℝ}
    (hfzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0)
    (hφD : tsupport φ ⊆ domain e C P)
    (hφeq : EqOn φ (FullChartPhysicalScalarPullback.read e P.modelPoint c f) D) :
    ∀ t : ℝ, φ (boundaryPoint t) = 0 := by
  intro t
  by_cases ht : boundaryPoint t ∈ D
  · rw [hφeq ht]
    have hparam : t ∈ parameterDomain e P.modelPoint c := by
      change linePoint e P.modelPoint t ∈ (extChartAt I c).target
      rw [linePoint_eq_inverse_affine]
      exact inverse_mem_target e P.modelPoint c ht
    have hz := hfzero (physicalPoint e P.modelPoint c t)
      (physicalPoint_isBoundaryPoint e P.modelPoint c
        P.modelPoint_mem_frontier hparam)
    change f ((extChartAt I c).symm ((T).symm (boundaryPoint t))) = 0
    rw [← linePoint_eq_inverse_affine]
    exact hz
  · exact test_zero_off_target e C P hφD (by simp [upperHalfPlane, boundaryPoint]) ht

/-- A test supported in the unit domain has zero first derivatives off that
domain, because it has an ambient zero germ there. -/
theorem partial_zero_of_not_mem_domain {φ : CoordinatePlane → ℝ}
    (hφD : tsupport φ ⊆ domain e C P) {y : CoordinatePlane}
    (hyD : y ∉ domain e C P) (i : Fin 2) :
    withinPartial φ i y = 0 := by
  have hnot : y ∉ tsupport φ := fun hy ↦ hyD (hφD hy)
  have he : φ =ᶠ[𝓝 y] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  simp [withinPartial, he.fderivWithin_eq_of_nhds]

/-- On the chart target, failure of the unit-domain condition puts a
core-supported physical function outside its topological support. -/
theorem grad_zero_of_not_mem_domain {f : M → ℝ}
    (hfS : tsupport f ⊆ P.core) {y : CoordinatePlane} (hyT : y ∈ D)
    (hyD : y ∉ domain e C P) : ContGrad.grad I f (pt y) = 0 := by
  apply ContGrad.grad_eq_zero_of_notMem_tsupport I
  intro hp
  have hread := reading_mem_domain e C P (hfS hp)
  rw [point_eq_inverse e P.modelPoint c hyT,
    (extChartAt I c).right_inv (inverse_mem_target e P.modelPoint c hyT),
    Homeomorph.apply_symm_apply] at hread
  exact hyD hread

/-- The localized coordinate energy of the constructed test is exactly the
physical gradient pairing on the chart source. -/
theorem integral_energy_eq_physical {u f : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u) (hfS : tsupport f ⊆ P.core)
    {φ : CoordinatePlane → ℝ} (hφD : tsupport φ ⊆ domain e C P)
    (hφd : ∀ y ∈ D, ∀ i : Fin 2, withinPartial φ i y =
      ChartDirectionalDerivative.D I b c i f ((extChartAt I c).symm ((T).symm y))) :
    (∫ y, ∑ i, ∑ j, A i j y * withinPartial (scalar e C P u) j y *
        withinPartial φ i y ∂(volume.restrict upperHalfPlane)) =
      ∫ q, inner ℝ (ContGrad.grad I u q) (ContGrad.grad I f q)
        ∂((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
          (chartAt (EuclideanHalfSpace 2) c).source) := by
  let g : M → ℝ := fun q ↦ inner ℝ (ContGrad.grad I u q) (ContGrad.grad I f q)
  have hphysical := integral_riemannian_basisHaar e P.modelPoint c g
  have hDU : D ⊆ upperHalfPlane := planeTarget_subset_upper e C P
  have hup : ∀ᵐ y ∂(volume.restrict upperHalfPlane), y ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  have hupD : ∀ᵐ y ∂(volume.restrict D), y ∈ openUpperHalfPlane :=
    hup.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
  calc
    _ = ∫ y in D, ∑ i, ∑ j, A i j y *
        withinPartial (scalar e C P u) j y * withinPartial φ i y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_upperHalfPlane hDU
      intro y hy
      simp only [partial_zero_off_target e C P hφD hy.1 hy.2,
        mul_zero, Finset.sum_const_zero]
    _ = ∫ y in D, RiemannianChartArea.area I b c (pt y) * g (pt y) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_planeTarget e P.modelPoint c), hupD]
        with y hyT hyU
      by_cases hyD : y ∈ domain e C P
      · exact energy_eq e C P hu φ hφd hyD hyU
      · have hφ0 := partial_zero_of_not_mem_domain e C P hφD hyD
        have hg0 := grad_zero_of_not_mem_domain e C P hfS hyT hyD
        simp only [hφ0, mul_zero, Finset.sum_const_zero, g, hg0, inner_zero_right]
    _ = _ := hphysical.symm

/-- The divergence bulk paired with an arbitrary compact coordinate test
supported in the unit domain is the area-weighted intrinsic Laplacian. -/
theorem bulk_mul_test_ae {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u) {φ : CoordinatePlane → ℝ}
    (hφD : tsupport φ ⊆ domain e C P) :
    (fun y ↦ (∑ i, ∑ j,
      (A i j y * withinPartial (withinPartial (scalar e C P u) j) i y +
        withinPartial (A i j) i y * withinPartial (scalar e C P u) j y)) * φ y) =ᵐ[
      volume.restrict upperHalfPlane]
    (fun y ↦ (RiemannianChartArea.area I b c
        ((extChartAt I c).symm ((T).symm y)) *
      RiemannianSmoothChartFlux.laplacianField I u
        ((extChartAt I c).symm ((T).symm y))) * φ y) := by
  have hup : ∀ᵐ y ∂(volume.restrict upperHalfPlane), y ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  filter_upwards [hup] with y hyU
  by_cases hyD : y ∈ domain e C P
  · rw [bulk_eq_area_mul_laplacian e C P hu hyD hyU]
  · have hzero := image_eq_zero_of_notMem_tsupport
      (fun h ↦ hyD (hφD h))
    rw [hzero, mul_zero, mul_zero]

theorem integral_bulk_mul_test_eq_laplacian {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u) {φ : CoordinatePlane → ℝ}
    (hφD : tsupport φ ⊆ domain e C P) :
    (∫ y, (∑ i, ∑ j,
      (A i j y * withinPartial (withinPartial (scalar e C P u) j) i y +
        withinPartial (A i j) i y * withinPartial (scalar e C P u) j y)) * φ y
      ∂(volume.restrict upperHalfPlane)) =
    ∫ y, (RiemannianChartArea.area I b c
        ((extChartAt I c).symm ((T).symm y)) *
      RiemannianSmoothChartFlux.laplacianField I u
        ((extChartAt I c).symm ((T).symm y))) * φ y
      ∂(volume.restrict upperHalfPlane) := by
  exact integral_congr_ae (bulk_mul_test_ae e C P hu hφD)

/-- The area-weighted intrinsic Laplacian paired with a coordinate test that
reads `f` on the target is the literal physical pairing. -/
theorem integral_laplacian_test_eq_physical {u f : M → ℝ}
    {φ : CoordinatePlane → ℝ} (hφD : tsupport φ ⊆ domain e C P)
    (hφeq : EqOn φ (FullChartPhysicalScalarPullback.read e P.modelPoint c f) D) :
    (∫ y, (RiemannianChartArea.area I b c
        ((extChartAt I c).symm ((T).symm y)) *
      RiemannianSmoothChartFlux.laplacianField I u
        ((extChartAt I c).symm ((T).symm y))) * φ y
      ∂(volume.restrict upperHalfPlane)) =
    ∫ q, RiemannianSmoothChartFlux.laplacianField I u q * f q
      ∂((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
        (chartAt (EuclideanHalfSpace 2) c).source) := by
  let g : M → ℝ := fun q ↦ RiemannianSmoothChartFlux.laplacianField I u q * f q
  have hphysical := integral_riemannian_basisHaar e P.modelPoint c g
  have hDU : D ⊆ upperHalfPlane := planeTarget_subset_upper e C P
  calc
    _ = ∫ y in D, (RiemannianChartArea.area I b c
        ((extChartAt I c).symm ((T).symm y)) *
      RiemannianSmoothChartFlux.laplacianField I u
        ((extChartAt I c).symm ((T).symm y))) * φ y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_upperHalfPlane hDU
      intro y hy
      rw [test_zero_off_target e C P hφD hy.1 hy.2, mul_zero]
    _ = ∫ y in D, RiemannianChartArea.area I b c (pt y) * g (pt y) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_planeTarget e P.modelPoint c)]
        with y hy
      rw [hφeq hy, point_eq_inverse e P.modelPoint c hy]
      dsimp only [g, FullChartPhysicalScalarPullback.read]
      ring
    _ = _ := hphysical.symm

/-- The two physical pairings occurring in local Green are genuinely
integrable.  This prevents the total-Bochner convention from hiding a
nonintegrable local identity. -/
theorem physical_pairings_integrable {u f : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u) (hfS : tsupport f ⊆ P.core)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiffOn ℝ 1 φ upperHalfPlane)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ domain e C P)
    (hφeq : EqOn φ (FullChartPhysicalScalarPullback.read e P.modelPoint c f) D)
    (hφd : ∀ y ∈ D, ∀ i : Fin 2, withinPartial φ i y =
      ChartDirectionalDerivative.D I b c i f ((extChartAt I c).symm ((T).symm y))) :
    Integrable (fun q ↦ inner ℝ (ContGrad.grad I u q) (ContGrad.grad I f q))
        ((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
          (chartAt (EuclideanHalfSpace 2) c).source) ∧
      Integrable (fun q ↦ RiemannianSmoothChartFlux.laplacianField I u q * f q)
        ((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
          (chartAt (EuclideanHalfSpace 2) c).source) := by
  let G := HalfSpaceBoundaryLimits.toUpperGreenW22Data
    (HalfSpaceWithinApprox.interiorApprox (contDiffOn_scalar e C P hu)
      (hasCompactSupport_scalar e C P u))
  have hi := HalfSpaceC1FluxGreen.flux_pairings G
    (contDiffOn_coefficient e C P) hφ hφc
  have hDU : D ⊆ upperHalfPlane := planeTarget_subset_upper e C P
  have hup : ∀ᵐ y ∂(volume.restrict upperHalfPlane), y ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  have hupD : ∀ᵐ y ∂(volume.restrict D), y ∈ openUpperHalfPlane :=
    hup.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
  have henergyCoord : Integrable (fun y ↦ ∑ i, ∑ j,
      A i j y * withinPartial (scalar e C P u) j y * withinPartial φ i y)
      (volume.restrict upperHalfPlane) := by
    simpa only [G, HalfSpaceBoundaryLimits.toUpperGreenW22Data,
      HalfSpaceWithinApprox.interiorApprox] using hi.1
  let eg : M → ℝ := fun q ↦ inner ℝ (ContGrad.grad I u q) (ContGrad.grad I f q)
  have henergyAE : (fun y ↦ ∑ i, ∑ j,
      A i j y * withinPartial (scalar e C P u) j y * withinPartial φ i y) =ᵐ[volume.restrict D]
      (fun y ↦ RiemannianChartArea.area I b c (pt y) * eg (pt y)) := by
    filter_upwards [ae_restrict_mem (measurableSet_planeTarget e P.modelPoint c), hupD]
      with y hyT hyU
    by_cases hyD : y ∈ domain e C P
    · exact energy_eq e C P hu φ hφd hyD hyU
    · have hφ0 := partial_zero_of_not_mem_domain e C P hφD hyD
      have hg0 := grad_zero_of_not_mem_domain e C P hfS hyT hyD
      simp only [hφ0, mul_zero, Finset.sum_const_zero, eg, hg0, inner_zero_right]
  have henergyArea : Integrable (fun y ↦ eg (pt y))
      (RiemannianCenteredAreaMeasure.areaMeasure e P.modelPoint c) := by
    apply (RiemannianCenteredAreaIntegration.integrable_area_iff e P.modelPoint c _).mpr
    exact (henergyCoord.mono_measure (Measure.restrict_mono hDU le_rfl)).congr henergyAE
  have henergyPhysical :=
    (integrable_riemannian_basisHaar_iff e P.modelPoint c eg).mpr henergyArea
  have hbulkCoord : Integrable (fun y ↦ ∑ i, ∑ j,
      (A i j y * withinPartial (withinPartial (scalar e C P u) j) i y +
        withinPartial (A i j) i y * withinPartial (scalar e C P u) j y) * φ y)
      (volume.restrict upperHalfPlane) := by
    simpa only [G, HalfSpaceBoundaryLimits.toUpperGreenW22Data,
      HalfSpaceWithinApprox.interiorApprox] using hi.2.1
  have hbulkAE := bulk_mul_test_ae e C P hu hφD
  have hlapCoord : Integrable (fun y ↦
      (RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm y)) *
        RiemannianSmoothChartFlux.laplacianField I u
          ((extChartAt I c).symm ((T).symm y))) * φ y)
      (volume.restrict upperHalfPlane) := by
    apply hbulkCoord.congr
    simpa only [Finset.sum_mul] using hbulkAE
  let lg : M → ℝ := fun q ↦ RiemannianSmoothChartFlux.laplacianField I u q * f q
  have hlapAE : (fun y ↦
      (RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm y)) *
        RiemannianSmoothChartFlux.laplacianField I u
          ((extChartAt I c).symm ((T).symm y))) * φ y) =ᵐ[volume.restrict D]
      (fun y ↦ RiemannianChartArea.area I b c (pt y) * lg (pt y)) := by
    filter_upwards [ae_restrict_mem (measurableSet_planeTarget e P.modelPoint c)] with y hy
    rw [hφeq hy, point_eq_inverse e P.modelPoint c hy]
    dsimp only [lg, FullChartPhysicalScalarPullback.read]
    ring
  have hlapArea : Integrable (fun y ↦ lg (pt y))
      (RiemannianCenteredAreaMeasure.areaMeasure e P.modelPoint c) := by
    apply (RiemannianCenteredAreaIntegration.integrable_area_iff e P.modelPoint c _).mpr
    exact (hlapCoord.mono_measure (Measure.restrict_mono hDU le_rfl)).congr hlapAE
  exact ⟨henergyPhysical,
    (integrable_riemannian_basisHaar_iff e P.modelPoint c lg).mpr hlapArea⟩

/-- Local physical Dirichlet Green identity for every `C¹` test supported in
the patch core.  The solution needs `C²`; no artificial `C²` hypothesis is
placed on the test. -/
theorem physical_green_zeroBoundary {u f : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u) (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hfzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0)
    (hfS : tsupport f ⊆ P.core) :
    Integrable (fun q ↦ inner ℝ (ContGrad.grad I u q) (ContGrad.grad I f q))
        ((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
          (chartAt (EuclideanHalfSpace 2) c).source) ∧
    Integrable (fun q ↦ RiemannianSmoothChartFlux.laplacianField I u q * f q)
        ((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
          (chartAt (EuclideanHalfSpace 2) c).source) ∧
    (∫ q, inner ℝ (ContGrad.grad I u q) (ContGrad.grad I f q)
      ∂((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
        (chartAt (EuclideanHalfSpace 2) c).source)) =
      -∫ q, RiemannianSmoothChartFlux.laplacianField I u q * f q
        ∂((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
          (chartAt (EuclideanHalfSpace 2) c).source) := by
  obtain ⟨φ, hφ, hφc, hφD, hφeq, hφd⟩ :=
    FullChartCorePhysicalTest.exists_test e C P hf hfS
  have hgreen := FullChartIntrinsicSmoothGreen.greenWithin_zero_boundary e C P
    (contDiffOn_scalar e C P hu) (hasCompactSupport_scalar e C P u)
    hφ hφc (test_boundary_zero e C P hfzero hφD hφeq)
  have henergy := integral_energy_eq_physical e C P hu hfS hφD hφd
  have hbulk := integral_bulk_mul_test_eq_laplacian e C P hu hφD
  have hbulk' :
      (∫ y, ∑ i, ∑ j,
        (A i j y * withinPartial (withinPartial (scalar e C P u) j) i y +
          withinPartial (A i j) i y * withinPartial (scalar e C P u) j y) * φ y
        ∂(volume.restrict upperHalfPlane)) =
      ∫ y, (RiemannianChartArea.area I b c
          ((extChartAt I c).symm ((T).symm y)) *
        RiemannianSmoothChartFlux.laplacianField I u
          ((extChartAt I c).symm ((T).symm y))) * φ y
        ∂(volume.restrict upperHalfPlane) := by
    simpa only [Finset.sum_mul] using hbulk
  have hlap := integral_laplacian_test_eq_physical e C P
    (u := u) hφD hφeq
  rw [henergy] at hgreen
  rw [hbulk', hlap] at hgreen
  have hip := physical_pairings_integrable e C P hu hfS hφ hφc hφD hφeq hφd
  exact ⟨hip.1, hip.2, hgreen⟩

end SteklovLean.FullChartIntrinsicPhysicalTestGreen

/-! Axiom audit. -/

/-- info: 'SteklovLean.FullChartIntrinsicPhysicalTestGreen.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicPhysicalTestGreen.energy_eq

/-- info: 'SteklovLean.FullChartIntrinsicPhysicalTestGreen.integral_energy_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicPhysicalTestGreen.integral_energy_eq_physical

/-- info: 'SteklovLean.FullChartIntrinsicPhysicalTestGreen.physical_green_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicPhysicalTestGreen.physical_green_zeroBoundary
