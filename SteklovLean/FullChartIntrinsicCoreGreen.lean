module

public import SteklovLean.FullChartIntrinsicCoreLaplacian
public import SteklovLean.FullChartIntrinsicSmoothGreen
public import SteklovLean.RiemannianCenteredAreaIntegration
public import SteklovLean.FullChartCoreAreaPair

@[expose] public section

/-! # Intrinsic Green bulk on a physical patch core

A physical test supported in a patch core makes the localized coordinate
bulk pairing equal almost everywhere, and hence under the integral, to the
area-weighted intrinsic Laplacian pairing.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.FullChartIntrinsicCoreGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport FullChartCoreDomain FullChartIntrinsicCoreDomain
open FullChartIntrinsicCoreLaplacian FullChartIntrinsicC1FluxCoefficients
open FullChartSmoothBoundaryScalar FullChartBoundaryPullbackApprox
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWithinApprox
open RiemannianChartFlux ClosableManifold
open FullChartCenteredAreaMeasure
open FullChartCoreAreaPair RiemannianCenteredAreaIntegration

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

/-- If a physical scalar is supported in the patch core, its standard
localized chart scalar vanishes outside the open unit-cutoff domain. -/
theorem scalar_zero_of_not_mem_domain {v : M → ℝ}
    (hvS : tsupport v ⊆ P.core) {y : CoordinatePlane}
    (hyU : y ∈ upperHalfPlane) (hyD : y ∉ domain e C P) :
    scalar e C P v y = 0 := by
  let z := (T).symm y
  have hzR : z ∈ range I :=
    uncenter_mem_range e P.modelPoint P.modelPoint_mem_frontier hyU
  by_cases hc : P.cutoff z = 0
  · simp only [scalar, z, hc, zero_mul]
  let p := (extChartAt I c).symm z
  by_cases hv : v p = 0
  · simp only [scalar, z, p, hv, mul_zero]
  have hzB : z ∈ P.buffer :=
    P.support_range ⟨subset_tsupport P.cutoff hc, hzR⟩
  have hpS : p ∈ tsupport v := subset_tsupport v hv
  have hpC : p ∈ P.core := hvS hpS
  have hD := reading_mem_domain e C P hpC
  have hzT : z ∈ (extChartAt I c).target := P.buffer_subset_target hzB
  have he : extChartAt I c p = z := by
    exact (extChartAt I c).right_inv hzT
  rw [he] at hD
  exact (hyD ((T).apply_symm_apply y ▸ hD)).elim

/-- On the genuine centered chart target, a core-supported localized scalar
is exactly the original physical scalar read by the inverse chart. -/
theorem scalar_eq_physical_on_planeTarget {v : M → ℝ}
    (hvS : tsupport v ⊆ P.core) {y : CoordinatePlane}
    (hy : y ∈ planeTarget e P.modelPoint c) :
    scalar e C P v y = v (point e P.modelPoint c y) := by
  have hzT := inverse_mem_target e P.modelPoint c hy
  have hpS : (extChartAt I c).symm ((T).symm y) ∈
      (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hzT
  rw [point_eq_inverse e P.modelPoint c hy]
  by_cases hpC : (extChartAt I c).symm ((T).symm y) ∈ P.core
  · have hone := P.cutoff_one_on_core _ hpC
    have he := (extChartAt I c).right_inv hzT
    rw [he] at hone
    change P.cutoff ((T).symm y) *
      v ((extChartAt I c).symm ((T).symm y)) = _
    rw [hone.self_of_nhds]
    simp only [Pi.one_apply, one_mul]
  · have hzero : v ((extChartAt I c).symm ((T).symm y)) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hpC (hvS h))
    change P.cutoff ((T).symm y) *
      v ((extChartAt I c).symm ((T).symm y)) = _
    rw [hzero, mul_zero]

/-- On the support of a core-supported physical test, the localized bulk
is the area density times the intrinsic Laplacian. -/
theorem bulk_mul_scalar_ae
    {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hvS : tsupport v ⊆ P.core) :
    (fun y ↦ (∑ i, ∑ j,
      (A i j y * withinPartial (withinPartial (scalar e C P u) j) i y +
        withinPartial (A i j) i y * withinPartial (scalar e C P u) j y)) *
          scalar e C P v y) =ᵐ[volume.restrict upperHalfPlane]
    (fun y ↦ (RiemannianChartArea.area I b c
          ((extChartAt I c).symm ((T).symm y)) *
        RiemannianSmoothChartFlux.laplacianField I u
          ((extChartAt I c).symm ((T).symm y))) * scalar e C P v y) := by
  have hup : ∀ᵐ y ∂(volume.restrict upperHalfPlane),
      y ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  filter_upwards [hup] with y hyU
  by_cases hyD : y ∈ domain e C P
  · rw [bulk_eq_area_mul_laplacian e C P hu hyD hyU]
  · have hzero := scalar_zero_of_not_mem_domain e C P hvS
      (open_upper_subset hyU) hyD
    rw [hzero, mul_zero, mul_zero]

/-- Integral form of `bulk_mul_scalar_ae`. -/
theorem integral_bulk_mul_scalar_eq_laplacian
    {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hvS : tsupport v ⊆ P.core) :
    (∫ y, (∑ i, ∑ j,
      (A i j y * withinPartial (withinPartial (scalar e C P u) j) i y +
        withinPartial (A i j) i y * withinPartial (scalar e C P u) j y)) *
          scalar e C P v y ∂(volume.restrict upperHalfPlane)) =
    ∫ y, (RiemannianChartArea.area I b c
          ((extChartAt I c).symm ((T).symm y)) *
        RiemannianSmoothChartFlux.laplacianField I u
          ((extChartAt I c).symm ((T).symm y))) * scalar e C P v y
      ∂(volume.restrict upperHalfPlane) :=
  integral_congr_ae (bulk_mul_scalar_ae e C P hu hvS)

/-- The centered area-weighted Laplacian pairing is the literal physical
pairing on the chart source.  Measurability is requested only for that
physical product, exactly as required by Bochner change of variables. -/
theorem integral_laplacian_scalar_eq_physical
    {u v : M → ℝ} (hvS : tsupport v ⊆ P.core) :
    (∫ y, (RiemannianChartArea.area I b c
          ((extChartAt I c).symm ((T).symm y)) *
        RiemannianSmoothChartFlux.laplacianField I u
          ((extChartAt I c).symm ((T).symm y))) * scalar e C P v y
      ∂(volume.restrict upperHalfPlane)) =
    ∫ q, RiemannianSmoothChartFlux.laplacianField I u q * v q
      ∂((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
        (chartAt (EuclideanHalfSpace 2) c).source) := by
  let f : M → ℝ := fun q ↦
    RiemannianSmoothChartFlux.laplacianField I u q * v q
  have hphysical := integral_riemannian_basisHaar e P.modelPoint c f
  let D := planeTarget e P.modelPoint c
  have hDU : D ⊆ upperHalfPlane := planeTarget_subset_upper e C P
  calc
    _ = ∫ y in D, (RiemannianChartArea.area I b c
          ((extChartAt I c).symm ((T).symm y)) *
        RiemannianSmoothChartFlux.laplacianField I u
          ((extChartAt I c).symm ((T).symm y))) * scalar e C P v y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_upperHalfPlane hDU
      intro y hy
      have hyD : y ∉ domain e C P := fun h ↦
        hy.2 (core_upper_mem_target e C P h hy.1)
      rw [scalar_zero_of_not_mem_domain e C P hvS hy.1 hyD, mul_zero]
    _ = ∫ y in D, RiemannianChartArea.area I b c
          (point e P.modelPoint c y) * f (point e P.modelPoint c y) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_planeTarget e P.modelPoint c)]
        with y hy
      rw [scalar_eq_physical_on_planeTarget e C P hvS hy,
        point_eq_inverse e P.modelPoint c hy]
      dsimp only [f]
      ring
    _ = _ := hphysical.symm

/-- Intrinsic Green for an arbitrary smooth physical field and a
core-supported zero-boundary physical test.  Its right-hand side is already
the genuine Riemannian area pairing. -/
theorem green_localized_physical_zeroBoundary
    {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ, ℝ) 2 v)
    (hvzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p →
      v p = 0)
    (hvS : tsupport v ⊆ P.core) :
    (∫ y, ∑ i, ∑ j,
        A i j y * withinPartial (scalar e C P u) j y *
          withinPartial (scalar e C P v) i y
        ∂(volume.restrict upperHalfPlane)) =
      -∫ q, RiemannianSmoothChartFlux.laplacianField I u q * v q
        ∂((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
          (chartAt (EuclideanHalfSpace 2) c).source) := by
  rw [FullChartIntrinsicSmoothGreen.green_localized_zeroBoundary e C P
    hu hv hvzero]
  have hbulk := integral_bulk_mul_scalar_eq_laplacian e C P hu hvS
  have hphysical := integral_laplacian_scalar_eq_physical e C P
    (u := u) (v := v) hvS
  simpa only [Finset.sum_mul] using congrArg Neg.neg (hbulk.trans hphysical)

end SteklovLean.FullChartIntrinsicCoreGreen

/-! Axiom audit. -/

/-- info: 'SteklovLean.FullChartIntrinsicCoreGreen.integral_bulk_mul_scalar_eq_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicCoreGreen.integral_bulk_mul_scalar_eq_laplacian

/-- info: 'SteklovLean.FullChartIntrinsicCoreGreen.integral_laplacian_scalar_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicCoreGreen.integral_laplacian_scalar_eq_physical

/-- info: 'SteklovLean.FullChartIntrinsicCoreGreen.green_localized_physical_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicCoreGreen.green_localized_physical_zeroBoundary
