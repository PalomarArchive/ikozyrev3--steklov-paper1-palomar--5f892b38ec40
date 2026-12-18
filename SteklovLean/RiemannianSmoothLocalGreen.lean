module

public import SteklovLean.RiemannianSmoothGreenLength

@[expose] public section

/-! # Exact metric length integral in smooth local Green

Retain the first weak traces of the genuine one-sided scalar, identify their
signed flux with the actual classical outward derivative, and change to the
same intrinsic length measure used by the physical boundary L2 space.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianSmoothLocalGreen
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport FullChartCoreDomain FullChartIntrinsicCoreDomain
open FullChartIntrinsicC1FluxCoefficients FullChartSmoothBoundaryScalar
open FullChartBoundaryPullbackApprox FullChartPhysicalScalarPullback
open FullChartCoreAreaPair FullChartCenteredAreaMeasure FullChartBoundaryParameter FullChartBoundaryBuffer
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWithinApprox RiemannianSmoothGreenBoundary RiemannianBoundaryLengthMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q))

local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "c" => C.centres P.chartIndex
local notation "z" => P.modelPoint
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
local notation "S" => boundaryParameters e P.modelPoint P.buffer

open RiemannianSmoothGreenLength FullChartIntrinsicPhysicalTestGreen

/-- The actual boundary term is integrable: the identity does not rely on
the total-Bochner convention for nonintegrable functions. -/
theorem boundary_pairing_integrable {u : M → ℝ} (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) 2 u)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiffOn ℝ 1 φ upperHalfPlane)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ domain e C P) :
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 1 E (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  Integrable (fun t ↦ normalReading e u (physicalPoint e z c t) * φ (boundaryPoint t))
    (lengthMeasure e z c g S) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 1 E (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let G := interiorApprox (contDiffOn_scalar e C P hu) (hasCompactSupport_scalar e C P u)
  let H := HalfSpaceBoundaryLimits.toUpperGreenW22Data G
  have hi := (HalfSpaceC1FluxGreen.flux_pairings H
    (contDiffOn_coefficient e C P) hφ hφc).2.2.neg
  have hS : IsCompact S := isCompact_boundaryParameters e z P.compact_buffer
  have hSD : S ⊆ parameterDomain e z c :=
    boundaryParameters_subset_domain e z c P.buffer_subset_target
  have hρ : AEMeasurable (fun t ↦ ENNReal.ofReal (RiemannianBoundaryLength.density e g z c t))
      (volume.restrict S) :=
    (show ContinuousOn (fun t ↦ ENNReal.ofReal (RiemannianBoundaryLength.density e g z c t)) S from
      fun _ ht ↦ (ENNReal.continuous_ofReal.continuousAt.comp
        (RiemannianBoundaryLength.contDiffAt_density e g z c
          P.modelPoint_mem_frontier (hSD ht)).continuousAt).continuousWithinAt).aemeasurable hS.measurableSet
  have hfin : ∀ᵐ t ∂(volume.restrict S),
      ENNReal.ofReal (RiemannianBoundaryLength.density e g z c t) < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  rw [lengthMeasure, integrable_withDensity_iff_integrable_smul₀' hρ hfin]
  apply hi.restrict.congr
  filter_upwards [ae_restrict_of_ae (boundary_flux_ae e C P hu hφD),
    ae_restrict_mem hS.measurableSet] with t hflux ht
  simp only [Pi.neg_apply, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (RiemannianBoundaryLength.density_pos e g z c (hSD ht)).le]
  change -(∑ j, coefficient e C P 0 j (boundaryPoint t) *
      HalfSpaceBoundaryLimits.firstTrace G j t * φ (boundaryPoint t)) = _
  rw [← Finset.sum_mul, ← neg_mul, hflux,
    RiemannianBoundaryFlux.density_eq_gram e g z c (hSD ht)]
  ring

/-- Local physical Green for arbitrary test trace. The bulk pairings use
intrinsic area, and the boundary term uses the original unit outward conormal
and the exact intrinsic length on the genuine chart buffer. -/
theorem physical_green {u f : M → ℝ} (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) 2 u)
    (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) 1 f) (hfS : tsupport f ⊆ P.core) :
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 1 E (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let rm := (Pointwise.riemannianMeasure 𝓙 (halfSpaceBasis e).addHaar b).restrict
    (chartAt (EuclideanHalfSpace 2) c).source
  Integrable (fun q ↦ inner ℝ (ContGrad.grad 𝓙 u q) (ContGrad.grad 𝓙 f q)) rm ∧
    Integrable (fun q ↦ RiemannianSmoothChartFlux.laplacianField 𝓙 u q * f q) rm ∧
    Integrable (fun t ↦ normalReading e u (physicalPoint e z c t) * f (physicalPoint e z c t))
      (lengthMeasure e z c g S) ∧
    (∫ q, inner ℝ (ContGrad.grad 𝓙 u q) (ContGrad.grad 𝓙 f q) ∂rm) =
      (∫ t, normalReading e u (physicalPoint e z c t) * f (physicalPoint e z c t)
        ∂lengthMeasure e z c g S) -
      ∫ q, RiemannianSmoothChartFlux.laplacianField 𝓙 u q * f q ∂rm := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 1 E (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  obtain ⟨φ, hφ, hφc, hφD, hφeq, hφd⟩ := FullChartCorePhysicalTest.exists_test e C P hf hfS
  have hgreen := FullChartIntrinsicSmoothGreen.greenWithin e C P
    (contDiffOn_scalar e C P hu) (hasCompactSupport_scalar e C P u) hφ hφc
  have hboundary := integral_flux_eq_length e C P g hu hφD
  dsimp only at hgreen hboundary
  rw [hboundary] at hgreen
  have henergy := integral_energy_eq_physical e C P hu hfS hφD hφd
  have hbulk := integral_bulk_mul_test_eq_laplacian e C P hu hφD
  have hbulk' := hbulk
  simp only [Finset.sum_mul] at hbulk'
  have hlap := integral_laplacian_test_eq_physical e C P (u := u) hφD hφeq
  rw [henergy, hbulk', hlap] at hgreen
  have hS : IsCompact S := isCompact_boundaryParameters e z P.compact_buffer
  have hSD : S ⊆ parameterDomain e z c :=
    boundaryParameters_subset_domain e z c P.buffer_subset_target
  have hread : (fun t ↦ normalReading e u (physicalPoint e z c t) * φ (boundaryPoint t)) =ᵐ[
      lengthMeasure e z c g S]
      (fun t ↦ normalReading e u (physicalPoint e z c t) * f (physicalPoint e z c t)) := by
    have hmem : ∀ᵐ t ∂lengthMeasure e z c g S, t ∈ S :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hS.measurableSet)
    filter_upwards [hmem] with t ht
    have hy : boundaryPoint t ∈ planeTarget e z c := by
      refine ⟨linePoint e z t, hSD ht, ?_⟩
      rw [linePoint_eq_inverse_affine, Homeomorph.apply_symm_apply]
    rw [hφeq hy]
    congr 1
    change f ((extChartAt 𝓙 c).symm ((T).symm (boundaryPoint t))) =
      f ((extChartAt 𝓙 c).symm (linePoint e z t))
    rw [linePoint_eq_inverse_affine]
  have hip := physical_pairings_integrable e C P hu hfS hφ hφc hφD hφeq hφd
  have hib := boundary_pairing_integrable e C P g hu hφ hφc hφD
  exact ⟨hip.1, hip.2, hib.congr hread, hgreen.trans (congrArg (fun a ↦ a - _) (integral_congr_ae hread))⟩

end SteklovLean.RiemannianSmoothLocalGreen

/-- info: 'SteklovLean.RiemannianSmoothLocalGreen.physical_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothLocalGreen.physical_green
