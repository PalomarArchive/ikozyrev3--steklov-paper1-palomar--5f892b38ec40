module

public import SteklovLean.RiemannianSmoothGreenBoundary

@[expose] public section

/-! # Exact metric length integral in smooth local Green

Retain the first weak traces of the genuine one-sided scalar, identify their
signed flux with the actual classical outward derivative, and change to the
same intrinsic length measure used by the physical boundary L2 space.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianSmoothGreenLength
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

/-- The negative boundary flux of local Green equals the true outward
normal derivative integrated against intrinsic boundary length. -/
theorem integral_flux_eq_length {u : M → ℝ} (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) 2 u)
    {φ : CoordinatePlane → ℝ} (hφD : tsupport φ ⊆ domain e C P) :
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 1 E (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let G := interiorApprox (contDiffOn_scalar e C P hu) (hasCompactSupport_scalar e C P u)
  Eq (-(∫ t, ∑ j, coefficient e C P 0 j (boundaryPoint t) *
      HalfSpaceBoundaryLimits.firstTrace G j t * φ (boundaryPoint t)))
    (∫ t, normalReading e u (physicalPoint e z c t) * φ (boundaryPoint t)
      ∂lengthMeasure e z c g S) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 1 E (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  let G := interiorApprox (contDiffOn_scalar e C P hu) (hasCompactSupport_scalar e C P u)
  have hS : IsCompact S := isCompact_boundaryParameters e z P.compact_buffer
  have hSD : S ⊆ parameterDomain e z c :=
    boundaryParameters_subset_domain e z c P.buffer_subset_target
  have htest_zero (t : ℝ) (ht : t ∉ S) : φ (boundaryPoint t) = 0 := by
    by_contra hn
    have hd := hφD (subset_tsupport φ hn)
    have hU : boundaryPoint t ∈ upperHalfPlane := by simp [upperHalfPlane, boundaryPoint]
    have hb := inverse_mem_buffer e C P hd hU
    apply ht
    change linePoint e z t ∈ P.buffer
    rw [linePoint_eq_inverse_affine]
    exact hb
  have hflux : (fun t ↦ -(∑ j, coefficient e C P 0 j (boundaryPoint t) *
      HalfSpaceBoundaryLimits.firstTrace G j t * φ (boundaryPoint t))) =ᵐ[volume]
      (fun t ↦ RiemannianBoundaryLength.density e g z c t *
        (normalReading e u (physicalPoint e z c t) * φ (boundaryPoint t))) := by
    filter_upwards [boundary_flux_ae e C P hu hφD] with t ht
    rw [← Finset.sum_mul, ← neg_mul, ht]
    by_cases htS : t ∈ S
    · rw [RiemannianBoundaryFlux.density_eq_gram e g z c (hSD htS)]
      ring
    · simp only [htest_zero t htS, mul_zero]
  have hρ : AEMeasurable (fun t ↦ ENNReal.ofReal (RiemannianBoundaryLength.density e g z c t))
      (volume.restrict S) :=
    (show ContinuousOn (fun t ↦ ENNReal.ofReal (RiemannianBoundaryLength.density e g z c t)) S from
      fun _ ht ↦ (ENNReal.continuous_ofReal.continuousAt.comp
        (RiemannianBoundaryLength.contDiffAt_density e g z c
          P.modelPoint_mem_frontier (hSD ht)).continuousAt).continuousWithinAt).aemeasurable hS.measurableSet
  have hfin : ∀ᵐ t ∂(volume.restrict S),
      ENNReal.ofReal (RiemannianBoundaryLength.density e g z c t) < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  rw [← integral_neg, integral_congr_ae hflux]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht ↦ by rw [htest_zero t ht, mul_zero, mul_zero])]
  rw [lengthMeasure, integral_withDensity_eq_integral_toReal_smul₀ hρ hfin]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hS.measurableSet] with t ht
  rw [ENNReal.toReal_ofReal (RiemannianBoundaryLength.density_pos e g z c (hSD ht)).le]
  rfl

end SteklovLean.RiemannianSmoothGreenLength

/-- info: 'SteklovLean.RiemannianSmoothGreenLength.integral_flux_eq_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothGreenLength.integral_flux_eq_length
