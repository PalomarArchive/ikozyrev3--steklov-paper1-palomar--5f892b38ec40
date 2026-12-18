module

public import SteklovLean.FullChartIntrinsicPhysicalTestGreen
public import SteklovLean.RiemannianBoundaryConormal
public import SteklovLean.RiemannianBoundaryFlux
public import SteklovLean.RiemannianBoundaryLengthMeasure

@[expose] public section

/-! # Classical outward conormal in the smooth intrinsic Green boundary term

The actual one-sided first traces are identified with the derivatives of the
original manifold scalar on the unit-cutoff region, including the boundary.
The negative normal flux is exactly length density times outward derivative.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianSmoothGreenBoundary
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport FullChartCoreDomain FullChartIntrinsicCoreDomain
open FullChartIntrinsicC1FluxCoefficients FullChartSmoothBoundaryScalar
open FullChartBoundaryPullbackApprox FullChartPhysicalScalarPullback
open FullChartCoreAreaPair FullChartCenteredAreaMeasure FullChartBoundaryParameter FullChartBoundaryBuffer
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWithinApprox RiemannianBoundaryConormal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "c" => C.centres P.chartIndex
local notation "z" => P.modelPoint
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)

/-- The cutoff has germ one, so its scalar derivative is the original physical
chart derivative even at a point on the closed half-plane boundary. -/
theorem withinPartial_scalar_eq {u : M → ℝ} (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) 1 u)
    {y : CoordinatePlane} (hy : y ∈ domain e C P) (hyU : y ∈ upperHalfPlane) (j : Fin 2) :
    withinPartial (scalar e C P u) j y =
      ChartDirectionalDerivative.D 𝓙 b c j u ((extChartAt 𝓙 c).symm ((T).symm y)) := by
  have he : scalar e C P u =ᶠ[𝓝 y] FullChartPhysicalScalarPullback.read e z c u := by
    filter_upwards [(isOpen_domain e C P).mem_nhds hy] with w hw
    have hcut := ((mem_domain_iff e C P).mp hw).self_of_nhds
    simp only [scalar, hcut, Pi.one_apply, one_mul, FullChartPhysicalScalarPullback.read]
  change (fderivWithin ℝ (scalar e C P u) upperHalfPlane y) (coordinateAxis j) = _
  rw [he.fderivWithin_eq_of_nhds]
  exact withinPartial_read e z c P.modelPoint_mem_frontier hu
    (core_upper_mem_target e C P hy hyU) hyU j

variable [RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q)]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q)]

local notation "A" => coefficient e C P

/-- The raw global conormal reading, whose values are used only on the boundary. -/
def normalReading (u : M → ℝ) (q : M) : ℝ := mvfderiv 𝓙 u q (globalConormal e q)

/-- The sign and density of Green's normal row are the original intrinsic
outward derivative and actual boundary length density. -/
theorem negative_flux_eq {u : M → ℝ} (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) 1 u)
    {t : ℝ} (ht : boundaryPoint t ∈ domain e C P) :
    -(∑ j, A 0 j (boundaryPoint t) * withinPartial (scalar e C P u) j (boundaryPoint t)) =
      Real.sqrt (chartGram 𝓙 b c (physicalPoint e z c t) 1 1) * normalReading e u (physicalPoint e z c t) := by
  have hU : boundaryPoint t ∈ upperHalfPlane := by simp [upperHalfPlane, boundaryPoint]
  have hparam : t ∈ parameterDomain e z c := by
    change linePoint e z t ∈ (extChartAt 𝓙 c).target
    rw [linePoint_eq_inverse_affine]
    exact P.buffer_subset_target (inverse_mem_buffer e C P ht hU)
  have hpoint : (extChartAt 𝓙 c).symm ((T).symm (boundaryPoint t)) = physicalPoint e z c t := by
    rw [← linePoint_eq_inverse_affine]
    rfl
  have hp := physicalPoint_mem_source e z c hparam
  have hb := physicalPoint_isBoundaryPoint e z c P.modelPoint_mem_frontier hparam
  have hflux := RiemannianChartConormal.flux_eq_conormal 𝓙 b c _ hp
    (mvfderiv 𝓙 u (physicalPoint e z c t)).toLinearMap
  have hderiv (j : Fin 2) : withinPartial (scalar e C P u) j (boundaryPoint t) =
      mvfderiv 𝓙 u (physicalPoint e z c t)
        (chartFrameFib 𝓙 c (physicalPoint e z c t) (b j)) := by
    rw [withinPartial_scalar_eq e C P hu ht hU j, hpoint]
    simp only [ChartDirectionalDerivative.D, ImmersionChartConormal.axis, chartFrameFib,
      chartFrame_eq_symmL 𝓙 hp]
    rfl
  simp_rw [FullChartIntrinsicCoreDomain.coefficient_eq e C P ht, hpoint, hderiv]
  rw [normalReading, globalConormal_eq e c _ hp hb]
  exact hflux

/-- The weak first traces appearing in the proved Green identity give the
same physical normal-density pairing for every core-supported test. -/
theorem boundary_flux_ae {u : M → ℝ} (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) 2 u)
    {φ : CoordinatePlane → ℝ} (hφD : tsupport φ ⊆ domain e C P) :
    let G := interiorApprox (contDiffOn_scalar e C P hu) (hasCompactSupport_scalar e C P u)
    (fun t ↦ -(∑ j, A 0 j (boundaryPoint t) * HalfSpaceBoundaryLimits.firstTrace G j t) *
      φ (boundaryPoint t)) =ᵐ[volume]
    (fun t ↦ Real.sqrt (chartGram 𝓙 b c (physicalPoint e z c t) 1 1) *
      normalReading e u (physicalPoint e z c t) * φ (boundaryPoint t)) := by
  dsimp only
  have hfirst := Filter.eventually_all.mpr (fun j : Fin 2 ↦
    firstTrace_interiorApprox (contDiffOn_scalar e C P hu) (hasCompactSupport_scalar e C P u) j)
  filter_upwards [hfirst] with t ht
  simp_rw [ht]
  by_cases hφ : φ (boundaryPoint t) = 0
  · simp only [hφ, mul_zero]
  · rw [negative_flux_eq e C P (hu.of_le (by norm_num))
      (hφD (subset_tsupport φ hφ))]

end SteklovLean.RiemannianSmoothGreenBoundary

/-- info: 'SteklovLean.RiemannianSmoothGreenBoundary.negative_flux_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothGreenBoundary.negative_flux_eq

/-- info: 'SteklovLean.RiemannianSmoothGreenBoundary.boundary_flux_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothGreenBoundary.boundary_flux_ae
