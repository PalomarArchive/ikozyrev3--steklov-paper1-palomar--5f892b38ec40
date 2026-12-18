module

public import SteklovLean.ConformalNormalPatchDomain
public import SteklovLean.ConformalPhysicalNormalCompatibility

@[expose] public section

/-! A single source-constructed witness retains the metric, flow, normal chart,
original Fermi map and inverse, and the exact original flow identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalNormalPatchCompatibility
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalExtendedGeodesic
open ConformalPhysicalNormalCoordinates ConformalAngularMetric ConformalRegionMetricReading
open ConformalFermiMixedVariation ConformalNormalBilinearForm
open ConformalReflectedInitialNormal ConformalSmoothBoundaryInitialData FullChartBoundaryParameter
open FullChartAffineWeakJet ConformalSourceMetricExtension ConformalPhysicalBoundaryRectangle
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

open ConformalNormalPatchData ConformalIntrinsicFermiPatch ConformalBoundaryReparameterization
open CompactOneSidedCollar
local notation "∂M" => {p : M // ModelWithCorners.IsBoundaryPoint I p}

open ConformalNormalPatchDomain

/-- Two source-constructed patches have the same intrinsic germ at every
point of their actual open-domain intersection. No compatibility input is supplied. -/
theorem eventuallyEq {z zd : E} {c d : M} (P : Data e z c) (Q : Data e zd d)
    {p : ∂M} (hp : p ∈ domain e P ∩ domain e Q) :
    patch e z c P.F =ᶠ[𝓝 (p,zeroTime)] patch e zd d Q.F := by
  have hP := domain_data e P hp.1
  have hQ := domain_data e Q hp.2
  have hrep := (parameter_represents e z c p.1 P.boundary hP.1 p.property).2.1
  obtain ⟨r,hr,he⟩ := ConformalPhysicalNormalCompatibility.exists_old_side_eq_at
    (α := P.beta) (β := Q.beta) (θ₀ := parameter e z c p.1)
    e P.U P.open_U P.nonempty_U P.g ⟨(0,0),P.zero_U⟩
    Q.U Q.open_U Q.nonempty_U Q.g ⟨(0,0),Q.zero_U⟩
    c d z P.A P.B P.C P.metric P.region P.maps_target P.coeff_A P.coeff_B P.coeff_C
    zd Q.A Q.B Q.C Q.metric Q.region Q.maps_target Q.coeff_A Q.coeff_B Q.coeff_C
    P.boundary Q.boundary P.smooth_beta.continuousOn Q.smooth_beta.continuousOn
    P.initial Q.initial P.ode Q.ode hP.2.1
    (by rw [hrep]; exact hQ.1) P.rho_pos Q.rho_pos hP.2.2.2.1
    (by rw [hrep]; exact hQ.2.2.2.1) P.open_W Q.open_W hP.2.2.2.2
    (by rw [hrep]; exact hQ.2.2.2.2)
  apply patch_eventuallyEq e z zd c d P.boundary hP.1 hr
  intro θ hθ t ht
  rw [P.flow_identity,Q.flow_identity]
  exact (he θ hθ t ht).2

end SteklovLean.ConformalNormalPatchCompatibility

/-- info: 'SteklovLean.ConformalNormalPatchCompatibility.eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalPatchCompatibility.eventuallyEq
