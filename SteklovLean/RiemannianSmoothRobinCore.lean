module

public import SteklovLean.RiemannianSmoothRobinResponse
public import SteklovLean.RiemannianPoissonHarmonicRellichCoreBound
public import SteklovLean.PhysicalSmoothL2
public import SteklovLean.IsometricOperatorCore

@[expose] public section

/-! # The full smooth physical L² subspace is a compact DtN core

The finite localization and plateaus are constructed, and the existing
Rellich/Sobolev core is enlarged to all actual globally smooth representatives.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.RiemannianSmoothRobinCore
open BoundaryInteriorAtlas FullChartAffineWeakJet RiemannianCoordinateLaplacian
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SecondCountableTopology M] [Nonempty M] [CompactSpace M]
  (e : Model2 ≃L[ℝ] Model2)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ Model2
    (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "g₁" => RiemannianSmoothPhysicalGreen.metricC1 e g
local notation "ν" => RiemannianGlobalBoundaryMeasure.boundaryMeasure e C g₁ hb
local notation "S" => CompactIntrinsicRobinOperator.dtn e C g₁ hb

/-- All globally smooth physical boundary representatives belong to the
actual weak domain, by the constructed classical Dirichlet solution. -/
theorem smooth_le_domain
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (I).boundary M) :
    PhysicalSmoothL2.submodule I ν ≤ (S).domain := by
  rintro x ⟨f, hf, hxf⟩
  obtain ⟨u, hu, hboundary, hlap, z, hzx, hzf, hzaction⟩ :=
    RiemannianSmoothRobinResponse.exists_solution_action e C g hb hcomponent f
      (ConformalSmoothBoundaryExtension.isSmoothBoundaryData_of_contMDiff e hf)
  have heq : (z : Lp ℝ 2 ν) = x := Lp.ext (hzf.trans hxf.symm)
  exact heq ▸ z.property

/-- No analytic localization data is an input to this compact smooth core. -/
theorem hasCore_smooth
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (I).boundary M) :
    (S).HasCore (PhysicalSmoothL2.submodule I ν) := by
  obtain ⟨r, P, Q, scale, hcover, hscale, ⟨A⟩⟩ :=
    RiemannianPhysicalSobolevSpace.exists_finite_localization e C g₁ hb 0
  obtain ⟨R⟩ := FullChartBoundaryPartition.exists_plateau Q
  have hcore := RiemannianPoissonHarmonicRellichCoreBound.dtn_hasCore_smoothPhysical
    e g₁ C hb hcomponent inferInstance P Q R (by simp) scale A (by norm_num)
  apply IsometricOperatorCore.mono (S)
    (CompactIntrinsicRobinOperator.dtn_isSelfAdjoint e C g₁ hb hcomponent).isClosed hcore
    ?_ (smooth_le_domain e C g hb hcomponent)
  rintro x ⟨v, hv⟩
  obtain ⟨f, hf, hfv⟩ := v.property
  exact ⟨f, hf, hv ▸ hfv⟩

end SteklovLean.RiemannianSmoothRobinCore

/-- info: 'SteklovLean.RiemannianSmoothRobinCore.hasCore_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothRobinCore.hasCore_smooth
