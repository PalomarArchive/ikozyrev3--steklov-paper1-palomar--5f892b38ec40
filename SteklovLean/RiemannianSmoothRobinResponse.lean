module

public import SteklovLean.ConformalCompactDirichlet
public import SteklovLean.RiemannianSmoothGlobalGreen
public import SteklovLean.RiemannianCoordinateLaplacian
public import SteklovLean.RiemannianSmoothConormal
public import SteklovLean.CompactIntrinsicRobinOperator
public import SteklovLean.RobinEnergyTestBilinear

@[expose] public section

/-! # Classical smooth harmonic fields give the actual weak Robin response

The full physical Green formula is applied to the original C2 energy tests.
Density then identifies the classical field with the existing Riesz solution.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RiemannianSmoothRobinResponse
open BoundaryInteriorAtlas FullChartAffineWeakJet RiemannianGlobalBoundaryMeasure
open RiemannianSmoothGreenBoundary RiemannianCoordinateLaplacian
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  (e : Model2 ≃L[ℝ] Model2)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ Model2
    (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "g₁" => RiemannianSmoothPhysicalGreen.metricC1 e g
local notation "ν" => boundaryMeasure e C g₁ hb
local notation "μ" => FullChartIntrinsicFiniteGreen.intrinsicMeasure e
local notation "normal" => ConformalSmoothNormalTrace.normalDerivativeRaw I e g
local instance : IsFiniteMeasure ν := (boundaryMeasure_spec e C g₁ hb).1

theorem ae_boundary : ∀ᵐ q ∂ν, q ∈ (I).boundary M := by
  rw [← (boundaryMeasure_spec e C g₁ hb).2.1]
  exact ae_restrict_mem hb.measurableSet

/-- Integrability of the actual conormal comes from its proved boundary
smoothness and a constructed smooth extension, not from an assumed L2 bound. -/
theorem normal_memLp {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    MemLp (normal u) 2 ν := by
  obtain ⟨F, hF, heq⟩ := ConformalSmoothBoundaryExtension.exists_smooth_extension e
    (ConformalSmoothNormalTrace.isSmoothBoundaryData_normalDerivativeRaw I e rfl g hu)
  have hLp : MemLp F 2 ν := hF.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace F)
  exact hLp.ae_eq ((ae_boundary e C g hb).mono heq)

/-- The L2 class of the literal original scalar at the physical boundary. -/
def traceValue (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) : Lp ℝ 2 ν :=
  (hu.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)).toLp u

/-- The L2 class of the literal physical outward normal derivative. -/
def normalValue (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) : Lp ℝ 2 ν :=
  (normal_memLp e C g hb hu).toLp (normal u)

theorem traceValue_ae (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    (traceValue e C g hb u hu : M → ℝ) =ᵐ[ν] u := MemLp.coeFn_toLp _

theorem normalValue_ae (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    (normalValue e C g hb u hu : M → ℝ) =ᵐ[ν] normal u := MemLp.coeFn_toLp _

/-- The canonical weak Robin response returns the trace of every actual
smooth harmonic field when loaded by its conormal plus its trace. -/
theorem response_normal_add_trace {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hlap : ∀ q, intrinsicLaplacianOf I g₁ u q = 0) :
    CompactIntrinsicRobin.response e C g₁ hb
      (normalValue e C g hb u hu + traceValue e C g hb u hu) = traceValue e C g hb u hu := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ Model2 (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : IsFiniteMeasureOnCompacts μ :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  let w : RobinEnergySeminorm.Test I μ ν :=
    ⟨u, hu.of_le (by norm_num), HasCompactSupport.of_compactSpace u⟩
  have hbval : RobinEnergyCompletion.boundary I μ ν w = traceValue e C g hb u hu := by
    apply Lp.ext
    exact (RobinEnergyCompletion.boundary_coe_ae I μ ν w).trans
      (traceValue_ae e C g hb u hu).symm
  have hresponse := RobinBoundaryResponse.response_add_conormal_eq_boundary I μ ν
    (normalValue e C g hb u hu) (w : RobinEnergyCompletion.Space I μ ν) ?_
  · rw [hbval] at hresponse
    exact hresponse
  intro v
  have hv := RobinEnergySeminorm.regular I μ ν v
  have hvc := RobinEnergySeminorm.compact I μ ν v
  have hg := RiemannianSmoothGlobalGreen.green e C g hb hu (hv.of_le (by norm_num)) hvc
  have hz (q : M) : RiemannianSmoothChartFlux.laplacianField I u q = 0 :=
    (laplacianField_eq_intrinsicLaplacianOf I g₁ (hu.of_le (by norm_num)) q).trans (hlap q)
  have henergy : (∫ q, inner ℝ (ContGrad.grad I u q)
      (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) q) ∂μ) =
      ∫ q, normal u q * RobinEnergySeminorm.fn I μ ν v q ∂ν := by
    simpa only [hz, zero_mul, integral_zero, sub_zero, normalReading,
      RiemannianBoundaryConormal.globalConormal, ConformalSmoothNormalTrace.normalDerivativeRaw]
      using hg.2.2.2
  have hninner : inner ℝ (normalValue e C g hb u hu) (RobinEnergyCompletion.boundary I μ ν v) =
      ∫ q, normal u q * RobinEnergySeminorm.fn I μ ν v q ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [normalValue_ae e C g hb u hu, RobinEnergyCompletion.boundary_coe_ae I μ ν v]
      with q hn hvq
    simp only [Real.inner_apply, hn, hvq]
  have htinner : inner ℝ (RobinEnergyCompletion.boundary I μ ν w)
      (RobinEnergyCompletion.boundary I μ ν v) =
      ∫ q, u q * RobinEnergySeminorm.fn I μ ν v q ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [RobinEnergyCompletion.boundary_coe_ae I μ ν w,
      RobinEnergyCompletion.boundary_coe_ae I μ ν v] with q hwq hvq
    simp only [Real.inner_apply, hwq, hvq]
    rfl
  rw [RobinEnergyTestBilinear.inner_coe, hninner, htinner]
  exact congrArg (fun t : ℝ ↦ t + ∫ q, u q * RobinEnergySeminorm.fn I μ ν v q ∂ν) henergy

/-- Classical smooth traces belong to the honest range domain of weak DtN. -/
theorem trace_mem_domain {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hlap : ∀ q, intrinsicLaplacianOf I g₁ u q = 0) :
    traceValue e C g hb u hu ∈ (CompactIntrinsicRobinOperator.dtn e C g₁ hb).domain := by
  rw [← response_normal_add_trace e C g hb hu hlap]
  exact CompactIntrinsicRobinOperator.response_mem_domain e C g₁ hb _

/-- On every classical smooth harmonic field the existing weak DtN is
exactly its physical conormal, with no extra Green/regularity premise. -/
theorem dtn_trace {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hlap : ∀ q, intrinsicLaplacianOf I g₁ u q = 0) :
    CompactIntrinsicRobinOperator.dtn e C g₁ hb
      ⟨traceValue e C g hb u hu, trace_mem_domain e C g hb hu hlap⟩ =
        normalValue e C g hb u hu := by
  have hresp := response_normal_add_trace e C g hb hu hlap
  have h := CompactIntrinsicRobinOperator.dtn_response_add_response e C g₁ hb
    (normalValue e C g hb u hu + traceValue e C g hb u hu)
  have heq : CompactResolverOperator.resolverValue (CompactIntrinsicRobin.response e C g₁ hb)
      (normalValue e C g hb u hu + traceValue e C g hb u hu) =
      ⟨traceValue e C g hb u hu, trace_mem_domain e C g hb hu hlap⟩ := Subtype.ext hresp
  rw [heq, hresp] at h
  exact add_right_cancel h

/-- Construct the classical Dirichlet solution and identify its action under
the weak DtN for every coordinate-smooth boundary datum. The PDE solution,
its domain membership and conormal agreement are all conclusions. -/
theorem exists_solution_action [Nonempty M]
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (I).boundary M)
    (f : M → ℝ) (hf : ConformalSmoothBoundaryExtension.IsSmoothBoundaryData e f) :
    ∃ u : M → ℝ, ∃ hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u,
      EqOn u f ((I).boundary M) ∧ (∀ q, intrinsicLaplacianOf I g₁ u q = 0) ∧
      ∃ x : (CompactIntrinsicRobinOperator.dtn e C g₁ hb).domain,
        (x : Lp ℝ 2 ν) = traceValue e C g hb u hu ∧
        ((x : Lp ℝ 2 ν) : M → ℝ) =ᵐ[ν] f ∧
        CompactIntrinsicRobinOperator.dtn e C g₁ hb x = normalValue e C g hb u hu := by
  obtain ⟨u, hu, _huniq⟩ := ConformalCompactDirichlet.existsUnique_solution e g hcomponent f hf
  refine ⟨u, hu.1.1, hu.2, hu.1.2,
    ⟨traceValue e C g hb u hu.1.1, trace_mem_domain e C g hb hu.1.1 hu.1.2⟩, rfl, ?_,
    dtn_trace e C g hb hu.1.1 hu.1.2⟩
  exact (traceValue_ae e C g hb u hu.1.1).trans ((ae_boundary e C g hb).mono hu.2)

end SteklovLean.RiemannianSmoothRobinResponse

/-- info: 'SteklovLean.RiemannianSmoothRobinResponse.normal_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothRobinResponse.normal_memLp

/-- info: 'SteklovLean.RiemannianSmoothRobinResponse.response_normal_add_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothRobinResponse.response_normal_add_trace

/-- info: 'SteklovLean.RiemannianSmoothRobinResponse.trace_mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothRobinResponse.trace_mem_domain

/-- info: 'SteklovLean.RiemannianSmoothRobinResponse.dtn_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothRobinResponse.dtn_trace

/-- info: 'SteklovLean.RiemannianSmoothRobinResponse.exists_solution_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothRobinResponse.exists_solution_action
