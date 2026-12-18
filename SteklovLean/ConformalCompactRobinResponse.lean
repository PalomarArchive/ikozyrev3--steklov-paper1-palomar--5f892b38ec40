module

public import SteklovLean.RiemannianSmoothRobinCore
public import SteklovLean.ConformalCompactNormalPairing

@[expose] public section

/-! # A compact geometric Robin response on the canonical physical measure

The witness is the existing intrinsic response, after exact equality of
boundary measures. Its properties and its action on every smooth harmonic
field are proved from compact geometry, rather than supplied as inputs.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Bundle Manifold Set MeasureTheory Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalCompactRobinResponse
open FullChartAffineWeakJet RiemannianCoordinateLaplacian ConformalSmoothNormalTrace
open ConformalCompactNormalPairing
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SecondCountableTopology M] [Nonempty M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
  (e : Model2 ≃L[ℝ] Model2) (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
  [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ Model2 (fun q : M ↦ TangentSpace I q))
  (hb : IsCompact (I.boundary M))
local notation "ν" => ConformalBoundaryMeasure.measureOf I e hI (metricOne I g) hb

/-- One actual compact response works for all classical harmonic fields,
with their literal trace and outward derivative as L² representatives. -/
theorem exists_response
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ I.boundary M) :
    ∃ K : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν,
      IsCompactOperator K ∧ IsSelfAdjoint K ∧ Injective K ∧ DenseRange K ∧
      (∀ x, 0 ≤ inner ℝ (x - K x) (K x)) ∧
      (CompactResolverOperator.shiftedInverse K).HasCore (PhysicalSmoothL2.submodule I ν) ∧
      ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u →
        (∀ q, intrinsicLaplacianOf I (metricOne I g) u q = 0) →
        ∃ x y : Lp ℝ 2 ν,
          (x : M → ℝ) =ᵐ[ν] u ∧
          (y : M → ℝ) =ᵐ[ν] normalDerivativeRaw I e g u ∧ K (y + x) = x := by
  subst I
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e)
  rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C]
  have hprops := CompactIntrinsicRobin.properties e C (metricOne _ g) hb
  refine ⟨CompactIntrinsicRobin.response e C (metricOne _ g) hb,
    CompactIntrinsicRobinCompact.isCompact_response e (metricOne _ g) C hb hcomponent,
    hprops.1, hprops.2.2.2.1, hprops.2.2.2.2,
    CompactIntrinsicRobin.sub_response_inner_response_nonnegative e C (metricOne _ g) hb,
    RiemannianSmoothRobinCore.hasCore_smooth e C g hb hcomponent, ?_⟩
  intro u hu hlap
  exact ⟨RiemannianSmoothRobinResponse.traceValue e C g hb u hu,
    RiemannianSmoothRobinResponse.normalValue e C g hb u hu,
    RiemannianSmoothRobinResponse.traceValue_ae e C g hb u hu,
    RiemannianSmoothRobinResponse.normalValue_ae e C g hb u hu,
    RiemannianSmoothRobinResponse.response_normal_add_trace e C g hb hu hlap⟩

end SteklovLean.ConformalCompactRobinResponse

/-- info: 'SteklovLean.ConformalCompactRobinResponse.exists_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactRobinResponse.exists_response
