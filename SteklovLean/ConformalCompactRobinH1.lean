module

public import SteklovLean.RiemannianSmoothRobinCore
public import SteklovLean.ConformalCompactNormalPairing
public import SteklovLean.ConformalBoundarySobolevPresentation

@[expose] public section

/-! # Compact Robin response with an independent geometric H¹ criterion

The witness is the existing intrinsic response, after exact equality of
boundary measures. Its properties and its action on every smooth harmonic
field are proved from compact geometry, rather than supplied as inputs.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Bundle Manifold Set MeasureTheory Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalCompactRobinH1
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

/-- The compact response has precisely the H¹ domain of any prescribed
geometric Sobolev presentation. No replacement of its patches or weights
is made. The classical action and smooth graph core hold for the same response. -/
theorem exists_response_for_presentation
    (A : ConformalBoundarySobolevPresentation.Presentation I e hI ν)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ I.boundary M) :
    ∃ K : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν,
      IsCompactOperator K ∧ IsSelfAdjoint K ∧ Injective K ∧ DenseRange K ∧
      (∀ x, 0 ≤ inner ℝ (x - K x) (K x)) ∧
      (CompactResolverOperator.shiftedInverse K).HasCore (PhysicalSmoothL2.submodule I ν) ∧
      (∀ x, x ∈ (CompactResolverOperator.shiftedInverse K).domain ↔ A.IsH1 x) ∧
      ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u →
        (∀ q, intrinsicLaplacianOf I (metricOne I g) u q = 0) →
        ∃ x y : Lp ℝ 2 ν,
          (x : M → ℝ) =ᵐ[ν] u ∧
          (y : M → ℝ) =ᵐ[ν] normalDerivativeRaw I e g u ∧ K (y + x) = x := by
  subst I
  rcases A with ⟨C, r, P, Q, scale, A⟩
  simp only [ConformalBoundarySobolevPresentation.Presentation.IsH1,
    ConformalBoundarySobolevPresentation.Presentation.localize,
    ConformalBoundarySobolevPresentation.Presentation.size]
  revert A
  rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C]
  intro A
  have hprops := CompactIntrinsicRobin.properties e C (metricOne _ g) hb
  refine ⟨CompactIntrinsicRobin.response e C (metricOne _ g) hb,
    CompactIntrinsicRobinCompact.isCompact_response e (metricOne _ g) C hb hcomponent,
    hprops.1, hprops.2.2.2.1, hprops.2.2.2.2,
    CompactIntrinsicRobin.sub_response_inner_response_nonnegative e C (metricOne _ g) hb,
    RiemannianSmoothRobinCore.hasCore_smooth e C g hb hcomponent, ?_, ?_⟩
  · obtain ⟨R⟩ := FullChartBoundaryPartition.exists_plateau Q
    intro x
    have hd := RiemannianPoissonHarmonicRellichCoreBound.dtn_domain_eq_physical_h1
      e (metricOne _ g) C hb hcomponent inferInstance P Q R (by simp) scale A
    change x ∈ (CompactIntrinsicRobinOperator.dtn e C (metricOne _ g) hb).domain ↔ _
    rw [hd]
    exact A.mem_range_physical (by norm_num : (0 : ℝ) ≤ 1) x
  ·
    intro u hu hlap
    exact ⟨RiemannianSmoothRobinResponse.traceValue e C g hb u hu,
    RiemannianSmoothRobinResponse.normalValue e C g hb u hu,
    RiemannianSmoothRobinResponse.traceValue_ae e C g hb u hu,
    RiemannianSmoothRobinResponse.normalValue_ae e C g hb u hu,
    RiemannianSmoothRobinResponse.response_normal_add_trace e C g hb hu hlap⟩

/-- One actual compact response works for all classical harmonic fields,
with their literal trace and outward derivative as L² representatives. -/
theorem exists_response_h1
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ I.boundary M) :
    ∃ K : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν,
      IsCompactOperator K ∧ IsSelfAdjoint K ∧ Injective K ∧ DenseRange K ∧
      (∀ x, 0 ≤ inner ℝ (x - K x) (K x)) ∧
      (CompactResolverOperator.shiftedInverse K).HasCore (PhysicalSmoothL2.submodule I ν) ∧
      (∃ A : ConformalBoundarySobolevPresentation.Presentation I e hI ν,
        ∀ x, x ∈ (CompactResolverOperator.shiftedInverse K).domain ↔ A.IsH1 x) ∧
      ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u →
        (∀ q, intrinsicLaplacianOf I (metricOne I g) u q = 0) →
        ∃ x y : Lp ℝ 2 ν,
          (x : M → ℝ) =ᵐ[ν] u ∧
          (y : M → ℝ) =ᵐ[ν] normalDerivativeRaw I e g u ∧ K (y + x) = x := by
  obtain ⟨A⟩ := ConformalBoundarySobolevPresentation.exists_presentation I e hI (metricOne I g) hb
  obtain ⟨K, hc, hs, hi, hd, hpos, hcore, hA, hclass⟩ :=
    exists_response_for_presentation I e hI g hb A hcomponent
  exact ⟨K, hc, hs, hi, hd, hpos, hcore, ⟨A, hA⟩, hclass⟩

end SteklovLean.ConformalCompactRobinH1

/-- info: 'SteklovLean.ConformalCompactRobinH1.exists_response_h1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactRobinH1.exists_response_h1

/-- info: 'SteklovLean.ConformalCompactRobinH1.exists_response_for_presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactRobinH1.exists_response_for_presentation
