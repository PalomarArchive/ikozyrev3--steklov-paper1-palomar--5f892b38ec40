module

public import SteklovLean.RiemannianRobinPhysicalH1
public import SteklovLean.BoundaryMeasurePhysicalH1Equivalence

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RiemannianRobinPrescribedH1
open BoundaryInteriorAtlas
open RiemannianGradient RiemannianGlobalBoundaryMeasure FullChartFiniteBoundaryCover
open FullChartBoundaryPartition RiemannianPhysicalSobolevSpace FullChartAffineWeakJet
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- The canonical response lifts boundedly into any prescribed full physical
H1 localization. The previously constructed localization is transferred by
the proved physical equivalence, preserving the exact L2 response. -/
theorem exists_operator
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M)
    {r : ℕ} {P : Fin r → Patch I C} {Q : Partition I C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure
      (M := M) I (b).addHaar b
    let ν := boundaryMeasure e C g hb
    let : IsFiniteMeasure ν := (boundaryMeasure_spec e C g hb).1
    ∃ T : BoundaryL2 e C g hb →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1),
      (A.physical zero_le_one).comp T = RobinBoundaryResponse.response I μ ν := by
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  obtain ⟨n, P', Q', scale', L, B, _hB, _hcover, T, hT, _hbound⟩ :=
    RiemannianRobinPhysicalH1.exists_uniform_operator e g C hb hcomponent
  obtain ⟨U, hU⟩ := BoundaryMeasurePhysicalSobolevOverlap.exists_one_equivalence A L
  refine ⟨U.toContinuousLinearMap.comp T, ?_⟩
  apply ContinuousLinearMap.ext
  intro ρ
  exact (hU (T ρ)).trans (DFunLike.congr_fun hT ρ)

end SteklovLean.RiemannianRobinPrescribedH1

/-- info: 'SteklovLean.RiemannianRobinPrescribedH1.exists_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinPrescribedH1.exists_operator
