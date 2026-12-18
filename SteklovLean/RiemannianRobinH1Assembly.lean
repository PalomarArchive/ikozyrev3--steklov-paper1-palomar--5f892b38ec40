module

public import SteklovLean.RiemannianRobinValueLocalization
public import SteklovLean.RiemannianPhysicalSobolevSpace
public import SteklovLean.BoundaryMeasureH1Assembly

@[expose] public section

noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology BigOperators ENNReal
namespace SteklovLean.RiemannianRobinH1Assembly
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryLocalizationSystem FullChartBoundaryNormalizedCoefficient
open RiemannianGlobalBoundaryMeasure RiemannianPhysicalSobolevSpace
open BoundaryCircle BoundaryRealL2 BoundaryLinePeriodization FiniteCircleSobolevSynthesis
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "ν" => boundaryMeasure e C g hb

/-- The actual finite localization reconstructs full physical H1 from the
cutoff weak pairs, with a single geometric constant before all fields. -/
theorem exists_bound {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    {scale : ℝ} (L : Localization e C g hb P Q scale)
    (a : Fin r → CoordinatePlane → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hplateau : ∀ i x, x ∈ tsupport (a i) → (P i).cutoff ((centeredChart e C (P i)).symm x) = 1)
    (hcore : ∀ i q, q ∈ (P i).core →
      a i ((centeredChart e C (P i)) (extChartAt I (C.centres (P i).chartIndex) q)) = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ : BoundaryL2 e C g hb) (d : Fin r → ℝ → ℝ),
      (∀ i, MemLp (d i) 2 volume) →
      (∀ i, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (fun t ↦ a i (boundaryPoint t) *
          (τ : M → ℝ) (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t))
        (d i) 1 univ) →
      ∃ u : L.Space (by norm_num : (0 : ℝ) ≤ 1),
        L.physical (by norm_num) u = τ ∧
        ‖u‖^2 ≤ B * (‖τ‖^2 + ∑ i, ∫ t, (d i t)^2) := by
  classical
  choose A hA hvalue using fun i ↦
    RiemannianRobinValueLocalization.exists_bound e C g hb (P i) (a i) (ha i) (hplateau i)
  exact BoundaryMeasureH1Assembly.exists_bound e C ν P Q L a hcore A hA
    (fun i τ ↦ hvalue i τ τ (.rfl))

end SteklovLean.RiemannianRobinH1Assembly

/-- info: 'SteklovLean.RiemannianRobinH1Assembly.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinH1Assembly.exists_bound
