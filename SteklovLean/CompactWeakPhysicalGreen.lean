module

public import SteklovLean.CompactPhysicalGreen
public import SteklovLean.WeakSupportedVolume
public import SteklovLean.WeakPhysicalBoundaryLimit
public import SteklovLean.CompatibleWeakTraceW12Global

@[expose] public section

/-! # Physical Green for every compactly supported full weak first-order test

All volume and boundary limits are derived from the original smooth
approximation, weak fields and compatible physical traces. Geometry chooses
the operators and one compatible second-order representative before all tests.
The original asymptotic q/omega identity and end exhaustion remain separate.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.CompactWeakPhysicalGreen
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartCompactBoundaryCompatibility
open AffineHaarWeakTransport ImmersionPullbackMetric FullChartGlobalBoundaryMeasure
open WeakW12Carrier WeakW12Classical WeakCovectorPairing

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "X" => Domain e μ C F rho δ hE
local notation "ν" => boundaryMeasure e C F hboundary
local notation "κ" => ENNReal.toReal (haarFactor μ volume (coordinateFrame e))

set_option maxHeartbeats 800000 in
/-- On the original full second-order space, geometry constructs the old
operators and a compatible weak first-order trace. One original representative
works for every compactly supported weak first-order test, with all physical
integrabilities and the exact Haar factor proved. -/
theorem exists_operators_green :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
      (T : WeakW12.Space I μ b rho δ →L[ℝ] BoundaryL2 e C F hboundary),
      FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N ∧
      WeakW12TraceCompatibility.Reads e μ C F hrho hpos hboundary T ∧
      IsCompactOperator T ∧
      V = T.comp (CompatibleWeakToW12.toWeak I μ b C F rho δ hE hrho hpos) ∧
      ∀ x : X,
        let rm := Pointwise.riemannianMeasure I μ b
        let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
          CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
        ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
          (u : X) = x ∧
          ∀ v : Carrier I μ b rho δ, ∀ S : Set M, IsCompact S →
            (∀ p, p ∉ S → (raw I μ b v).1 p = 0) →
            Integrable (fun p ↦ pair I p ((InvariantWeakW22T.raw I μ b u.1).gradient p)
              ((raw I μ b v).2 p)) rm ∧
            Integrable (fun p ↦ lap p * (raw I μ b v).1 p) rm ∧
            Integrable (fun p ↦ (N x : M → ℝ) p * (T (SeparationQuotient.mk v) : M → ℝ) p) (ν) ∧
            (∫ p, pair I p ((InvariantWeakW22T.raw I μ b u.1).gradient p)
              ((raw I μ b v).2 p) ∂rm) =
              κ * (∫ p, (N x : M → ℝ) p * (T (SeparationQuotient.mk v) : M → ℝ) p ∂ν) -
                ∫ p, lap p * (raw I μ b v).1 p ∂rm := by
  intro g instMetric instContinuous
  obtain ⟨V, N, hVN, hgreen⟩ :=
    CompactPhysicalGreen.exists_operators_green e μ C F rho δ hE hrho hpos hboundary
  obtain ⟨T, ⟨hTc, hT⟩, _⟩ :=
    WeakW12TraceCompatibility.exists_unique_compact_trace e μ C F hrho hpos hboundary (δ := δ)
  have hcompat := CompatibleWeakTraceW12Global.value_eq_weak_trace
    e μ C F rho δ hE hrho hpos hboundary V N hVN T hT
  have hclass : WeakW12ClassicalTrace.ClassicalReading e μ C F hboundary T := by
    intro s hs
    exact WeakW12TraceCompatibility.classical_of_reads e μ C F hrho hpos hboundary T hT
      (toWeakRaw I μ b s) (MS.C1dT.fn I μ b rho δ s) (Eventually.of_forall fun _ ↦ rfl) hs
  refine ⟨V, N, T, hVN, hT, hTc, hcompat, ?_⟩
  intro x rm lap
  obtain ⟨u, hu, hGu⟩ := hgreen x
  refine ⟨u, hu, ?_⟩
  intro v S hS hv
  obtain ⟨K, hK, hvK, hgvK, s, hs, hlim⟩ :=
    WeakCompactSupport.exists_supported_approx e μ hrho hpos v hS hv
  let U := CompatibleWeakToW12.rawToWeak I μ b C F rho δ hE hrho hpos u
  have hvol := WeakSupportedVolume.integrable_and_limits e μ hrho hpos (2 * (δ + 2))
    (lap : M → ℝ) (Lp.memLp lap) U v hK hvK hgvK s (fun n ↦ (hs n).2) hlim
  have hbdy := WeakPhysicalBoundaryLimit.integrable_and_limit e μ C F hboundary T hclass
    (N x) v s (fun n ↦ (hs n).1.of_le (by simp)) hlim
  refine ⟨hvol.1, hvol.2.1, hbdy.1, ?_⟩
  have heq (n : ℕ) :
      (∫ p, pair I p ((raw I μ b U).2 p) ((raw I μ b (toWeakRaw I μ b (s n))).2 p) ∂rm) =
      κ * (∫ p, (N x : M → ℝ) p * MS.C1dT.fn I μ b rho δ (s n) p ∂ν) -
        ∫ p, lap p * MS.C1dT.fn I μ b rho δ (s n) p ∂rm := by
    have hc : HasCompactSupport (MS.C1dT.fn I μ b rho δ (s n)) :=
      hK.of_isClosed_subset (isClosed_tsupport _) (hs n).2
    exact (hGu (MS.C1dT.fn I μ b rho δ (s n)) ((hs n).1.of_le (by simp)) hc).2.2.2
  have hr := (hbdy.2.const_mul κ).sub hvol.2.2.2
  exact tendsto_nhds_unique (hvol.2.2.1.congr heq) hr

end SteklovLean.CompactWeakPhysicalGreen

/-- info: 'SteklovLean.CompactWeakPhysicalGreen.exists_operators_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeakPhysicalGreen.exists_operators_green
