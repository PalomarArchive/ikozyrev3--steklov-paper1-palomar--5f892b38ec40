module

public import SteklovLean.FullChartCoreGreen
public import SteklovLean.FullChartCoreAreaPair
public import SteklovLean.FullChartCoreBoundaryPair

@[expose] public section

/-! # Local Green against the actual induced area and boundary length
Both volume pairings use the original inverse metric and completed Laplacian
under the proved physical area measure. The boundary term uses the original
conormal under original length. The statement remains local to an actual chart;
no global partition or asymptotic end identity is assumed or asserted.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.FullChartAreaLengthGreen
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartCompactBoundaryCompatibility AffineHaarWeakTransport
open FullChartCoreDomain FullChartBoundaryParameter HalfSpaceW22Extension
open HalfSpaceW22SeamClosure HalfSpaceWithinGreen CompatibleWeakFlux
open ImmersionPullbackMetric ImmersionChartFlux CompatibleInteriorCanonicalReadings
open FullChartCenteredAreaMeasure FullChartCoreAreaPair FullChartBoundaryBuffer
open FullChartBoundaryLengthMeasure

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
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "c" => C.centres P.chartIndex
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
local notation "X" => Domain e μ C F rho δ hE
local notation "pt" => point e P.modelPoint c
local notation "A" => areaMeasure e P.modelPoint c F
local notation "S" => boundaryParameters e P.modelPoint P.buffer
local notation "nu" => conormalLine e μ C F rho δ hE hrho hpos P

/-- Every original completed input has one compatible representative satisfying
local Green for all compact C1-within tests in the old unit domain, with all
three physical pairings integrable. The original area and length measures,
completed Laplacian, weak covector and conormal are the actual old objects. -/
theorem completed_green :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : X,
      let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
      ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
        (u : X) = x ∧
        ∀ φ : CoordinatePlane → ℝ, ContDiffOn ℝ 1 φ upperHalfPlane →
          HasCompactSupport φ → tsupport φ ⊆ domain e C P →
          Integrable (energyDensity e C P F (first I μ b F rho δ hE C c u) φ) A ∧
          Integrable (fun y ↦ lap (pt y) * φ y) A ∧
          Integrable (fun t ↦ nu x t * φ (boundaryPoint t))
            (lengthMeasure e P.modelPoint c F S) ∧
          (∫ y, energyDensity e C P F (first I μ b F rho δ hE C c u) φ y ∂A) =
            (∫ t, nu x t * φ (boundaryPoint t) ∂lengthMeasure e P.modelPoint c F S) -
              ∫ y, lap (pt y) * φ y ∂A := by
  intro g instMetric instContinuous x lap
  obtain ⟨u, hu, H⟩ := FullChartCoreGreen.completed_green e μ C F rho δ hE hrho hpos P x
  refine ⟨u, hu, ?_⟩
  intro φ hφ hφc hφD
  have hi := H φ hφ hφc hφD
  have ha := energy_pair e C P F (first I μ b F rho δ hE C c u) hφD hi.1
  have hb := bulk_pair e C P F (lap : M → ℝ) hφD hi.2.1
  have hc := FullChartCoreBoundaryPair.integrable_pair_eq_length e μ C F rho δ hE hrho hpos
    P x hφ hφc hφD
  refine ⟨ha.1, hb.1, hc.2.1, ?_⟩
  rw [← ha.2, ← hb.2, ← hc.2.2]
  exact hi.2.2.2

end SteklovLean.FullChartAreaLengthGreen

/-- info: 'SteklovLean.FullChartAreaLengthGreen.completed_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartAreaLengthGreen.completed_green
