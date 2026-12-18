module

public import SteklovLean.EnergyLocalL2Restriction
public import SteklovLean.OriginalEnergyLocalL2
public import SteklovLean.CompactEnergyControl
public import SteklovLean.DirichletEnergyDefinite
public import SteklovLean.DirichletEnergyTests
public import SteklovLean.CompactCoverIntegral
public import SteklovLean.BoundaryGlobalEnergyControl
public import SteklovLean.InteriorRectangleNeighborhood
public import Mathlib.Topology.Connected.Clopen
public import SteklovLean.InteriorOpenOverlapEstimate
public import SteklovLean.InteriorPhysicalMeasureOverlap
public import SteklovLean.InteriorRectanglePhysicalIntegral

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.CompatibleEnergyReadings
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The original energy completion has a simultaneous family of actual local
L2 readings on all compacts, compatible under restriction and equal to original
scalars on the dense tests. No compatibility premise is supplied. -/
theorem exists_family (F : C2Immersion (M := M) I)
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∃ T : ∀ K : {K : Set M // IsCompact K},
        DirichletEnergyCompletion.Space I μ →L[ℝ] Lp ℝ 2 (μ.restrict K.val),
      (∀ K (u : DirichletEnergySeminorm.Test I μ), T K (u : DirichletEnergyCompletion.Space I μ) =
        EnergyTestLocalL2.reading I μ K.val K.property u) ∧
      (∀ K L (hKL : K.val ⊆ L.val), (EnergyLocalL2Restriction.restrict μ hKL).comp (T L) = T K) ∧
      ∀ K L w, (T K w : M → ℝ) =ᵐ[μ.restrict (K.val ∩ L.val)] (T L w : M → ℝ) := by
  intro g instMetric instContinuous μ instFinite
  classical
  have H (K : {K : Set M // IsCompact K}) :=
    (OriginalEnergyLocalL2.exists_reading e F K.property (fun k _ ↦ hcomponent k)).exists
  choose T hT using H
  have hR (K L : {K : Set M // IsCompact K}) (hKL : K.val ⊆ L.val) :
      (EnergyLocalL2Restriction.restrict μ hKL).comp (T L) = T K :=
    EnergyLocalL2Restriction.compatible I μ K.property L.property hKL (T K) (T L) (hT K) (hT L)
  exact ⟨T,hT,hR,EnergyLocalL2Restriction.family_overlap I μ T hR⟩

end SteklovLean.CompatibleEnergyReadings

/-- info: 'SteklovLean.CompatibleEnergyReadings.exists_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleEnergyReadings.exists_family
