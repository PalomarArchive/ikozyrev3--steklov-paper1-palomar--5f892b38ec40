module

public import SteklovLean.RobinEnergyTestLocalL2
public import SteklovLean.RobinCompactEnergyControl
public import SteklovLean.RobinEnergyDefinite
public import SteklovLean.CompactCoverIntegral
public import SteklovLean.InteriorRectangleNeighborhood
public import Mathlib.Topology.Connected.Clopen
public import SteklovLean.InteriorOpenOverlapEstimate
public import SteklovLean.InteriorPhysicalMeasureOverlap
public import SteklovLean.InteriorRectanglePhysicalIntegral

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.OriginalRobinEnergyLocalL2
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
open BoundaryInteriorAtlas
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Original Robin energy completion has a continuous local L2 reading on every
compact in boundary-touching components. The map is constructed from geometric
mass control and agrees with the original scalar on every dense test. -/
theorem exists_reading (F : C2Immersion (M := M) I)
    (A : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M)) {K : Set M} (hK : IsCompact K)
    (hcomponent : ∀ k ∈ K, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let ν := FullChartGlobalBoundaryMeasure.boundaryMeasure e A F hb
    let : IsFiniteMeasure ν := (FullChartGlobalBoundaryMeasure.boundaryMeasure_spec e A F hb).1
    ∃! L : RobinEnergyCompletion.Space I μ ν →L[ℝ] Lp ℝ 2 (μ.restrict K),
      ∀ u : RobinEnergySeminorm.Test I μ ν,
        L (u : RobinEnergyCompletion.Space I μ ν) = RobinEnergyTestLocalL2.reading I μ ν K hK u := by
  intro g instMetric instContinuous μ instFinite ν instBoundaryFinite
  obtain ⟨C,hC,hbound⟩ := RobinCompactEnergyControl.exists_bound e F A hb hK hcomponent
  have hnorm (u : RobinEnergySeminorm.Test I μ ν) :
      ‖RobinEnergyTestLocalL2.reading I μ ν K hK u‖ ≤ Real.sqrt C * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hC.le,RobinEnergyTestLocalL2.norm_sq,
      RobinEnergySeminorm.norm_sq]
    exact hbound (RobinEnergySeminorm.fn I μ ν u)
      (RobinEnergySeminorm.regular I μ ν u) (RobinEnergySeminorm.compact I μ ν u)
  let T : RobinEnergySeminorm.Test I μ ν →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
    (RobinEnergyTestLocalL2.reading I μ ν K hK).mkContinuous (Real.sqrt C) hnorm
  refine ⟨T.fromCompletion,?_,?_⟩
  · intro u
    exact ContinuousLinearMap.fromCompletion_apply_coe T u
  · intro L hL
    exact (ContinuousLinearMap.fromCompletion_unique T L (fun u ↦ (hL u).symm)).symm

end SteklovLean.OriginalRobinEnergyLocalL2

/-- info: 'SteklovLean.OriginalRobinEnergyLocalL2.exists_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalRobinEnergyLocalL2.exists_reading
