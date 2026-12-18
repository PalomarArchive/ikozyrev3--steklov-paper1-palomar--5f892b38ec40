module

public import SteklovLean.EnergyTestLocalL2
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
namespace SteklovLean.OriginalEnergyLocalL2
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

/-- Original energy completion has a continuous local L2 reading on every
compact in boundary-touching components. The map is constructed from geometric
mass control and agrees with the original scalar on every dense test. -/
theorem exists_reading (F : C2Immersion (M := M) I) {K : Set M} (hK : IsCompact K)
    (hcomponent : ∀ k ∈ K, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∃! L : DirichletEnergyCompletion.Space I μ →L[ℝ] Lp ℝ 2 (μ.restrict K),
      ∀ u : DirichletEnergySeminorm.Test I μ,
        L (u : DirichletEnergyCompletion.Space I μ) = EnergyTestLocalL2.reading I μ K hK u := by
  intro g instMetric instContinuous μ instFinite
  obtain ⟨C,hC,hbound⟩ := CompactEnergyControl.exists_bound e F hK hcomponent
  have hnorm (u : DirichletEnergySeminorm.Test I μ) :
      ‖EnergyTestLocalL2.reading I μ K hK u‖ ≤ Real.sqrt C * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hC.le,EnergyTestLocalL2.norm_sq,
      DirichletEnergySeminorm.norm_sq]
    exact hbound (DirichletEnergySeminorm.fn I μ u)
      (DirichletEnergySeminorm.regular I μ u) (DirichletEnergySeminorm.compact I μ u)
      (show ∀ x ∈ (I).boundary M, DirichletEnergySeminorm.fn I μ u x = 0 from
        (show ↥(DirichletEnergyTests.tests I) from u).property.2.2)
  let T : DirichletEnergySeminorm.Test I μ →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
    (EnergyTestLocalL2.reading I μ K hK).mkContinuous (Real.sqrt C) hnorm
  refine ⟨T.fromCompletion,?_,?_⟩
  · intro u
    exact ContinuousLinearMap.fromCompletion_apply_coe T u
  · intro L hL
    exact (ContinuousLinearMap.fromCompletion_unique T L (fun u ↦ (hL u).symm)).symm

end SteklovLean.OriginalEnergyLocalL2

/-- info: 'SteklovLean.OriginalEnergyLocalL2.exists_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalEnergyLocalL2.exists_reading
