module

public import SteklovLean.FullChartRobinSmoothLoad
public import SteklovLean.FiniteMeasureSmoothLoadDensity

@[expose] public section

noncomputable section
open Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology BoundedContinuousFunction
namespace SteklovLean.FullChartRobinSmoothLoadDensity
open BoundaryInteriorAtlas FullChartGlobalBoundaryMeasure ImmersionCoordinates
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

omit [MeasurableSpace M] [BorelSpace M] in
/-- Actual globally smooth physical functions are dense among bounded
continuous functions in the uniform norm, including at the boundary. -/
theorem dense_bounded :
    Dense {f : M →ᵇ ℝ | ContMDiff I 𝓘(ℝ, ℝ) ∞ (f : M → ℝ)} := by
  exact FiniteMeasureSmoothLoadDensity.dense_bounded e

/-- The smooth physical load class used in the Robin regularity argument
is dense in the ACTUAL boundary L2 measure. Measure regularity and finiteness
come from the original manifold and boundary measure, with no PDE assumption. -/
theorem dense (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (hb : IsCompact ((I).boundary M)) :
    let ν := boundaryMeasure e C F hb
    Dense {v : Lp ℝ 2 ν | ∃ (ρ : M → ℝ) (hρ : MemLp ρ 2 ν),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ hρ.toLp ρ = v} := by
  intro ν
  let : IsFiniteMeasure ν := (boundaryMeasure_spec e C F hb).1
  exact FiniteMeasureSmoothLoadDensity.dense e ν

end SteklovLean.FullChartRobinSmoothLoadDensity

/-- info: 'SteklovLean.FullChartRobinSmoothLoadDensity.dense_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartRobinSmoothLoadDensity.dense_bounded

/-- info: 'SteklovLean.FullChartRobinSmoothLoadDensity.dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartRobinSmoothLoadDensity.dense
