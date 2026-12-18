module

public import SteklovLean.BoundaryChartEnergyTest
public import SteklovLean.RobinEnergySeminorm

@[expose] public section

noncomputable section
open Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinBoundaryChartTest
open ChartPush RobinEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [MeasurableSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ ν : Measure M)

/-- A compact C2 test in the full chart is a physical Robin energy test.
Its values on the model boundary are unrestricted. -/
def test (c : M) (w : E → ℝ)
    (hw : ContDiffOn ℝ 2 w (range I))
    (hc : IsCompact (tsupport w ∩ range I))
    (hs : tsupport w ∩ range I ⊆ (extChartAt I c).target) : Test I μ ν :=
  (show ↥(RobinEnergySeminorm.tests I) from
    ⟨chartPush I c w, BoundaryChartEnergyTest.regular I c hw hc hs,
      (BoundaryChartEnergyTest.support_control I c hc hs).1⟩)

/-- The Robin test reads back to its input on the full chart target,
including the genuine boundary values. -/
theorem reading (c : M) (w : E → ℝ)
    (hw : ContDiffOn ℝ 2 w (range I))
    (hc : IsCompact (tsupport w ∩ range I))
    (hs : tsupport w ∩ range I ⊆ (extChartAt I c).target)
    {y : E} (hy : y ∈ (extChartAt I c).target) :
    fn I μ ν (test I μ ν c w hw hc hs) ((extChartAt I c).symm y) = w y := by
  change chartPush I c w ((extChartAt I c).symm y) = w y
  rw [chartPush_eq_of_mem I c w
    (by simpa only [extChartAt_source] using (extChartAt I c).map_target hy),
    (extChartAt I c).right_inv hy]

/-- The physical differential of the unrestricted test has the literal
within-range coordinate differential, also at boundary points. -/
theorem derivative (c : M) (w : E → ℝ)
    (hw : ContDiffOn ℝ 2 w (range I))
    (hc : IsCompact (tsupport w ∩ range I))
    (hs : tsupport w ∩ range I ⊆ (extChartAt I c).target)
    (b : Module.Basis (Fin 2) ℝ E) (i : Fin 2)
    {y : E} (hy : y ∈ (extChartAt I c).target) :
    ChartDirectionalDerivative.D I b c i (fn I μ ν (test I μ ν c w hw hc hs))
      ((extChartAt I c).symm y) = fderivWithin ℝ w (range I) y (b i) := by
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fn I μ ν (test I μ ν c w hw hc hs))
      ((extChartAt I c).symm y) :=
    ((BoundaryChartEnergyTest.regular I c hw hc hs).mdifferentiable (by norm_num)) _
  rw [ChartDirectionalDerivative.eq_fderivWithin I b c hp hd,
    (extChartAt I c).right_inv hy]
  have he : fn I μ ν (test I μ ν c w hw hc hs) ∘ (extChartAt I c).symm
      =ᶠ[𝓝[range I] y] w := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy] with z hz
    exact reading I μ ν c w hw hc hs hz
  rw [he.fderivWithin_eq_of_mem (extChartAt_target_subset_range c hy)]

end SteklovLean.RobinBoundaryChartTest

/-- info: 'SteklovLean.RobinBoundaryChartTest.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryChartTest.test

/-- info: 'SteklovLean.RobinBoundaryChartTest.reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryChartTest.reading

/-- info: 'SteklovLean.RobinBoundaryChartTest.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryChartTest.derivative
