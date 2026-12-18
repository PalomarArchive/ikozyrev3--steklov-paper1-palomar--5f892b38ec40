module

public import SteklovLean.ChartBridge
public import SteklovLean.ChartDirectionalDerivative
public import SteklovLean.ChartPush
public import SteklovLean.DirichletEnergySeminorm
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

noncomputable section
open Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.EnergyChartTest
open ChartBridge ChartPush ClosableManifold DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]

/-- A compact interior coordinate test vanishes on the physical manifold boundary
when pushed through the actual chart and extended by zero. -/
theorem boundary_zero (c : M) {φ : E → ℝ}
    (hU : tsupport φ ⊆ chartU I c) (p : M) (hp : p ∈ I.boundary M) :
    chartPush I c φ p = 0 := by
  by_cases hs : p ∈ (chartAt H c).source
  · rw [chartPush_eq_of_mem I c φ hs]
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hi : extChartAt I c p ∈ interior (extChartAt I c).target :=
      interior_maximal (chartU_subset_target'' I c) (isOpen_chartU' I c) (hU ht)
    have hip : I.IsInteriorPoint p :=
      (I.isInteriorPoint_iff_of_mem_atlas (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
        (chart_mem_atlas H c) hs).mpr hi
    exact ((I.isInteriorPoint_iff_not_isBoundaryPoint p).mp hip) hp
  · exact chartPush_eq_zero I c φ hs

/-- The actual pushed coordinate test is a member of the original Dirichlet
energy test carrier; no boundary-value premise is needed. -/
def test (μ : Measure M) (c : M) (φ : E → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ chartU I c) :
    Test I μ :=
  (show ↥(DirichletEnergyTests.tests I) from
    ⟨chartPush I c φ, contMDiff_chartPush_of_chartU I c hφ hc hU,
      hasCompactSupport_chartPush_of_chartU I hc hU, boundary_zero I c hU⟩)

/-- Reading the genuine energy test back in its chart recovers the input test. -/
theorem reading (μ : Measure M) (c : M) (φ : E → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ chartU I c)
    {y : E} (hy : y ∈ chartU I c) :
    chartRep I c (fn I μ (test I μ c φ hφ hc hU)) y = φ y :=
  chartRep_chartPush I c φ hy

/-- The derivative of the actual physical energy test is the derivative of the
coordinate input, in the genuine chart axes. -/
theorem derivative (μ : Measure M) (c : M) (φ : E → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ chartU I c)
    (b : Module.Basis (Fin 2) ℝ E) (i : Fin 2) {y : E} (hy : y ∈ chartU I c) :
    ChartDirectionalDerivative.D I b c i (fn I μ (test I μ c φ hφ hc hU))
      ((extChartAt I c).symm y) = fderiv ℝ φ y (b i) := by
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy.1
  change ChartDirectionalDerivative.D I b c i (chartPush I c φ)
    ((extChartAt I c).symm y) = _
  have hs := contMDiff_chartPush_of_chartU I c hφ hc hU
  rw [ChartDirectionalDerivative.eq_fderivWithin I b c hp
    (hs.mdifferentiable (by norm_num) _), (extChartAt I c).right_inv hy.1,
    fderivWithin_of_mem_nhds (range_mem_nhds' I hy)]
  have he : (chartPush I c φ) ∘ (extChartAt I c).symm =ᶠ[𝓝 y] φ := by
    filter_upwards [(isOpen_chartU' I c).mem_nhds hy] with z hz
    change chartPush I c φ ((extChartAt I c).symm z) = φ z
    have hzsrc : (extChartAt I c).symm z ∈ (chartAt H c).source := by
      simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
    rw [chartPush_eq_of_mem I c φ hzsrc, (extChartAt I c).right_inv hz.1]
  rw [he.fderiv_eq]

end SteklovLean.EnergyChartTest

/-- info: 'SteklovLean.EnergyChartTest.boundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyChartTest.boundary_zero

/-- info: 'SteklovLean.EnergyChartTest.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyChartTest.test

/-- info: 'SteklovLean.EnergyChartTest.reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyChartTest.reading

/-- info: 'SteklovLean.EnergyChartTest.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyChartTest.derivative
