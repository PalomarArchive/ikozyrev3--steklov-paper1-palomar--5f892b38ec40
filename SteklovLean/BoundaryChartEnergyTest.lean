module

public import SteklovLean.EnergyChartTest
public import SteklovLean.BoundaryInteriorAtlas

@[expose] public section

noncomputable section
open Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.BoundaryChartEnergyTest
open ChartPush DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- A full-chart push only uses the support inside the model range. Its physical
support is compact even when this support meets the model boundary. -/
theorem support_control (c : M) {w : E → ℝ}
    (hc : IsCompact (tsupport w ∩ range I))
    (hs : tsupport w ∩ range I ⊆ (extChartAt I c).target) :
    HasCompactSupport (chartPush I c w) ∧
      tsupport (chartPush I c w) ⊆ (chartAt H c).source := by
  let K := (extChartAt I c).symm '' (tsupport w ∩ range I)
  have hK : IsCompact K := hc.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hs)
  have hKs : K ⊆ (chartAt H c).source := by
    rintro _ ⟨y, hy, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hs hy)
  have hsub : support (chartPush I c w) ⊆ K := by
    intro p hp
    by_cases hps : p ∈ (chartAt H c).source
    · have hpe : p ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hps
      refine ⟨extChartAt I c p, ⟨?_, extChartAt_target_subset_range c ((extChartAt I c).map_source hpe)⟩,
        (extChartAt I c).left_inv hpe⟩
      apply subset_tsupport
      simpa only [mem_support, chartPush_eq_of_mem I c w hps] using hp
    · exact (hp (chartPush_eq_zero I c w hps)).elim
  have ht : tsupport (chartPush I c w) ⊆ K := closure_minimal hsub hK.isClosed
  exact ⟨hK.of_isClosed_subset isClosed_closure ht, ht.trans hKs⟩

/-- Regularity only within the closed model range suffices for the full-chart push. -/
theorem regular (c : M) {w : E → ℝ}
    (hw : ContDiffOn ℝ 2 w (range I))
    (hc : IsCompact (tsupport w ∩ range I))
    (hs : tsupport w ∩ range I ⊆ (extChartAt I c).target) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (chartPush I c w) := by
  intro p
  by_cases hp : p ∈ (chartAt H c).source
  · have he : chartPush I c w =ᶠ[𝓝 p] (w ∘ extChartAt I c) := by
      filter_upwards [(chartAt H c).open_source.mem_nhds hp] with y hy
      exact chartPush_eq_of_mem I c w hy
    have hr : extChartAt I c p ∈ range I := by
      exact ⟨chartAt H c p, rfl⟩
    have hd := (hw _ hr).comp_contMDiffWithinAt
      (contMDiffAt_extChartAt' (I := I) hp).contMDiffWithinAt
      (s := univ) (fun y _ ↦ ⟨chartAt H c y, rfl⟩)
    exact (contMDiffWithinAt_univ.mp hd).congr_of_eventuallyEq he
  · have hn : p ∉ tsupport (chartPush I c w) := fun h ↦ hp ((support_control I c hc hs).2 h)
    exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

/-- Coordinate zero Dirichlet values become actual physical boundary values. -/
theorem boundary_zero (c : M) {w : E → ℝ}
    (h0 : ∀ y ∈ frontier (range I), w y = 0) (p : M) (hp : p ∈ I.boundary M) :
    chartPush I c w p = 0 := by
  by_cases hs : p ∈ (chartAt H c).source
  · rw [chartPush_eq_of_mem I c w hs]
    apply h0
    apply BoundaryInteriorAtlas.chart_boundary_image_subset I c
    exact ⟨p, ⟨hp, by simpa only [extChartAt_source] using hs⟩, rfl⟩
  · exact chartPush_eq_zero I c w hs

/-- A C2-within-range zero-Dirichlet coordinate test is an original energy test.
Only its actual range support must fit in the chart, including boundary points. -/
def test [MeasurableSpace M] (μ : Measure M) (c : M) (w : E → ℝ)
    (hw : ContDiffOn ℝ 2 w (range I))
    (hc : IsCompact (tsupport w ∩ range I))
    (hs : tsupport w ∩ range I ⊆ (extChartAt I c).target)
    (h0 : ∀ y ∈ frontier (range I), w y = 0) : Test I μ :=
  (show ↥(DirichletEnergyTests.tests I) from
    ⟨chartPush I c w, regular I c hw hc hs, (support_control I c hc hs).1,
      boundary_zero I c h0⟩)

/-- The lift reads back to the literal input on the full target, including boundary. -/
theorem reading [MeasurableSpace M] (μ : Measure M) (c : M) (w : E → ℝ)
    (hw : ContDiffOn ℝ 2 w (range I))
    (hc : IsCompact (tsupport w ∩ range I))
    (hs : tsupport w ∩ range I ⊆ (extChartAt I c).target)
    (h0 : ∀ y ∈ frontier (range I), w y = 0) {y : E} (hy : y ∈ (extChartAt I c).target) :
    fn I μ (test I μ c w hw hc hs h0) ((extChartAt I c).symm y) = w y := by
  change chartPush I c w ((extChartAt I c).symm y) = w y
  rw [chartPush_eq_of_mem I c w (by simpa only [extChartAt_source] using (extChartAt I c).map_target hy),
    (extChartAt I c).right_inv hy]

/-- The actual manifold differential of the lifted test reads as its within
coordinate differential throughout the full target, including boundary points. -/
theorem derivative [MeasurableSpace M] (μ : Measure M) (c : M) (w : E → ℝ)
    (hw : ContDiffOn ℝ 2 w (range I))
    (hc : IsCompact (tsupport w ∩ range I))
    (hs : tsupport w ∩ range I ⊆ (extChartAt I c).target)
    (h0 : ∀ y ∈ frontier (range I), w y = 0)
    (b : Module.Basis (Fin 2) ℝ E) (i : Fin 2) {y : E} (hy : y ∈ (extChartAt I c).target) :
    ChartDirectionalDerivative.D I b c i (fn I μ (test I μ c w hw hc hs h0))
      ((extChartAt I c).symm y) = fderivWithin ℝ w (range I) y (b i) := by
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fn I μ (test I μ c w hw hc hs h0))
      ((extChartAt I c).symm y) :=
    ((regular I c hw hc hs).mdifferentiable (by norm_num)) _
  rw [ChartDirectionalDerivative.eq_fderivWithin I b c hp hd,
    (extChartAt I c).right_inv hy]
  have he : (fn I μ (test I μ c w hw hc hs h0)) ∘ (extChartAt I c).symm
      =ᶠ[𝓝[range I] y] w := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy] with z hz
    exact reading I μ c w hw hc hs h0 hz
  rw [he.fderivWithin_eq_of_mem (extChartAt_target_subset_range c hy)]

end SteklovLean.BoundaryChartEnergyTest

/-- info: 'SteklovLean.BoundaryChartEnergyTest.support_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartEnergyTest.support_control

/-- info: 'SteklovLean.BoundaryChartEnergyTest.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartEnergyTest.regular

/-- info: 'SteklovLean.BoundaryChartEnergyTest.boundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartEnergyTest.boundary_zero

/-- info: 'SteklovLean.BoundaryChartEnergyTest.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartEnergyTest.test

/-- info: 'SteklovLean.BoundaryChartEnergyTest.reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartEnergyTest.reading

/-- info: 'SteklovLean.BoundaryChartEnergyTest.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartEnergyTest.derivative
