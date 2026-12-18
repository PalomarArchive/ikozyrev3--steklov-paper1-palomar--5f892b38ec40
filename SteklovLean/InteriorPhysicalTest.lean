module

public import SteklovLean.ChartBridge
public import SteklovLean.BoundaryInteriorAtlas
public import SteklovLean.ChartDirectionalDerivative

@[expose] public section

/-! # Actual compact physical tests in an interior chart
The original chartRep is a globally C1 compact Euclidean test when the physical
support lies in the chart source and the manifold interior. Both its values
and derivatives are the original physical readings; no coordinate test is input.
-/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.InteriorPhysicalTest
open ClosableManifold ChartBridge BoundaryInteriorAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (c : M) {f : M → ℝ}

/-- Compact physical support constructs all admissibility properties of the
old Euclidean chart reading. The compact coordinate support is its actual image. -/
theorem admissible (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ (extChartAt I c).source ∩ I.interior M) :
    ContDiff ℝ 1 (chartRep I c f) ∧ HasCompactSupport (chartRep I c f) ∧
      tsupport (chartRep I c f) ⊆ chartU I c := by
  let K : Set E := extChartAt I c '' tsupport f
  have hK : IsCompact K := hfc.image_of_continuousOn
    ((continuousOn_extChartAt c).mono (hfs.trans inter_subset_left))
  have hKU : K ⊆ chartU I c := by
    rintro _ ⟨p, hp, rfl⟩
    exact (mem_chartU_iff_isInteriorPoint I c p (hfs hp).1).mpr (hfs hp).2
  have hsupp : ∀ p, p ∉ (extChartAt I c).symm '' K → f p = 0 := by
    intro p hp
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact hp ⟨extChartAt I c p, ⟨p, hs, rfl⟩, (extChartAt I c).left_inv (hfs hs).1⟩
  exact ⟨contDiff_chartRep_of_compactSupport I c hK hKU hf hsupp,
    hasCompactSupport_chartRep I c hK hKU hsupp,
    (tsupport_chartRep_subset I c hK hKU hsupp).trans hKU⟩

/-- The zero extension still reads the physical function on the full target,
including boundary points, since the physical support lies in the interior. -/
theorem read_eq_on_target
    (hfs : tsupport f ⊆ (extChartAt I c).source ∩ I.interior M) :
    EqOn (chartRep I c f) (f ∘ (extChartAt I c).symm) (extChartAt I c).target := by
  intro y hy
  by_cases hU : y ∈ chartU I c
  · exact chartRep_eq_of_mem' I c f hU
  · rw [chartRep_eq_zero_of_notMem I c f hU]
    apply Eq.symm
    change f ((extChartAt I c).symm y) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have h := (mem_chartU_iff_isInteriorPoint I c _ (hfs hs).1).mpr (hfs hs).2
    rw [(extChartAt I c).right_inv hy] at h
    exact hU h

/-- On the actual interior domain the Euclidean derivative is the original
manifold directional derivative in the same chart basis. -/
theorem derivative_eq (b : Module.Basis (Fin 2) ℝ E)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) {y : E} (hy : y ∈ chartU I c) (i : Fin 2) :
    fderiv ℝ (chartRep I c f) y (b i) =
      ChartDirectionalDerivative.D I b c i f ((extChartAt I c).symm y) := by
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy.1
  rw [ChartDirectionalDerivative.eq_fderivWithin I b c hp
    (hf.mdifferentiable one_ne_zero _), (extChartAt I c).right_inv hy.1,
    fderivWithin_of_mem_nhds (range_mem_nhds' I hy),
    (chartRep_eventuallyEq' I c f hy).fderiv_eq]

end SteklovLean.InteriorPhysicalTest

/-- info: 'SteklovLean.InteriorPhysicalTest.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorPhysicalTest.admissible

/-- info: 'SteklovLean.InteriorPhysicalTest.read_eq_on_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorPhysicalTest.read_eq_on_target

/-- info: 'SteklovLean.InteriorPhysicalTest.derivative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorPhysicalTest.derivative_eq
