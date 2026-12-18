module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

/-! Smooth Euclidean charts constructed from the original interior geometry. -/
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SteklovLean.OriginalInteriorSmoothChart
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- Restrict the actual extended chart to the interior of its target.
It is an open Euclidean chart on the original manifold, smooth both ways. -/
theorem exists_chart_with_reading (x : M) (hx : I.IsInteriorPoint x) :
    ∃ e : OpenPartialHomeomorph M E,
      x ∈ e.source ∧ e.source ⊆ I.interior M ∧
      ContMDiffOn I 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target ∧
      e.source = (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' interior (extChartAt I x).target ∧
      e.target = interior (extChartAt I x).target ∧
      (e : M → E) = extChartAt I x ∧
      (e.symm : E → M) = (extChartAt I x).symm := by
  let a := extChartAt I x
  let S := a ⁻¹' interior a.target
  let b := a.restr S
  have ht : b.target = interior a.target := by
    ext y
    constructor
    · intro hy
      have hh := hy.2
      change a (a.symm y) ∈ interior a.target at hh
      rwa [a.right_inv hy.1] at hh
    · intro hy
      refine ⟨interior_subset hy, ?_⟩
      change a (a.symm y) ∈ interior a.target
      rwa [a.right_inv (interior_subset hy)]
  let e : OpenPartialHomeomorph M E := {
    toPartialEquiv := b
    continuousOn_toFun := (continuousOn_extChartAt x).mono inter_subset_left
    continuousOn_invFun := (continuousOn_extChartAt_symm x).mono inter_subset_left
    open_source := isOpen_extChartAt_preimage' x isOpen_interior
    open_target := ht ▸ isOpen_interior }
  refine ⟨e, ⟨mem_extChartAt_source x, ?_⟩, ?_, ?_, ?_, rfl, ht, rfl, rfl⟩
  · exact (I.isInteriorPoint_iff (x := x)).mp hx
  · intro y hy
    have hys : y ∈ (chartAt H x).source := by
      simpa only [extChartAt_source] using (show y ∈ (extChartAt I x).source from hy.1)
    exact (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hys).mpr hy.2
  · apply contMDiffOn_extChartAt.mono
    intro y hy
    simpa only [extChartAt_source] using (show y ∈ (extChartAt I x).source from hy.1)
  · exact (contMDiffOn_extChartAt_symm x).mono inter_subset_left

/-- The smooth-chart interface, retaining compatibility with earlier clients. -/
theorem exists_chart (x : M) (hx : I.IsInteriorPoint x) :
    ∃ e : OpenPartialHomeomorph M E,
      x ∈ e.source ∧ e.source ⊆ I.interior M ∧
      ContMDiffOn I 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target := by
  obtain ⟨e, hx, hs, hf, hi, _⟩ := exists_chart_with_reading I x hx
  exact ⟨e, hx, hs, hf, hi⟩

/-- Retain the exact source, target and maps after a fixed linear coordinate change. -/
theorem exists_chart_in_coordinates_with_reading {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E ≃L[ℝ] F) (x : M) (hx : I.IsInteriorPoint x) :
    ∃ e : OpenPartialHomeomorph M F,
      x ∈ e.source ∧ e.source ⊆ I.interior M ∧
      ContMDiffOn I 𝓘(ℝ,F) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,F) I ∞ e.symm e.target ∧
      e.source = (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' interior (extChartAt I x).target ∧
      e.target = A.symm ⁻¹' interior (extChartAt I x).target ∧
      (e : M → F) = A ∘ extChartAt I x ∧
      (e.symm : F → M) = (extChartAt I x).symm ∘ A.symm := by
  obtain ⟨a,hxa,ha,hf,hi,hs,ht,hforward,hinverse⟩ := exists_chart_with_reading I x hx
  let b := a.trans A.toHomeomorph.toOpenPartialHomeomorph
  have hb : b.source = a.source := by simp [b]
  refine ⟨b,hb ▸ hxa,hb ▸ ha,?_,?_,hb.trans hs,?_,?_,?_⟩
  · change ContMDiffOn I 𝓘(ℝ,F) ∞ (A ∘ a) b.source
    rw [hb]
    exact A.contDiff.contMDiff.comp_contMDiffOn hf
  · change ContMDiffOn 𝓘(ℝ,F) I ∞ (a.symm ∘ A.symm) b.target
    apply hi.comp A.symm.contDiff.contMDiff.contMDiffOn
    intro y hy
    exact hy.2
  · change Set.univ ∩ A.symm ⁻¹' a.target = _
    rw [univ_inter,ht]
  · change A ∘ a = _
    rw [hforward]
  · change a.symm ∘ A.symm = _
    rw [hinverse]

/-- Choose any fixed linear coordinates on the model vector space. -/
theorem exists_chart_in_coordinates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E ≃L[ℝ] F) (x : M) (hx : I.IsInteriorPoint x) :
    ∃ e : OpenPartialHomeomorph M F,
      x ∈ e.source ∧ e.source ⊆ I.interior M ∧
      ContMDiffOn I 𝓘(ℝ,F) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,F) I ∞ e.symm e.target := by
  obtain ⟨e, hx, hs, hf, hi, _⟩ := exists_chart_in_coordinates_with_reading I A x hx
  exact ⟨e, hx, hs, hf, hi⟩

end SteklovLean.OriginalInteriorSmoothChart

/-- info: 'SteklovLean.OriginalInteriorSmoothChart.exists_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalInteriorSmoothChart.exists_chart

/-- info: 'SteklovLean.OriginalInteriorSmoothChart.exists_chart_in_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalInteriorSmoothChart.exists_chart_in_coordinates

/-- info: 'SteklovLean.OriginalInteriorSmoothChart.exists_chart_with_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalInteriorSmoothChart.exists_chart_with_reading

/-- info: 'SteklovLean.OriginalInteriorSmoothChart.exists_chart_in_coordinates_with_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalInteriorSmoothChart.exists_chart_in_coordinates_with_reading
