module

public import Mathlib.Geometry.Manifold.IsManifold.Basic

@[expose] public section

/-! Install a smooth atlas from a concrete compatible covering chart family. -/
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped ContDiff Manifold
namespace SteklovLean.SmoothChartFamilyAssembly
abbrev Plane := ℝ × ℝ
variable {Z J : Type*} [TopologicalSpace Z]
  (chart : J → OpenPartialHomeomorph Z Plane)
  (hcover : ∀ z : Z, ∃ j, z ∈ (chart j).source)

/-- The installed atlas is exactly the supplied family, not arbitrary local charts. -/
def chartedSpace : ChartedSpace Plane Z where
  atlas := range chart
  chartAt z := chart (hcover z).choose
  mem_chart_source z := (hcover z).choose_spec
  chart_mem_atlas z := ⟨(hcover z).choose,rfl⟩

/-- Pairwise smooth coordinate transitions certify the actual installed atlas. -/
theorem isManifold
    (hcompat : ∀ i j, ContDiffOn ℝ ∞ ((chart i).symm.trans (chart j))
      ((chart i).symm.trans (chart j)).source) :
    letI := chartedSpace chart hcover
    IsManifold 𝓘(ℝ,Plane) ∞ Z := by
  letI := chartedSpace chart hcover
  apply isManifold_of_contDiffOn 𝓘(ℝ,Plane) ∞ Z
  rintro a b ⟨i,rfl⟩ ⟨j,rfl⟩
  simpa using hcompat i j

end SteklovLean.SmoothChartFamilyAssembly

/-- info: 'SteklovLean.SmoothChartFamilyAssembly.isManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothChartFamilyAssembly.isManifold
