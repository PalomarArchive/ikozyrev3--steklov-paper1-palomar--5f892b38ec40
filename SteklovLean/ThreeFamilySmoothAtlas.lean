module

public import SteklovLean.SmoothChartFamilyAssembly
public import SteklovLean.ChartLinearCoordinates

@[expose] public section

/-! Assemble the original, Cartesian-cap and seam chart families on one model. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Manifold
namespace SteklovLean.ThreeFamilySmoothAtlas
open ChartLinearCoordinates
abbrev Plane := ℝ × ℝ
abbrev Cartesian := WithLp 2 Plane
variable {Z O C S : Type*} [TopologicalSpace Z]

/-- Source-disjoint charts have an empty transition domain. -/
theorem contDiffOn_of_disjoint {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : OpenPartialHomeomorph Z E) (b : OpenPartialHomeomorph Z F)
    (h : Disjoint a.source b.source) :
    ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
  intro y hy
  exact False.elim (disjoint_left.mp h (a.mapsTo_symm hy.1) hy.2)

def family (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z Cartesian)
    (seam : S → OpenPartialHomeomorph Plane Z) :
    O ⊕ C ⊕ S → OpenPartialHomeomorph Z Plane
  | .inl o => old o
  | .inr (.inl c) => changeCoordinates (cap c) capCoordinates
  | .inr (.inr s) => (seam s).symm

/-- The six independently verified overlap types imply compatibility of the
whole concrete family, including coordinate normalization of the cap charts. -/
theorem compatible
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z Cartesian)
    (seam : S → OpenPartialHomeomorph Plane Z)
    (hOO : ∀ o p, ContDiffOn ℝ ∞ ((old o).symm.trans (old p)) ((old o).symm.trans (old p)).source)
    (hCC : ∀ c d, ContDiffOn ℝ ∞ ((cap c).symm.trans (cap d)) ((cap c).symm.trans (cap d)).source)
    (hSS : ∀ s t, ContDiffOn ℝ ∞ ((seam s).trans (seam t).symm) ((seam s).trans (seam t).symm).source)
    (hOC : ∀ o c, Disjoint (old o).source (cap c).source)
    (hOS : ∀ o s, ContDiffOn ℝ ∞ ((seam s).trans (old o)) ((seam s).trans (old o)).source ∧
      ContDiffOn ℝ ∞ ((seam s).trans (old o)).symm ((seam s).trans (old o)).target)
    (hCS : ∀ c s, ContDiffOn ℝ ∞ ((seam s).trans (cap c)) ((seam s).trans (cap c)).source ∧
      ContDiffOn ℝ ∞ ((seam s).trans (cap c)).symm ((seam s).trans (cap c)).target) :
    ∀ i j, ContDiffOn ℝ ∞ ((family old cap seam i).symm.trans (family old cap seam j))
      ((family old cap seam i).symm.trans (family old cap seam j)).source := by
  intro i j
  rcases i with o | c | s <;> rcases j with p | d | t
  · exact hOO o p
  · apply contDiffOn_of_disjoint
    simpa only [family,changeCoordinates_source] using hOC o d
  · exact (hOS o t).2
  · apply contDiffOn_of_disjoint
    simpa only [family,changeCoordinates_source] using (hOC p c).symm
  · exact contDiffOn_transition (cap c) (cap d) capCoordinates capCoordinates (hCC c d)
  · have hh := contDiffOn_transition (cap c) (seam t).symm capCoordinates
      (ContinuousLinearEquiv.refl ℝ Plane) (hCS c t).2
    simpa only [changeCoordinates_refl,family] using hh
  · exact hOS p s |>.1
  · have hh := contDiffOn_transition (seam s).symm (cap d)
      (ContinuousLinearEquiv.refl ℝ Plane) capCoordinates (hCS d s).1
    simpa only [changeCoordinates_refl,family] using hh
  · exact hSS s t

/-- Coverage retains exactly the three supplied chart families. -/
theorem covers
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z Cartesian)
    (seam : S → OpenPartialHomeomorph Plane Z)
    (h : ∀ z, (∃ o, z ∈ (old o).source) ∨ (∃ c, z ∈ (cap c).source) ∨
      ∃ s, z ∈ (seam s).target) :
    ∀ z, ∃ j, z ∈ (family old cap seam j).source := by
  intro z
  rcases h z with ⟨o,ho⟩ | ⟨c,hc⟩ | ⟨s,hs⟩
  · exact ⟨.inl o,ho⟩
  · exact ⟨.inr (.inl c),by simpa only [family,changeCoordinates_source] using hc⟩
  · exact ⟨.inr (.inr s),hs⟩
end SteklovLean.ThreeFamilySmoothAtlas

/-- info: 'SteklovLean.ThreeFamilySmoothAtlas.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ThreeFamilySmoothAtlas.compatible
