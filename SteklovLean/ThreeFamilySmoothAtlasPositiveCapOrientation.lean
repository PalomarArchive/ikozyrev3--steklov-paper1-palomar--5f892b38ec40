module

public import SteklovLean.ThreeFamilySmoothAtlas

@[expose] public section

/-! A reflected cap chart can orient the preferred atlas while retaining the
original normalized cap chart as an auxiliary atlas member for metric reads. -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set
open scoped ContDiff Manifold

namespace SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation

open SteklovLean.ChartLinearCoordinates

abbrev Plane := ℝ × ℝ
abbrev Cartesian := WithLp 2 Plane

/-- Reflection in one coordinate reverses the orientation of the normalized
cap charts while preserving their source and target disks. -/
def capReflection : Plane ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.neg ℝ)

variable {Z O C S : Type*} [TopologicalSpace Z]

def baseIndex : O ⊕ C ⊕ C ⊕ S → O ⊕ C ⊕ S
  | .inl o => .inl o
  | .inr (.inl c) => .inr (.inl c)
  | .inr (.inr (.inl c)) => .inr (.inl c)
  | .inr (.inr (.inr s)) => .inr (.inr s)

def coordinateChange : O ⊕ C ⊕ C ⊕ S → Plane ≃L[ℝ] Plane
  | .inl _ => ContinuousLinearEquiv.refl ℝ Plane
  | .inr (.inl _) => capReflection
  | .inr (.inr (.inl _)) => ContinuousLinearEquiv.refl ℝ Plane
  | .inr (.inr (.inr _)) => ContinuousLinearEquiv.refl ℝ Plane

/-- Both cap charts are retained. The first cap family uses the reflected
coordinate; the second keeps the literal Cartesian normalization required by
the transferred cap metric. -/
def family (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z Cartesian)
    (seam : S → OpenPartialHomeomorph Plane Z) :
    O ⊕ C ⊕ C ⊕ S → OpenPartialHomeomorph Z Plane :=
  fun i => changeCoordinates
    (SteklovLean.ThreeFamilySmoothAtlas.family old cap seam (baseIndex i))
    (coordinateChange i)

/-- Compatibility follows from the original three-family atlas after applying
the fixed coordinate change attached to each preferred chart. -/
theorem compatible
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z Cartesian)
    (seam : S → OpenPartialHomeomorph Plane Z)
    (hOO : ∀ o p, ContDiffOn ℝ ∞ ((old o).symm.trans (old p))
      ((old o).symm.trans (old p)).source)
    (hCC : ∀ c d, ContDiffOn ℝ ∞ ((cap c).symm.trans (cap d))
      ((cap c).symm.trans (cap d)).source)
    (hSS : ∀ s t, ContDiffOn ℝ ∞ ((seam s).trans (seam t).symm)
      ((seam s).trans (seam t).symm).source)
    (hOC : ∀ o c, Disjoint (old o).source (cap c).source)
    (hOS : ∀ o s,
      ContDiffOn ℝ ∞ ((seam s).trans (old o)) ((seam s).trans (old o)).source ∧
      ContDiffOn ℝ ∞ ((seam s).trans (old o)).symm ((seam s).trans (old o)).target)
    (hCS : ∀ c s,
      ContDiffOn ℝ ∞ ((seam s).trans (cap c)) ((seam s).trans (cap c)).source ∧
      ContDiffOn ℝ ∞ ((seam s).trans (cap c)).symm ((seam s).trans (cap c)).target) :
    ∀ i j, ContDiffOn ℝ ∞ ((family old cap seam i).symm.trans
      (family old cap seam j)) ((family old cap seam i).symm.trans
        (family old cap seam j)).source := by
  let hbase := SteklovLean.ThreeFamilySmoothAtlas.compatible old cap seam
    hOO hCC hSS hOC hOS hCS
  intro i j
  exact ChartLinearCoordinates.contDiffOn_transition
    (SteklovLean.ThreeFamilySmoothAtlas.family old cap seam (baseIndex i))
    (SteklovLean.ThreeFamilySmoothAtlas.family old cap seam (baseIndex j))
    (coordinateChange i) (coordinateChange j) (hbase (baseIndex i) (baseIndex j))

/-- Coverage chooses the reflected cap chart at every cap point, while the
literal unreflected cap chart remains available in the installed atlas. -/
theorem covers
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z Cartesian)
    (seam : S → OpenPartialHomeomorph Plane Z)
    (h : ∀ z, (∃ o, z ∈ (old o).source) ∨
      (∃ c, z ∈ (cap c).source) ∨ ∃ s, z ∈ (seam s).target) :
    ∀ z, ∃ i, z ∈ (family old cap seam i).source := by
  intro z
  rcases h z with ⟨o,ho⟩ | ⟨c,hc⟩ | ⟨s,hs⟩
  · exact ⟨.inl o, by simpa [family, baseIndex, coordinateChange,
      SteklovLean.ThreeFamilySmoothAtlas.family] using ho⟩
  · exact ⟨.inr (.inl c), by simpa [family, baseIndex, coordinateChange,
      SteklovLean.ThreeFamilySmoothAtlas.family] using hc⟩
  · exact ⟨.inr (.inr (.inr s)), by simpa [family, baseIndex, coordinateChange,
      SteklovLean.ThreeFamilySmoothAtlas.family] using hs⟩

/-- Select a reflected cap chart whenever a cap chart covers the point; away
from cap interiors prefer an old chart, and use seam charts on the remaining
gluing locus. This makes the chart used by `chartAt` orientation-compatible
without removing the literal cap charts needed by metric adapters. -/
noncomputable def selectedIndex
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z Cartesian)
    (seam : S → OpenPartialHomeomorph Plane Z)
    (hCover : ∀ z, (∃ o, z ∈ (old o).source) ∨
      (∃ c, z ∈ (cap c).source) ∨ ∃ s, z ∈ (seam s).target) :
    Z → O ⊕ C ⊕ C ⊕ S := by
  classical
  intro z
  by_cases hcap : ∃ c, z ∈ (cap c).source
  · exact .inr (.inl (Classical.choose hcap))
  · by_cases hold : ∃ o, z ∈ (old o).source
    · exact .inl (Classical.choose hold)
    · let hseam : ∃ s, z ∈ (seam s).target := by
        rcases hCover z with ho | hc | hs
        · exact False.elim (hold ho)
        · exact False.elim (hcap hc)
        · exact hs
      exact .inr (.inr (.inr (Classical.choose hseam)))

theorem selectedIndex_source
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z Cartesian)
    (seam : S → OpenPartialHomeomorph Plane Z)
    (hCover : ∀ z, (∃ o, z ∈ (old o).source) ∨
      (∃ c, z ∈ (cap c).source) ∨ ∃ s, z ∈ (seam s).target) :
    ∀ z, z ∈ (family old cap seam (selectedIndex old cap seam hCover z)).source := by
  classical
  intro z
  unfold selectedIndex
  split_ifs with hcap hold
  · have hc := Classical.choose_spec hcap
    simpa [family, baseIndex, coordinateChange,
      SteklovLean.ThreeFamilySmoothAtlas.family] using hc
  · have ho := Classical.choose_spec hold
    simpa [family, baseIndex, coordinateChange,
      SteklovLean.ThreeFamilySmoothAtlas.family] using ho
  · let hseam : ∃ s, z ∈ (seam s).target := by
      rcases hCover z with ho | hc | hs
      · exact False.elim (hold ho)
      · exact False.elim (hcap hc)
      · exact hs
    have hs := Classical.choose_spec hseam
    simpa [family, baseIndex, coordinateChange,
      SteklovLean.ThreeFamilySmoothAtlas.family] using hs

/-- Install the atlas with the cap-reflected choice made by `selectedIndex`.
The unreflected cap chart remains an atlas member but is never selected by
`chartAt` on the cap source. -/
@[instance_reducible] noncomputable def chartedSpace
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z Cartesian)
    (seam : S → OpenPartialHomeomorph Plane Z)
    (hCover : ∀ z, (∃ o, z ∈ (old o).source) ∨
      (∃ c, z ∈ (cap c).source) ∨ ∃ s, z ∈ (seam s).target) :
    ChartedSpace Plane Z where
  atlas := range (family old cap seam)
  chartAt z := family old cap seam (selectedIndex old cap seam hCover z)
  mem_chart_source z := selectedIndex_source old cap seam hCover z
  chart_mem_atlas z := ⟨selectedIndex old cap seam hCover z,rfl⟩

theorem chartAt_reflected_cap
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z Cartesian)
    (seam : S → OpenPartialHomeomorph Plane Z)
    (hCover : ∀ z, (∃ o, z ∈ (old o).source) ∨
      (∃ c, z ∈ (cap c).source) ∨ ∃ s, z ∈ (seam s).target)
    {z : Z} (hz : ∃ c, z ∈ (cap c).source) :
    ∃ c, (chartedSpace old cap seam hCover).chartAt z =
      family old cap seam (.inr (.inl c)) := by
  classical
  refine ⟨Classical.choose hz, ?_⟩
  change family old cap seam (selectedIndex old cap seam hCover z) = _
  simp [selectedIndex, hz]

theorem isManifold
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z Cartesian)
    (seam : S → OpenPartialHomeomorph Plane Z)
    (hCover : ∀ z, (∃ o, z ∈ (old o).source) ∨
      (∃ c, z ∈ (cap c).source) ∨ ∃ s, z ∈ (seam s).target)
    (hCompat : ∀ i j, ContDiffOn ℝ ∞ ((family old cap seam i).symm.trans
      (family old cap seam j)) ((family old cap seam i).symm.trans
        (family old cap seam j)).source) :
    letI := chartedSpace old cap seam hCover
    IsManifold 𝓘(ℝ,Plane) ∞ Z := by
  letI := chartedSpace old cap seam hCover
  apply isManifold_of_contDiffOn 𝓘(ℝ,Plane) ∞ Z
  rintro a b ⟨i,rfl⟩ ⟨j,rfl⟩
  simpa using hCompat i j

end SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation

section AxiomCheck
/-- info: 'SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.compatible

/-- info: 'SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.covers

/-- info: 'SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.chartedSpace

/-- info: 'SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.isManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.isManifold
end AxiomCheck
