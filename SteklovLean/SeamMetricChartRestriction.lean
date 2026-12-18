module

public import SteklovLean.FlatCapFullFermiMetric
public import SteklovLean.ChartLinearCoordinates
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

/-! Fit installed seam charts to the proved metric matching strip. -/
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped ContDiff
namespace SteklovLean.SeamMetricChartRestriction
abbrev Plane := ℝ × ℝ
variable {Z : Type*} [TopologicalSpace Z]

/-- Postcomposing an installed chart with a fixed linear coordinate change
does not remove the original chart from the maximal atlas. -/
theorem changeCoordinates_mem_maximalAtlas [ChartedSpace Plane Z]
    [IsManifold 𝓘(ℝ,Plane) ∞ Z]
    (e : OpenPartialHomeomorph Z Plane) (A : Plane ≃L[ℝ] Plane)
    (he : SteklovLean.ChartLinearCoordinates.changeCoordinates e A ∈ atlas Plane Z) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ Z := by
  let e' := SteklovLean.ChartLinearCoordinates.changeCoordinates e A
  have hemax : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ Z :=
    IsManifold.subset_maximalAtlas (n := ∞) he
  have he'forward := contMDiffOn_of_mem_maximalAtlas hemax
  have he'inverse := contMDiffOn_symm_of_mem_maximalAtlas hemax
  have he'forward' : ContMDiffOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ e' e.source := by
    simpa [e', SteklovLean.ChartLinearCoordinates.changeCoordinates] using he'forward
  have hAcont : ContMDiffOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ (fun y => A.symm y) Set.univ :=
    A.symm.contDiff.contMDiff.contMDiffOn
  have hforwardComp : ContMDiffOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞
      (fun x => A.symm (e' x)) e.source := by
    exact hAcont.comp he'forward'
      (by intro x hx; simp)
  have hforwardEq : ∀ x ∈ e.source, e x = A.symm (e' x) := by
    intro x hx
    simp [e', SteklovLean.ChartLinearCoordinates.changeCoordinates]
  have hforward : ContMDiffOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ e e.source :=
    ContMDiffOn.congr hforwardComp hforwardEq
  have htarget0 : e'.target = A.symm ⁻¹' e.target := by
    simp [e', SteklovLean.ChartLinearCoordinates.changeCoordinates]
  have htargetImage : A.symm ⁻¹' e.target = A '' e.target := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx
      exact ⟨A.symm x, hx, A.apply_symm_apply x⟩
    · rintro ⟨y,hy,hxy⟩
      rw [← hxy]
      simpa using hy
  have htarget : e'.target = A '' e.target := htarget0.trans htargetImage
  have hAmap : MapsTo A e.target e'.target := by
    intro x hx
    rw [htarget]
    exact ⟨x,hx,rfl⟩
  have hinverseComp : ContMDiffOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞
      (fun x => e'.symm (A x)) e.target :=
    he'inverse.comp A.contDiff.contMDiff.contMDiffOn (fun x hx => hAmap hx)
  have hinverseEq : ∀ x ∈ e.target, e.symm x = e'.symm (A x) := by
    intro x hx
    simp [e', SteklovLean.ChartLinearCoordinates.changeCoordinates]
  have hinverse : ContMDiffOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ e.symm e.target :=
    ContMDiffOn.congr hinverseComp hinverseEq
  exact e.mem_maximalAtlas_of_contMDiffOn hforward hinverse

/-- Restricting any maximal-atlas chart to the metric strip stays in the
same maximal atlas. -/
theorem restriction_mem_maximalAtlas_of_max [ChartedSpace Plane Z]
    [IsManifold 𝓘(ℝ,Plane) ∞ Z]
    (e : OpenPartialHomeomorph Plane Z) (ε c : ℝ)
    (he : e.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ Z) :
    (e.restrOpen (FlatCapFullFermiMetric.strip ε c)
      (FlatCapFullFermiMetric.strip_open ε c)).symm ∈
      IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ Z := by
  have hs := contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ,Plane)) he
  have hi := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ,Plane)) he
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact hs.mono (fun _ hz => hz.1)
  · exact hi.mono (fun _ hp => hp.1)

/-- The functions stay identical; only the domains are restricted to the
actual metric strip. The seam center remains an interior chart point. -/
theorem exists_restriction (e : OpenPartialHomeomorph Plane Z) (ε c θ : ℝ)
    (hε : 0 < ε) (hc : 0 < c) (hθ : (0,θ) ∈ e.source) :
    ∃ f : OpenPartialHomeomorph Plane Z,
      (0,θ) ∈ f.source ∧
      f.source = e.source ∩ FlatCapFullFermiMetric.strip ε c ∧
      f.target = e.target ∩ e.symm ⁻¹' FlatCapFullFermiMetric.strip ε c ∧
      (∀ p, f p = e p) ∧ (∀ z, f.symm z = e.symm z) := by
  exact ⟨e.restrOpen (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c),
    ⟨hθ,FlatCapFullFermiMetric.seam_mem_strip hε hc θ⟩,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

/-- Restriction remains in the maximal atlas of the SAME installed smooth
structure, so fitting the metric domain does not change the smooth manifold. -/
theorem restriction_mem_maximalAtlas [ChartedSpace Plane Z] [IsManifold 𝓘(ℝ,Plane) ∞ Z]
    (e : OpenPartialHomeomorph Plane Z) (ε c : ℝ)
    (he : e.symm ∈ atlas Plane Z) :
    (e.restrOpen (FlatCapFullFermiMetric.strip ε c)
      (FlatCapFullFermiMetric.strip_open ε c)).symm ∈
      IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ Z := by
  exact restriction_mem_maximalAtlas_of_max e ε c
    (IsManifold.subset_maximalAtlas (n := ∞) he)
end SteklovLean.SeamMetricChartRestriction

/-- info: 'SteklovLean.SeamMetricChartRestriction.changeCoordinates_mem_maximalAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SeamMetricChartRestriction.changeCoordinates_mem_maximalAtlas

/-- info: 'SteklovLean.SeamMetricChartRestriction.restriction_mem_maximalAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SeamMetricChartRestriction.restriction_mem_maximalAtlas
