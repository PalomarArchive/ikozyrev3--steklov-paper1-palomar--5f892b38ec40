module

public import SteklovLean.SeamChartInverseDomain
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-! A fitted source seam chart can be restricted to a connected rectangle
around its boundary center without losing the old-side inverse control. This
is the local chart domain needed to propagate the article's one-sided
orientation sign across an actual seam/old overlap. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace SteklovLean.HuberH3ConnectedFittedSeamChart

open SteklovLean.SeamChartInverseDomain

abbrev Plane := ℝ × ℝ

private theorem preconnected_rectangle_old_side {a b c d : ℝ}
    (hab : a < 0 ∧ 0 < b) :
    IsPreconnected
      ((Ioo a b ×ˢ Ioo c d) ∩ (Iic (0 : ℝ) ×ˢ (univ : Set ℝ))) := by
  have hshape :
      (Ioo a b ×ˢ Ioo c d) ∩ (Iic (0 : ℝ) ×ˢ (univ : Set ℝ)) =
        Ioc a 0 ×ˢ Ioo c d := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_prod, mem_Ioo, mem_Iic,
      mem_Ioc, Set.mem_univ]
    constructor
    · rintro ⟨⟨⟨haq₁,hbq₁⟩,hq₂⟩,⟨hq₁,_⟩⟩
      exact ⟨⟨haq₁, hq₁⟩, hq₂⟩
    · rintro ⟨⟨haq₁,hq₁⟩,hq₂⟩
      exact ⟨⟨⟨haq₁, by linarith [hq₁,hab.2]⟩, hq₂⟩, ⟨hq₁, trivial⟩⟩
  rw [hshape]
  exact isPreconnected_Ioc.prod isPreconnected_Ioo

private theorem uniqueDiff_rectangle_old_side {a b c d : ℝ}
    (hab : a < 0 ∧ 0 < b) :
    UniqueDiffOn ℝ
      ((Ioo a b ×ˢ Ioo c d) ∩ (Iic (0 : ℝ) ×ˢ (univ : Set ℝ))) := by
  have hshape :
      (Ioo a b ×ˢ Ioo c d) ∩ (Iic (0 : ℝ) ×ˢ (univ : Set ℝ)) =
        Ioc a 0 ×ˢ Ioo c d := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_prod, mem_Ioo, mem_Iic,
      mem_Ioc, Set.mem_univ]
    constructor
    · rintro ⟨⟨⟨haq,hbq⟩,hcq⟩,⟨hq,_⟩⟩
      exact ⟨⟨haq,hq⟩,hcq⟩
    · rintro ⟨⟨haq,hq⟩,hcq⟩
      exact ⟨⟨⟨haq,by linarith [hq,hab.2]⟩,hcq⟩,⟨hq,trivial⟩⟩
  rw [hshape]
  exact (uniqueDiffOn_Ioc a 0).prod (uniqueDiffOn_Ioo c d)

/-- Shrink a fitted seam chart to a connected rectangle around its boundary
center, retaining the fitted old-side image. -/
theorem exists_fitted_preconnected_chart {Z : Type*} [TopologicalSpace Z]
    (e : OpenPartialHomeomorph Plane Z) (s k ρ δ : ℝ)
    (hs : (0,s) ∈ e.source) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ f : OpenPartialHomeomorph Plane Z,
      (0,s) ∈ f.source ∧ f.source ⊆ e.source ∧
      (∀ q, q ∈ f.source → f q = e q) ∧
      (∀ z, f.symm z = e.symm z) ∧
      (∀ q, q ∈ f.source → q.1 ≤ 0 →
        q ∈ Ioc (-ρ) 0 ×ˢ (univ : Set ℝ) ∧
        (q.1,k*q.2) ∈ Ioc (-δ) 0 ×ˢ Ioo (k*s-δ) (k*s+δ)) ∧
      IsPreconnected f.source ∧
      IsPreconnected (f.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))) ∧
      UniqueDiffOn ℝ (f.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))) := by
  obtain ⟨f₀,hcenter,hsub,hforward,hinverse,hfit⟩ :=
    SeamChartInverseDomain.exists_fitted_chart e s k ρ δ hs hρ hδ
  have hnhds : f₀.source ∈ 𝓝 ((0,s) : Plane) :=
    f₀.open_source.mem_nhds hcenter
  obtain ⟨U,hU,V,hV,hUV⟩ := (mem_nhds_prod_iff.mp hnhds)
  obtain ⟨a,b,hab,hIa⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨c,d,hcd,hIc⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  let B : Set Plane := Ioo a b ×ˢ Ioo c d
  have hBsub : B ⊆ f₀.source := by
    intro q hq
    exact hUV ⟨hIa hq.1,hIc hq.2⟩
  let f := f₀.restrOpen B (isOpen_Ioo.prod isOpen_Ioo)
  have hsource : f.source = B := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact Set.inter_eq_right.mpr hBsub
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsource]
    exact ⟨hab,hcd⟩
  · rw [hsource]
    exact hBsub.trans hsub
  · intro q hq
    calc
      f q = f₀ q := by
        exact congrFun (OpenPartialHomeomorph.coe_restrOpen f₀
          (s := B) (isOpen_Ioo.prod isOpen_Ioo)) q
      _ = e q := hforward q
  · intro z
    calc
      f.symm z = f₀.symm z := by
        exact congrFun (OpenPartialHomeomorph.coe_restrOpen_symm f₀
          (s := B) (isOpen_Ioo.prod isOpen_Ioo)) z
      _ = e.symm z := hinverse z
  · intro q hq hq₁
    have hq₀ : q ∈ f₀.source := hBsub (by rw [← hsource]; exact hq)
    exact hfit q hq₀ hq₁
  · rw [hsource]
    exact isPreconnected_Ioo.prod isPreconnected_Ioo
  · rw [hsource]
    exact preconnected_rectangle_old_side hab
  · rw [hsource]
    exact uniqueDiff_rectangle_old_side hab

/-- The connected fitted rectangle can also be required to lie inside any
specified neighborhood of its boundary center. This lets callers retain the
article's exact local seam germ on the whole connected source. -/
theorem exists_fitted_preconnected_chart_in_nhds {Z : Type*} [TopologicalSpace Z]
    (e : OpenPartialHomeomorph Plane Z) (s k ρ δ : ℝ)
    (hs : (0,s) ∈ e.source) (hρ : 0 < ρ) (hδ : 0 < δ)
    (U : Set Plane) (hU : U ∈ 𝓝 ((0,s) : Plane)) :
    ∃ f : OpenPartialHomeomorph Plane Z,
      (0,s) ∈ f.source ∧ f.source ⊆ e.source ∧ f.source ⊆ U ∧
      (∀ q, q ∈ f.source → f q = e q) ∧
      (∀ z, f.symm z = e.symm z) ∧
      (∀ q, q ∈ f.source → q.1 ≤ 0 →
        q ∈ Ioc (-ρ) 0 ×ˢ (univ : Set ℝ) ∧
        (q.1,k*q.2) ∈ Ioc (-δ) 0 ×ˢ Ioo (k*s-δ) (k*s+δ)) ∧
      IsPreconnected f.source ∧
      IsPreconnected (f.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))) ∧
      UniqueDiffOn ℝ (f.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))) := by
  obtain ⟨f₀,hcenter,hsub,hforward,hinverse,hfit,_⟩ :=
    exists_fitted_preconnected_chart e s k ρ δ hs hρ hδ
  have hnhds : f₀.source ∩ U ∈ 𝓝 ((0,s) : Plane) :=
    inter_mem (f₀.open_source.mem_nhds hcenter) hU
  obtain ⟨V,hV,W,hW,hVW⟩ := (mem_nhds_prod_iff.mp hnhds)
  obtain ⟨a,b,hab,hIa⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨c,d,hcd,hIc⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  let B : Set Plane := Ioo a b ×ˢ Ioo c d
  have hBsub : B ⊆ f₀.source ∩ U := by
    intro q hq
    exact hVW ⟨hIa hq.1,hIc hq.2⟩
  let f := f₀.restrOpen B (isOpen_Ioo.prod isOpen_Ioo)
  have hsource : f.source = B := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact Set.inter_eq_right.mpr (fun q hq => (hBsub hq).1)
  have hBsource : B ⊆ f₀.source := fun q hq => (hBsub hq).1
  have hBU : B ⊆ U := fun q hq => (hBsub hq).2
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsource]
    exact ⟨hab,hcd⟩
  · rw [hsource]
    exact hBsource.trans hsub
  · rw [hsource]
    exact hBU
  · intro q hq
    have hqB : q ∈ B := by rwa [← hsource]
    calc
      f q = f₀ q := by
        exact congrFun (OpenPartialHomeomorph.coe_restrOpen f₀
          (s := B) (isOpen_Ioo.prod isOpen_Ioo)) q
      _ = e q := hforward q (hBsource hqB)
  · intro z
    calc
      f.symm z = f₀.symm z := by
        exact congrFun (OpenPartialHomeomorph.coe_restrOpen_symm f₀
          (s := B) (isOpen_Ioo.prod isOpen_Ioo)) z
      _ = e.symm z := hinverse z
  · intro q hq hq₁
    have hq₀ : q ∈ f₀.source := hBsource (by rw [← hsource]; exact hq)
    exact hfit q hq₀ hq₁
  · rw [hsource]
    exact isPreconnected_Ioo.prod isPreconnected_Ioo
  · constructor
    · rw [hsource]
      exact preconnected_rectangle_old_side hab
    · rw [hsource]
      exact uniqueDiff_rectangle_old_side hab

/-- The open-neighborhood form is convenient when the restriction is given
by a named open coordinate window. -/
theorem exists_fitted_preconnected_chart_inside {Z : Type*} [TopologicalSpace Z]
    (e : OpenPartialHomeomorph Plane Z) (s k ρ δ : ℝ)
    (hs : (0,s) ∈ e.source) (hρ : 0 < ρ) (hδ : 0 < δ)
    (U : Set Plane) (hUopen : IsOpen U) (hcenterU : (0,s) ∈ U) :
    ∃ f : OpenPartialHomeomorph Plane Z,
      (0,s) ∈ f.source ∧ f.source ⊆ e.source ∧ f.source ⊆ U ∧
      (∀ q, q ∈ f.source → f q = e q) ∧
      (∀ z, f.symm z = e.symm z) ∧
      (∀ q, q ∈ f.source → q.1 ≤ 0 →
        q ∈ Ioc (-ρ) 0 ×ˢ (univ : Set ℝ) ∧
        (q.1,k*q.2) ∈ Ioc (-δ) 0 ×ˢ Ioo (k*s-δ) (k*s+δ)) ∧
      IsPreconnected f.source ∧
      IsPreconnected (f.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))) ∧
      UniqueDiffOn ℝ (f.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))) := by
  exact exists_fitted_preconnected_chart_in_nhds e s k ρ δ hs hρ hδ U
    (hUopen.mem_nhds hcenterU)

end SteklovLean.HuberH3ConnectedFittedSeamChart

section AxiomCheck
/-- info: 'SteklovLean.HuberH3ConnectedFittedSeamChart.exists_fitted_preconnected_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  SteklovLean.HuberH3ConnectedFittedSeamChart.exists_fitted_preconnected_chart
/-- info: 'SteklovLean.HuberH3ConnectedFittedSeamChart.exists_fitted_preconnected_chart_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  SteklovLean.HuberH3ConnectedFittedSeamChart.exists_fitted_preconnected_chart_inside
/-- info: 'SteklovLean.HuberH3ConnectedFittedSeamChart.exists_fitted_preconnected_chart_in_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  SteklovLean.HuberH3ConnectedFittedSeamChart.exists_fitted_preconnected_chart_in_nhds
end AxiomCheck
