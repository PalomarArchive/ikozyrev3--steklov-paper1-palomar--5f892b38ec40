module

public import SteklovLean.OriginalInteriorSmoothChart

@[expose] public section

/-! Lift a fixed interior coordinate change to the original manifold, retaining its maps. -/
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SteklovLean.OriginalInteriorChartComposition
variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- A prescribed open subdomain of the honest interior chart gives a genuine
open chart, with exactly the original extended chart and inverse as functions. -/
theorem exists_restriction (c : M) (U : Set E) (hU : IsOpen U)
    (hsub : U ⊆ (extChartAt I c).target) :
    ∃ a : OpenPartialHomeomorph M E,
      a.source = (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' U ∧
      a.target = U ∧ (a : M → E) = extChartAt I c ∧
      (a.symm : E → M) = (extChartAt I c).symm ∧
      a.source ⊆ I.interior M ∧
      ContMDiffOn I 𝓘(ℝ,E) ∞ a a.source ∧
      ContMDiffOn 𝓘(ℝ,E) I ∞ a.symm a.target := by
  let a := extChartAt I c
  let b := a.restr (a ⁻¹' U)
  have ht : b.target = U := by
    ext y
    constructor
    · intro hy
      have hh := hy.2
      change a (a.symm y) ∈ U at hh
      rwa [a.right_inv hy.1] at hh
    · intro hy
      have hy' := hsub hy
      refine ⟨hy', ?_⟩
      change a (a.symm y) ∈ U
      rwa [a.right_inv hy']
  let e : OpenPartialHomeomorph M E := {
    toPartialEquiv := b
    continuousOn_toFun := (continuousOn_extChartAt c).mono inter_subset_left
    continuousOn_invFun := (continuousOn_extChartAt_symm c).mono inter_subset_left
    open_source := isOpen_extChartAt_preimage' c hU
    open_target := ht ▸ hU }
  refine ⟨e,rfl,ht,rfl,rfl,?_,?_,?_⟩
  · intro x hx
    have hxs : x ∈ (chartAt H c).source := by
      simpa only [extChartAt_source] using (show x ∈ (extChartAt I c).source from hx.1)
    apply (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H c) hxs).mpr
    exact (hU.subset_interior_iff.mpr hsub) hx.2
  · exact contMDiffOn_extChartAt.mono (by
      intro x hx
      simpa only [extChartAt_source] using (show x ∈ (extChartAt I c).source from hx.1))
  · exact (contMDiffOn_extChartAt_symm c).mono inter_subset_left

/-- Compose the supplied coordinate change with the fixed original chart.
The target is unchanged, so the inverse parametrization is literally the one
already used by the constructed conformal metric and null-form theorems. -/
theorem exists_composition (c : M) (e : OpenPartialHomeomorph E V)
    (hsub : e.source ⊆ (extChartAt I c).target)
    (hs : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    ∃ p : OpenPartialHomeomorph M V,
      p.source = (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' e.source ∧
      p.target = e.target ∧
      (p : M → V) = e ∘ extChartAt I c ∧
      (p.symm : V → M) = (extChartAt I c).symm ∘ e.symm ∧
      p.source ⊆ I.interior M ∧
      ContMDiffOn I 𝓘(ℝ,V) ∞ p p.source ∧
      ContMDiffOn 𝓘(ℝ,V) I ∞ p.symm p.target := by
  obtain ⟨a,ha,ht,hf,hg,hint,hsmooth,hismooth⟩ :=
    exists_restriction I c e.source e.open_source hsub
  let p := a.trans e
  have hps : p.source = a.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_eq_left.mpr (fun x hx ↦ ht ▸ a.map_source hx)
  have hpt : p.target = e.target := by
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_eq_left.mpr (fun y hy ↦ ht ▸ e.map_target hy)
  refine ⟨p,hps.trans ha,hpt,?_,?_,hps ▸ hint,?_,?_⟩
  · change e ∘ a = _
    rw [hf]
  · change a.symm ∘ e.symm = _
    rw [hg]
  · change ContMDiffOn I 𝓘(ℝ,V) ∞ (e ∘ a) p.source
    rw [hps]
    exact hs.contMDiffOn.comp hsmooth (fun x hx ↦ ht ▸ a.map_source hx)
  · change ContMDiffOn 𝓘(ℝ,V) I ∞ (a.symm ∘ e.symm) p.target
    rw [hpt]
    exact hismooth.comp hi.contMDiffOn (fun y hy ↦ ht ▸ e.map_target hy)

/-- A fixed linear identification of the target retains every map reading. -/
theorem exists_linear_composition {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : M) (e : OpenPartialHomeomorph E V) (A : V ≃L[ℝ] W)
    (hsub : e.source ⊆ (extChartAt I c).target)
    (hs : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    ∃ p : OpenPartialHomeomorph M W,
      p.source = (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' e.source ∧
      p.target = A.symm ⁻¹' e.target ∧
      (p : M → W) = A ∘ e ∘ extChartAt I c ∧
      (p.symm : W → M) = (extChartAt I c).symm ∘ e.symm ∘ A.symm ∧
      p.source ⊆ I.interior M ∧
      ContMDiffOn I 𝓘(ℝ,W) ∞ p p.source ∧
      ContMDiffOn 𝓘(ℝ,W) I ∞ p.symm p.target := by
  obtain ⟨a,ha,ht,hf,hg,hint,hsmooth,hismooth⟩ := exists_composition I c e hsub hs hi
  let p := a.trans A.toHomeomorph.toOpenPartialHomeomorph
  have hps : p.source = a.source := by simp [p]
  have hpt : p.target = A.symm ⁻¹' e.target := by
    change Set.univ ∩ A.symm ⁻¹' a.target = _
    rw [univ_inter,ht]
  refine ⟨p,hps.trans ha,hpt,?_,?_,hps ▸ hint,?_,?_⟩
  · change A ∘ a = _
    rw [hf]
  · change a.symm ∘ A.symm = _
    rw [hg]
    rfl
  · change ContMDiffOn I 𝓘(ℝ,W) ∞ (A ∘ a) p.source
    rw [hps]
    exact A.contDiff.contMDiff.comp_contMDiffOn hsmooth
  · change ContMDiffOn 𝓘(ℝ,W) I ∞ (a.symm ∘ A.symm) p.target
    apply hismooth.comp A.symm.contDiff.contMDiff.contMDiffOn
    intro y hy
    change y ∈ Set.univ ∩ A.symm ⁻¹' a.target at hy
    exact hy.2

end SteklovLean.OriginalInteriorChartComposition
/-- info: 'SteklovLean.OriginalInteriorChartComposition.exists_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalInteriorChartComposition.exists_restriction
/-- info: 'SteklovLean.OriginalInteriorChartComposition.exists_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalInteriorChartComposition.exists_composition

/-- info: 'SteklovLean.OriginalInteriorChartComposition.exists_linear_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalInteriorChartComposition.exists_linear_composition
