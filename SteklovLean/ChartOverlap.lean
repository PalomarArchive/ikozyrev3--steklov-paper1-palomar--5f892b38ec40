module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.RiemannianDensity
public import SteklovLean.ManifoldMeasurable
public import SteklovLean.WeakDeriv
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# Change of variables on a chart overlap

## The reframing

One would think that defining a measure on a manifold chart by chart needs a change of
variables between the manifold and the model space, and Mathlib has no such theorem: every
Jacobian statement there is an *endomorphism* statement `{f : E → E}`.  That obstacle is
illusory.  A measure on a manifold is never compared with a measure on the model; the only
comparison ever needed is between the images of TWO charts, and a transition map
`ψ ∘ φ.symm` **is** an endomorphism of `E`, defined between two subsets of it.  So
`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` and
`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar` apply verbatim.

## What is genuinely new here, and what is not

Genuinely absent from Mathlib:

* `map_withDensity_comp` — `Measure.map f (ν.withDensity (g ∘ f)) = (Measure.map f ν).withDensity g`.
  Every Mathlib theorem mentioning both `withDensity` and `Measure.map` was enumerated; none
  is this commutation.  An upstream candidate in its own right.
* the cocycle change-of-variables theorem `map_withDensity_restrict_of_cocycle`, whose point
  is that Mathlib's Jacobian lemma has no *target density* — it computes the pushforward of
  `|det| · μ`, not of one weighted measure into another.

The remaining forms in §1 (lintegral, Bochner, set-level, `OpenPartialHomeomorph`) are
one-application repackagings of that theorem, kept because each is the shape some caller
wants — not because each is new.

§3 collects the manifold-side hypotheses **including manifolds with boundary and corners**,
where the overlap of two extended chart images
`U = ((extChartAt I x').symm ≫ extChartAt I x).source` is `open ∩ range I` and hence **not**
open.  That is precisely why every theorem in §1 is stated with `MeasurableSet U` rather than
`IsOpen U`.

## Scope: what this does NOT do

It does not construct a measure on any manifold.  What is established is *pairwise
compatibility* of the chart-wise weighted measures, which is necessary but not sufficient;
assembling them into a global measure is the separate gluing step of
`SteklovLean.MeasureGluing`.

§5 verifies non-vacuity on a genuine manifold with boundary carrying two distinct charts,
`M = Set.Icc (0:ℝ) 1`, with explicit densities and an overlap of strictly positive measure.

No `sorry`; `#print axioms` at the end.
-/

open MeasureTheory MeasureTheory.Measure Set Filter Bundle
open scoped ENNReal NNReal Topology Manifold

noncomputable section

namespace SteklovLean

/-! ## 0. A general helper that is MISSING from Mathlib. -/

/-- Pushforward commutes with `withDensity` along a precomposition:
`Measure.map f (ν.withDensity (g ∘ f)) = (Measure.map f ν).withDensity g`.
Only `AEMeasurable f` is required.  This lemma does not exist in Mathlib. -/
theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {f : α → β} (hf : AEMeasurable f ν) {g : β → ℝ≥0∞} (hg : Measurable g) :
    Measure.map f (ν.withDensity (g ∘ f)) = (Measure.map f ν).withDensity g := by
  have hf' : AEMeasurable f (ν.withDensity (g ∘ f)) :=
    hf.mono_ac (withDensity_absolutelyContinuous _ _)
  ext t ht
  have hpre : NullMeasurableSet (f ⁻¹' t) ν := hf.nullMeasurableSet_preimage ht
  have h1 : (Measure.map f (ν.withDensity (g ∘ f))) t = ∫⁻ x in f ⁻¹' t, g (f x) ∂ν := by
    rw [Measure.map_apply_of_aemeasurable hf' ht, withDensity_apply₀ _ hpre]
    rfl
  have h2 : ((Measure.map f ν).withDensity g) t = ∫⁻ x in f ⁻¹' t, g (f x) ∂ν := by
    rw [withDensity_apply _ ht, ← lintegral_indicator ht,
      lintegral_map' ((hg.indicator ht).aemeasurable) hf, ← lintegral_indicator₀ hpre]
    exact lintegral_congr fun x => (Set.indicator_comp_right f).symm
  rw [h1, h2]

/-! ## 1. Change of variables between two measurable pieces of the model space `E`. -/

section CoV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lintegral form.**  `f` injective and differentiable on `U`, and the two densities
satisfy the cocycle `ρU x = |det (f' x)| * ρV (f x)` on `U`.  Then the weighted integrals
over `V = f '' U` and over `U` agree.  No measurability whatsoever is required of `ρU`,
`ρV`. -/
theorem lintegral_image_withDensity_of_cocycle (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hU : MeasurableSet U) (hf' : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x) (hf : InjOn f U)
    {ρU ρV : E → ℝ≥0∞}
    (hcoc : ∀ x ∈ U, ρU x = ENNReal.ofReal |(f' x).det| * ρV (f x)) (g : E → ℝ≥0∞) :
    ∫⁻ y in f '' U, g y * ρV y ∂μ = ∫⁻ x in U, g (f x) * ρU x ∂μ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hU hf' hf (fun y => g y * ρV y)]
  refine setLIntegral_congr_fun hU fun x hx => ?_
  rw [hcoc x hx]
  ring

/-- **Measure form.**  The pushforward along `f` of the weighted measure on `U` is the
weighted measure on `f '' U`.  This is the pairwise compatibility of two chart-wise
densities; it does not by itself produce a measure on a manifold — for that it must be fed
to the gluing constructor of `SteklovLean.MeasureGluing`. -/
theorem map_withDensity_restrict_of_cocycle (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hU : MeasurableSet U) (hf' : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x) (hf : InjOn f U)
    {ρU ρV : E → ℝ≥0∞} (hρV : Measurable ρV)
    (hcoc : ∀ x ∈ U, ρU x = ENNReal.ofReal |(f' x).det| * ρV (f x)) :
    Measure.map f ((μ.withDensity ρU).restrict U) = (μ.withDensity ρV).restrict (f '' U) := by
  have hV : MeasurableSet (f '' U) := measurable_image_of_fderivWithin hU hf' hf
  rw [restrict_withDensity hU, restrict_withDensity hV]
  have hfae : AEMeasurable f (μ.restrict U) :=
    ContinuousOn.aemeasurable₀
      (fun x hx => (hf' x hx).differentiableWithinAt.continuousWithinAt) hU.nullMeasurableSet
  have hdet : AEMeasurable (fun x => ENNReal.ofReal |(f' x).det|) (μ.restrict U) :=
    aemeasurable_ofReal_abs_det_fderivWithin μ hU hf'
  have key : (μ.restrict U).withDensity ρU
      = ((μ.restrict U).withDensity fun x => ENNReal.ofReal |(f' x).det|).withDensity (ρV ∘ f) := by
    rw [← withDensity_mul₀ hdet (hρV.comp_aemeasurable hfae)]
    refine withDensity_congr_ae (ae_restrict_of_forall_mem hU fun x hx => ?_)
    simpa using hcoc x hx
  rw [key, map_withDensity_comp (hfae.mono_ac (withDensity_absolutelyContinuous _ _)) hρV,
    map_withDensity_abs_det_fderiv_eq_addHaar μ hU.nullMeasurableSet hf' hf]

omit [FiniteDimensional ℝ E] in
/-- Auxiliary: the change of variables map is a.e.-measurable for the weighted measure
restricted to `U`. -/
theorem aemeasurable_restrict_withDensity {μ : Measure E}
    {U : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hU : MeasurableSet U) (hf' : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x) (ρU : E → ℝ≥0∞) :
    AEMeasurable f ((μ.withDensity ρU).restrict U) := by
  rw [restrict_withDensity hU]
  exact (ContinuousOn.aemeasurable₀
      (fun x hx => (hf' x hx).differentiableWithinAt.continuousWithinAt)
      hU.nullMeasurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

/-- **Set form.**  The two chart-wise weighted measures assign the same mass to a set and to
its preimage — the set-level shape of the same compatibility.  Note `A` is arbitrary. -/
theorem measure_image_inter_of_cocycle (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hU : MeasurableSet U) (hf' : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x) (hf : InjOn f U)
    {ρU ρV : E → ℝ≥0∞} (hρV : Measurable ρV)
    (hcoc : ∀ x ∈ U, ρU x = ENNReal.ofReal |(f' x).det| * ρV (f x))
    {A : Set E} (hA : MeasurableSet A) :
    (μ.withDensity ρV) (A ∩ f '' U) = (μ.withDensity ρU) (f ⁻¹' A ∩ U) := by
  have hV : MeasurableSet (f '' U) := measurable_image_of_fderivWithin hU hf' hf
  have hfae' : AEMeasurable f ((μ.withDensity ρU).restrict U) :=
    aemeasurable_restrict_withDensity hU hf' ρU
  calc (μ.withDensity ρV) (A ∩ f '' U)
      = ((μ.withDensity ρV).restrict (f '' U)) A :=
        (Measure.restrict_apply₀' hV.nullMeasurableSet).symm
    _ = (Measure.map f ((μ.withDensity ρU).restrict U)) A := by
        rw [map_withDensity_restrict_of_cocycle μ hU hf' hf hρV hcoc]
    _ = ((μ.withDensity ρU).restrict U) (f ⁻¹' A) :=
        Measure.map_apply_of_aemeasurable hfae' hA
    _ = (μ.withDensity ρU) (f ⁻¹' A ∩ U) := Measure.restrict_apply₀' hU.nullMeasurableSet

/-- **Lintegral form against the weighted measures themselves.** -/
theorem lintegral_withDensity_image_of_cocycle (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hU : MeasurableSet U) (hf' : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x) (hf : InjOn f U)
    {ρU ρV : E → ℝ≥0∞} (hρV : Measurable ρV)
    (hcoc : ∀ x ∈ U, ρU x = ENNReal.ofReal |(f' x).det| * ρV (f x))
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in f '' U, g y ∂(μ.withDensity ρV) = ∫⁻ x in U, g (f x) ∂(μ.withDensity ρU) := by
  rw [← map_withDensity_restrict_of_cocycle μ hU hf' hf hρV hcoc,
    lintegral_map' hg.aemeasurable (aemeasurable_restrict_withDensity hU hf' ρU)]

/-- **Bochner form.** -/
theorem integral_withDensity_image_of_cocycle {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hU : MeasurableSet U) (hf' : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x) (hf : InjOn f U)
    {ρU ρV : E → ℝ≥0∞} (hρV : Measurable ρV)
    (hcoc : ∀ x ∈ U, ρU x = ENNReal.ofReal |(f' x).det| * ρV (f x))
    {g : E → F} (hg : AEStronglyMeasurable g ((μ.withDensity ρV).restrict (f '' U))) :
    ∫ y in f '' U, g y ∂(μ.withDensity ρV) = ∫ x in U, g (f x) ∂(μ.withDensity ρU) := by
  have hfae' : AEMeasurable f ((μ.withDensity ρU).restrict U) :=
    aemeasurable_restrict_withDensity hU hf' ρU
  have hmap := map_withDensity_restrict_of_cocycle μ hU hf' hf hρV hcoc
  rw [← hmap] at hg ⊢
  rw [integral_map hfae' hg]

/-- **Transition-map form.**  `F : OpenPartialHomeomorph E E` is exactly the shape of a chart
transition map `ψ ∘ φ.symm`: an endomorphism of the model between two open subsets.
(Only valid when the chart overlap is open, i.e. for manifolds without boundary; the
version for manifolds with boundary is §4 below.) -/
theorem map_withDensity_source_of_cocycle (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : OpenPartialHomeomorph E E} {f' : E → E →L[ℝ] E}
    (hf' : ∀ x ∈ F.source, HasFDerivAt F (f' x) x)
    {ρU ρV : E → ℝ≥0∞} (hρV : Measurable ρV)
    (hcoc : ∀ x ∈ F.source, ρU x = ENNReal.ofReal |(f' x).det| * ρV (F x)) :
    Measure.map F ((μ.withDensity ρU).restrict F.source)
      = (μ.withDensity ρV).restrict F.target := by
  have himg : F '' F.source = F.target := F.toPartialEquiv.image_source_eq_target
  rw [← himg]
  exact map_withDensity_restrict_of_cocycle μ F.open_source.measurableSet
    (fun x hx => (hf' x hx).hasFDerivWithinAt) F.injOn hρV hcoc

end CoV

/-! ## 2. The cocycle for `Bundle.RiemannianMetric.density`.

`density_basis_change` is the cocycle rule in change-of-basis form; here it is repackaged in
terms of the determinant of the linear map carrying one frame to the other.

A caveat worth stating plainly, since it is the next real obstruction: this does **not** yet
supply the `hcoc` hypothesis of §1.  The determinant below is that of an automorphism of a
bundle fibre `Eb b`, whereas `hcoc` needs the determinant of `fderivWithin` of a chart
transition on the model space `E`.  Bridging the two requires expressing the density of a
chart-induced frame as a function on the model space, and Mathlib's `RiemannianMetric`
carries its regularity on the bundle with no lemma of that shape. -/

section Density

variable {B : Type*} {Eb : B → Type*} [∀ b, TopologicalSpace (Eb b)] [∀ b, AddCommGroup (Eb b)]
  [∀ b, Module ℝ (Eb b)] [Bundle.RiemannianBundle Eb] {n : Type*} [Fintype n] [DecidableEq n]
  {b : B}

/-- Transporting a frame by a linear automorphism `T` scales the Riemannian density by
`|det T|`. -/
theorem density_map (v : Module.Basis n ℝ (Eb b)) (T : Eb b ≃ₗ[ℝ] Eb b) :
    Bundle.RiemannianMetric.density (v.map T)
      = |LinearMap.det (T : Eb b →ₗ[ℝ] Eb b)| * Bundle.RiemannianMetric.density v := by
  rw [Bundle.RiemannianMetric.density_basis_change v (v.map T)]
  congr 2
  rw [Module.Basis.coe_map, ← LinearMap.det_toMatrix v, LinearMap.toMatrix_eq_basisToMatrix]
  rfl

/-- Same, for a *continuous* linear automorphism; `ContinuousLinearMap.det` is the flavour of
determinant that appears in the Jacobian change-of-variables lemmas. -/
theorem density_map_clm (v : Module.Basis n ℝ (Eb b)) (T : Eb b ≃L[ℝ] Eb b) :
    Bundle.RiemannianMetric.density (v.map (T : Eb b ≃ₗ[ℝ] Eb b))
      = |ContinuousLinearMap.det (T : Eb b →L[ℝ] Eb b)|
          * Bundle.RiemannianMetric.density v :=
  density_map v (T : Eb b ≃ₗ[ℝ] Eb b)

end Density

/-! ## 3. The chart overlap as a subset of the model space, WITH boundary/corners.

For a manifold without boundary the overlap of two extended chart images is open.  With
boundary or corners it is only `open ∩ range I`, hence NOT open — which is exactly why the
theorems of §1 are stated with `MeasurableSet U` and not `IsOpen U`. -/

section ChartOverlap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The overlap of two extended chart images is `I.symm ⁻¹' (open set) ∩ range I`. -/
theorem ext_coord_change_source_eq (x x' : M) :
    ((extChartAt I x').symm.trans (extChartAt I x)).source
      = (↑I.symm ⁻¹' ((chartAt H x').symm.trans (chartAt H x)).source) ∩ Set.range I := by
  ext y
  simp only [PartialEquiv.trans_source, PartialEquiv.symm_source, extChartAt,
    OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.extend_source,
    OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, mem_inter_iff, mem_preimage,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  tauto

/-- The overlap of two extended chart images is a measurable subset of the model space,
even when the manifold has boundary or corners.  Discharges the `hU` hypothesis of §1. -/
theorem measurableSet_ext_coord_change_source [MeasurableSpace E] [OpensMeasurableSpace E]
    (x x' : M) : MeasurableSet ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  rw [ext_coord_change_source_eq]
  exact (((chartAt H x').symm.trans (chartAt H x)).open_source.preimage
    I.continuous_symm).measurableSet.inter I.isClosed_range.measurableSet

/-- A point of the honest overlap lying in the interior of the model range is an interior point
of the overlap.  The only non-open factor in an extended-chart overlap is `range I`; this lemma
isolates exactly that boundary/corner issue for later compact test supports. -/
theorem mem_interior_ext_coord_change_source_of_mem_interior_range (x x' : M) {y : E}
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I)) :
    y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  rw [ext_coord_change_source_eq] at hy ⊢
  rw [mem_interior_iff_mem_nhds]
  have hAopen : IsOpen
      (↑I.symm ⁻¹' ((chartAt H x').symm.trans (chartAt H x)).source) :=
    ((chartAt H x').symm.trans (chartAt H x)).open_source.preimage I.continuous_symm
  refine Filter.mem_of_superset
    (Filter.inter_mem (hAopen.mem_nhds hy.1) (isOpen_interior.mem_nhds hyint)) ?_
  intro z hz
  exact ⟨hz.1, interior_subset hz.2⟩

/-- On a `C¹` manifold with corners, an honest extended-chart transition preserves whether a
point lies in the interior of the model range.  This is the chart-independence theorem for
interior manifold points, specialized to the actual partial-equivalence overlap. -/
theorem mem_interior_range_ext_coord_change_iff [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (x x' : M) {y : E}
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    y ∈ interior (range I) ↔
      ((extChartAt I x').symm.trans (extChartAt I x)) y ∈ interior (range I) := by
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy
  change y ∈ (extChartAt I x').target ∧
    (extChartAt I x').symm y ∈ (extChartAt I x).source at hy
  let p := (extChartAt I x').symm y
  have hpx' : p ∈ (chartAt H x').source := by
    simpa only [p, extChartAt_source] using (extChartAt I x').map_target hy.1
  have hpx : p ∈ (chartAt H x).source := by
    simpa only [p, extChartAt_source] using hy.2
  have hp' : (extChartAt I x') p = y := (extChartAt I x').right_inv hy.1
  have hinterior := ModelWithCorners.mem_interior_range_iff_of_mem_atlas (I := I)
    (n := (1 : WithTop ℕ∞)) (by norm_num) (chart_mem_atlas H x') (chart_mem_atlas H x) hpx' hpx
  change y ∈ interior (range I) ↔ (extChartAt I x) p ∈ interior (range I)
  constructor
  · intro hyint
    apply (chartAt H x).interior_extend_target_subset_interior_range
    apply hinterior.mp
    apply (chartAt H x').mem_interior_extend_target
    · exact (chartAt H x').map_source hpx'
    · change (extChartAt I x') p ∈ interior (range I)
      rwa [hp']
  · intro hyint
    rw [← hp']
    apply (chartAt H x').interior_extend_target_subset_interior_range
    apply hinterior.mpr
    apply (chartAt H x).mem_interior_extend_target
    · exact (chartAt H x).map_source hpx
    · exact hyint

/-- On the overlap of two extended chart images the derivative-within is canonical: the set
satisfies `UniqueDiffOn`, even with boundary/corners.  (This is what makes the `f'` occurring
in the cocycle unambiguous — one may always take `f' = fderivWithin ℝ f U`.) -/
theorem uniqueDiffOn_ext_coord_change_source (x x' : M) :
    UniqueDiffOn ℝ ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  rw [ext_coord_change_source_eq]
  exact I.uniqueDiffOn_preimage ((chartAt H x').symm.trans (chartAt H x)).open_source

/-- The transition map is injective on the overlap. -/
theorem injOn_ext_coord_change (x x' : M) :
    InjOn (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  have h := ((extChartAt I x').symm.trans (extChartAt I x)).injOn
  rwa [PartialEquiv.coe_trans] at h

/-- The transition map has a derivative within the overlap at each of its points, `f'` being
the canonical `fderivWithin`.  Discharges the `hf'` hypothesis of §1 (with boundary). -/
theorem hasFDerivWithinAt_ext_coord_change {n : WithTop ℕ∞} [IsManifold I n M] (hn : n ≠ 0)
    (x x' : M) :
    ∀ y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source,
      HasFDerivWithinAt (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y := fun y hy =>
  (((contDiffOn_ext_coord_change (I := I) (n := n) x x').differentiableOn hn) y
    hy).hasFDerivWithinAt

/-- The canonical derivative of an honest extended-chart transition is invertible at every source
point.  This supplies the inverse differential required by a future transformed weak witness,
but it does not turn the resulting point-dependent direction into a direction covered by the
present constant-direction weak derivative predicate. -/
theorem isInvertible_fderivWithin_ext_coord_change {n : WithTop ℕ∞} [IsManifold I n M]
    (hn : n ≠ 0) (x x' : M) {y : E}
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).IsInvertible := by
  exact I.isInvertible_fderivWithin_extendCoordChange hn
    (IsManifold.chart_mem_maximalAtlas x') (IsManifold.chart_mem_maximalAtlas x) hy

/-- On an honest overlap, the canonical inverse of the direct transition derivative is exactly
the derivative of the reverse transition at the transported point.  Both composition identities
are proved with the within-set chain rule and the actual `UniqueDiffOn` overlap domains, so this
remains valid at boundary/corner overlaps.  This is a classical coefficient identity only: it
does not yet multiply a weak witness or assert any `L²` transport. -/
theorem inverse_fderivWithin_ext_coord_change_eq_fderivWithin_symm
    {n : WithTop ℕ∞} [IsManifold I n M] (hn : n ≠ 0) (x x' : M) {y : E}
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y) =
      fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).target
        (((extChartAt I x').symm.trans (extChartAt I x)) y) := by
  let T := ((extChartAt I x').symm.trans (extChartAt I x))
  change (fderivWithin ℝ (T : E → E) T.source y).inverse =
    fderivWithin ℝ (T.symm : E → E) T.target (T y)
  have hT : ContDiffOn ℝ n (T : E → E) T.source := by
    exact contDiffOn_ext_coord_change (I := I) x x'
  have hTsymm : ContDiffOn ℝ n (T.symm : E → E) T.target := by
    simpa [T, PartialEquiv.trans_symm_eq_symm_trans_symm] using
      (contDiffOn_ext_coord_change (I := I) x' x)
  have huniqSource : UniqueDiffWithinAt ℝ T.source y := by
    exact uniqueDiffOn_ext_coord_change_source (I := I) x x' y hy
  have huniqTarget : UniqueDiffWithinAt ℝ T.target (T y) := by
    simpa [T, PartialEquiv.trans_symm_eq_symm_trans_symm] using
      (uniqueDiffOn_ext_coord_change_source (I := I) x' x (T y) (T.map_source hy))
  have hTAt : DifferentiableWithinAt ℝ (T : E → E) T.source (T.symm (T y)) := by
    rw [T.left_inv hy]
    exact (hT y hy).differentiableWithinAt hn
  apply ContinuousLinearMap.inverse_eq
  · have hcomp := fderivWithin_comp (𝕜 := ℝ) (T y) hTAt
      ((hTsymm (T y) (T.map_source hy)).differentiableWithinAt hn)
      T.mapsTo_symm huniqTarget
    calc
      fderivWithin ℝ (T : E → E) T.source y ∘L
          fderivWithin ℝ (T.symm : E → E) T.target (T y) =
        fderivWithin ℝ (T : E → E) T.source (T.symm (T y)) ∘L
          fderivWithin ℝ (T.symm : E → E) T.target (T y) := by rw [T.left_inv hy]
      _ = fderivWithin ℝ ((T : E → E) ∘ (T.symm : E → E)) T.target (T y) := hcomp.symm
      _ = fderivWithin ℝ id T.target (T y) := by
        apply fderivWithin_congr'
        · exact T.rightInvOn.eqOn
        · exact T.map_source hy
      _ = ContinuousLinearMap.id ℝ E := fderivWithin_id huniqTarget
  · have hcomp := fderivWithin_comp (𝕜 := ℝ) y
      ((hTsymm (T y) (T.map_source hy)).differentiableWithinAt hn)
      ((hT y hy).differentiableWithinAt hn) T.mapsTo huniqSource
    calc
      fderivWithin ℝ (T.symm : E → E) T.target (T y) ∘L
          fderivWithin ℝ (T : E → E) T.source y =
        fderivWithin ℝ (T.symm : E → E) T.target (T y) ∘L
          fderivWithin ℝ (T : E → E) T.source y := rfl
      _ = fderivWithin ℝ ((T.symm : E → E) ∘ (T : E → E)) T.source y := hcomp.symm
      _ = fderivWithin ℝ id T.source y := by
        apply fderivWithin_congr'
        · exact T.leftInvOn.eqOn
        · exact hy
      _ = ContinuousLinearMap.id ℝ E := fderivWithin_id huniqSource

/-- The Jacobian of an honest extended-chart transition is nonzero at every source point.
This is the positivity prerequisite for treating its absolute determinant as a local density;
it does not by itself differentiate that density or transport a weak derivative. -/
theorem det_ne_zero_fderivWithin_ext_coord_change {n : WithTop ℕ∞} [IsManifold I n M]
    (hn : n ≠ 0) (x x' : M) {y : E}
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det ≠ 0 := by
  rcases isInvertible_fderivWithin_ext_coord_change (I := I) hn x x' hy with ⟨e, he⟩
  rw [← he]
  exact e.isUnit_det'.ne_zero

/-- At a target-overlap point, the finite reverse-differential principal coefficient is the
Jacobian-weighted source inverse-differential coefficient divided by the nonzero absolute
Jacobian.  This is a pointwise algebraic identity only. -/
theorem sum_reverse_coord_mul_eq_div_abs_det_sum_mul_coord
    {n : WithTop ℕ∞} [FiniteDimensional ℝ E] [IsManifold I n M]
    {ι : Type*} [Fintype ι] (hn : n ≠ 0) (b : Module.Basis ι ℝ E)
    (x x' : M) (w : E) {g : ι → E → ℝ} {z : E}
    (hz : z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).target) :
    (∑ i : ι, b.coord i (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).target z w) *
      g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) =
    (∑ i, |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source
      (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det| *
      b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) w) *
      g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) /
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det| := by
  let T := ((extChartAt I x').symm.trans (extChartAt I x))
  have hy : T.symm z ∈ T.source := T.map_target hz
  have hT : T (T.symm z) = z := T.right_inv hz
  have hdet : |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      T.source (T.symm z)).det| ≠ 0 :=
    abs_ne_zero.mpr (det_ne_zero_fderivWithin_ext_coord_change hn x x' hy)
  have hinv := inverse_fderivWithin_ext_coord_change_eq_fderivWithin_symm hn x x' hy
  change (fderivWithin ℝ (T : E → E) T.source (T.symm z)).inverse =
      fderivWithin ℝ (T.symm : E → E) T.target (T (T.symm z)) at hinv
  rw [hT] at hinv
  change (∑ i, b.coord i (fderivWithin ℝ (T.symm : E → E) T.target z w) * g i (T.symm z)) = _
  rw [← hinv]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [T] at hdet
  field_simp [hdet]
  ring_nf
  simp only [T]
  rw [PartialEquiv.coe_trans]

/-- A finite Jacobian-weighted numerator splits after division by a nonzero scalar.  This is the
algebraic form used to separate the principal and differentiated-Jacobian terms in the target
first-derivative representative. -/
theorem finset_sum_mul_add_div_eq {ι : Type*} (s : Finset ι) (J : ℝ) (hJ : J ≠ 0)
    (a b : ι → ℝ) :
    (s.sum (fun i => J * a i + b i)) / J = s.sum a + (s.sum b) / J := by
  field_simp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- If the second finite summand has a common scalar factor, the Jacobian quotient can be
written with that factor outside its sum.  This remains a pointwise finite algebra identity. -/
theorem finset_sum_mul_add_div_eq_sum_add_sum_div_mul {ι : Type*} (s : Finset ι) (J c : ℝ)
    (hJ : J ≠ 0) (a d : ι → ℝ) :
    (s.sum (fun i => J * a i + c * d i)) / J = s.sum a + (s.sum d / J) * c := by
  rw [finset_sum_mul_add_div_eq s J hJ a (fun i => c * d i)]
  rw [← Finset.mul_sum]
  ring

/-- The same quotient split, retaining the Jacobian-weighted principal finite numerator.  This
is the exact algebraic shape supplied by the reverse-coordinate coefficient identity. -/
theorem finset_sum_mul_div_add_sum_div_mul_eq {ι : Type*} (s : Finset ι) (J c : ℝ)
    (hJ : J ≠ 0) (a d : ι → ℝ) :
    (s.sum (fun i => J * a i)) / J + (s.sum d / J) * c =
      (s.sum (fun i => J * a i + c * d i)) / J := by
  rw [Finset.sum_add_distrib]
  field_simp
  have hsum : s.sum (fun i => c * d i) = s.sum (fun i => d i * c) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  rw [Finset.sum_mul]

/-- On an honest target overlap point, the literal transformed first-order expression is exactly
the Jacobian-divided representative used by the already proved target weak first derivative.
This is pointwise finite algebra only; it does not assert a second weak derivative. -/
theorem transformed_first_eq_jacobian_inverse_weak_representative
    {n : WithTop ℕ∞} [FiniteDimensional ℝ E] [IsManifold I n M]
    {ι : Type*} [Fintype ι] (hn : n ≠ 0) (b : Module.Basis ι ℝ E)
    (x x' : M) (w : E) {f : E → ℝ} {g : ι → E → ℝ} {z : E}
    (hz : z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).target) :
    (Finset.univ.sum (fun (i : ι) => b.coord i (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
      ((extChartAt I x).symm.trans (extChartAt I x')).source z w) *
      g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z))) +
      ((Finset.univ.sum (fun (i : ι) => fderiv ℝ (fun y ↦ |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w))
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i))) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) *
        f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) =
      (Finset.univ.sum (fun (i : ι) => |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) w) *
          g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z) +
        f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) *
          fderiv ℝ (fun y ↦ |(fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source y) w))
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i))) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det| := by
  classical
  let T := ((extChartAt I x').symm.trans (extChartAt I x))
  have hy : T.symm z ∈ T.source := T.map_target hz
  have hJ : |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      T.source (T.symm z)).det| ≠ 0 :=
    abs_ne_zero.mpr (det_ne_zero_fderivWithin_ext_coord_change hn x x' hy)
  have hprincipal := sum_reverse_coord_mul_eq_div_abs_det_sum_mul_coord
    (I := I) hn b x x' w (g := g) hz
  have hrevsource : ((extChartAt I x).symm.trans (extChartAt I x')).source = T.target := by
    change ((extChartAt I x).symm.trans ((extChartAt I x').symm).symm).source = T.target
    rw [← PartialEquiv.trans_symm_eq_symm_trans_symm]
    simp only [T, PartialEquiv.symm_source]
  rw [hrevsource]
  rw [hprincipal]
  simpa only [T, mul_assoc] using
    (finset_sum_mul_div_add_sum_div_mul_eq Finset.univ
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        T.source (T.symm z)).det|
      (f (T.symm z)) hJ
      (fun i ↦ b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) T.source (T.symm z)) w) * g i (T.symm z))
      (fun i ↦ fderiv ℝ (fun y ↦ |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) T.source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) T.source y) w))
        (T.symm z) (b i)))

/-- In finite dimension, determinant is a smooth polynomial function of a continuous linear
map.  The proof expands it in the finite canonical basis rather than treating determinant
regularity as an additional analytic assumption. -/
theorem contDiff_continuousLinearMap_det [FiniteDimensional ℝ E] {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun A : E →L[ℝ] E ↦ A.det) := by
  let b := Module.finBasis ℝ E
  let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦
    (b.coord i).mkContinuousOfExistsBound (by
      rcases SemilinearMapClass.bound_of_continuous (b.coord i)
          (b.coord i).continuous_of_finiteDimensional with ⟨C, -, hC⟩
      exact ⟨C, hC⟩)
  have hcoord : ∀ i j : Fin (Module.finrank ℝ E), ContDiff ℝ n
      (fun A : E →L[ℝ] E ↦ b.coord i (A (b j))) := by
    intro i j
    let h := (c i).comp (ContinuousLinearMap.apply ℝ E (b j))
    have h' : ContDiff ℝ n (fun A : E →L[ℝ] E ↦ (c i) (A (b j))) := by
      convert h.contDiff (n := n) using 1
      funext A
      simp [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    convert h' using 1
    funext A
    simp [c]
  have hpoly : ContDiff ℝ n (fun A : E →L[ℝ] E ↦
      ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)), (↑↑(Equiv.Perm.sign σ) : ℝ) *
        ∏ i, b.coord (σ i) (A (b i))) := by
    apply ContDiff.sum
    intro σ _
    exact contDiff_const.mul (contDiff_prod fun i _ ↦ hcoord (σ i) i)
  have heq : (fun A : E →L[ℝ] E ↦ A.det) = fun A ↦
      ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)), (↑↑(Equiv.Perm.sign σ) : ℝ) *
        ∏ i, b.coord (σ i) (A (b i)) := by
    funext A
    change LinearMap.det (A : E →ₗ[ℝ] E) = _
    rw [← LinearMap.det_toMatrix b (A : E →ₗ[ℝ] E), Matrix.det_apply']
    simp only [LinearMap.toMatrix_apply]
    rfl
  exact heq ▸ hpoly

/-- On the interior of an honest overlap, the absolute transition Jacobian is smooth whenever
the manifold is smooth.  Nonvanishing of the signed determinant is used explicitly at the
absolute-value step.  This establishes density regularity only; the separate weighted
integration-by-parts and target weak-witness constructions are still required. -/
theorem contDiffOn_abs_det_fderivWithin_ext_coord_change_interior
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] (x x' : M) :
    ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fun y ↦ |(fderivWithin ℝ
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|)
      (interior ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  have hderiv : ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fderivWithin ℝ
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source)
      ((extChartAt I x').symm.trans (extChartAt I x)).source :=
    (contDiffOn_ext_coord_change (I := I)
      (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) x x').fderivWithin
      (uniqueDiffOn_ext_coord_change_source (I := I) x x') (by simp)
  have hsigned : ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fun y ↦
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det)
      (interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :=
    (contDiff_continuousLinearMap_det (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞))).contDiffOn.comp
      (hderiv.mono interior_subset) (mapsTo_univ _ _)
  simpa only [Real.norm_eq_abs] using hsigned.norm ℝ (fun y hy ↦
    det_ne_zero_fderivWithin_ext_coord_change (I := I)
      (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) (by simp) x x' (interior_subset hy))

/-- Around every honest overlap point of a `C²` manifold, the transition derivative can be
represented by a locally `C¹` family of continuous linear equivalences, with a locally `C¹`
inverse family.  This supplies the local regularity of inverse-differential coefficients needed
by the variable-vector weak formula.  It is deliberately local and within the actual source;
passing from these germs to finite compact-support estimates remains separate work. -/
theorem exists_contDiffWithinAt_inverse_fderivWithin_ext_coord_change
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {y : E}
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∃ N : E → E ≃L[ℝ] E,
      ContDiffWithinAt ℝ 1 (fun z ↦ (N z : E →L[ℝ] E))
        ((extChartAt I x').symm.trans (extChartAt I x)).source y ∧
      ContDiffWithinAt ℝ 1 (fun z ↦ ((N z).symm : E →L[ℝ] E))
        ((extChartAt I x').symm.trans (extChartAt I x)).source y ∧
      (∀ᶠ z in 𝓝[((extChartAt I x').symm.trans (extChartAt I x)).source] y,
        N z = fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) := by
  rcases exists_continuousLinearEquiv_fderivWithin_symm_eq
      ((contDiffOn_ext_coord_change (I := I) (n := 2) x x').contDiffWithinAt hy)
      (isInvertible_fderivWithin_ext_coord_change (I := I) (n := 2) (by norm_num) x x' hy)
      (uniqueDiffOn_ext_coord_change_source (I := I) x x') hy with
    ⟨N, hN, hNinv, hEq, _⟩
  exact ⟨N, hN, hNinv, hEq⟩

/-- On the interior of the overlap source, the preceding inverse-derivative germ is an ordinary
neighbourhood germ.  Thus its equivalence family and inverse family are genuinely `C¹` at the
point, and the family agrees with the transition derivative on an open neighbourhood. -/
theorem exists_contDiffAt_inverse_fderivWithin_ext_coord_change_of_mem_interior_source
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∃ N : E → E ≃L[ℝ] E,
      ContDiffAt ℝ 1 (fun z ↦ (N z : E →L[ℝ] E)) y ∧
      ContDiffAt ℝ 1 (fun z ↦ ((N z).symm : E →L[ℝ] E)) y ∧
      (∀ᶠ z in 𝓝 y, N z = fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) := by
  rcases exists_contDiffWithinAt_inverse_fderivWithin_ext_coord_change x x'
      (interior_subset hy) with ⟨N, hN, hNinv, hEq⟩
  have hsource : ((extChartAt I x').symm.trans (extChartAt I x)).source ∈ 𝓝 y :=
    mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
  refine ⟨N, hN.contDiffAt hsource, hNinv.contDiffAt hsource, ?_⟩
  simpa only [nhdsWithin_eq_nhds.2 hsource] using hEq

/-- At every interior overlap point, the absolute transition Jacobian is strictly positive on
some neighbourhood.  The statement is local because the transition derivative is only known
through a local continuous-linear-equivalence representative; it does not claim a global bound,
density differentiability, or weak-derivative transport. -/
theorem eventually_abs_det_fderivWithin_ext_coord_change_pos_of_mem_interior_source
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∀ᶠ z in 𝓝 y, z ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source ∧
      0 < |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| := by
  rcases exists_contDiffAt_inverse_fderivWithin_ext_coord_change_of_mem_interior_source
      x x' hy with ⟨N, hN, -, hEq⟩
  have hdetN : ContinuousAt (fun z ↦ (N z : E →L[ℝ] E).det) y :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hN.continuousAt
  have hposN : 0 < |(N y : E →L[ℝ] E).det| := by
    have hEqy : N y = fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y := hEq.self_of_nhds
    rw [hEqy]
    exact abs_pos.mpr (det_ne_zero_fderivWithin_ext_coord_change (I := I)
      (n := 2) (by norm_num) x x' (interior_subset hy))
  filter_upwards [isOpen_interior.mem_nhds hy, hEq,
    continuousAt_const.eventually_lt hdetN.abs hposN] with z hz hzeq hpos
  exact ⟨hz, by simpa [hzeq] using hpos⟩

/-- The absolute transition Jacobian is continuous on the honest overlap source.  This uses
`UniqueDiffOn` to make the within-derivative continuous; it is an analytic property of the
transition map, not a change-of-measure or weak-derivative statement. -/
theorem continuousOn_abs_det_fderivWithin_ext_coord_change
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) :
    ContinuousOn (fun y ↦ |(fderivWithin ℝ
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|)
      ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  have hderiv : ContinuousOn (fderivWithin ℝ
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source)
      ((extChartAt I x').symm.trans (extChartAt I x)).source :=
    (contDiffOn_ext_coord_change (I := I) (n := 2) x x').continuousOn_fderivWithin
      (uniqueDiffOn_ext_coord_change_source (I := I) x x') (by norm_num)
  intro y hy
  exact (ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
    (hderiv y hy)).abs

/-- On a compact subset of an honest overlap, the absolute transition Jacobian has a positive
uniform lower bound.  The empty case is kept explicit; this is compact density control only and
does not transfer raw-Haar weak identities across the transition. -/
theorem exists_pos_le_abs_det_fderivWithin_ext_coord_change_on_compact
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {K : Set E}
    (hK : IsCompact K)
    (hKsource : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, c ≤
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun y hy ↦ absurd hy (notMem_empty y)⟩
  obtain ⟨y₀, hy₀K, hy₀min⟩ := hK.exists_isMinOn hKne
    ((continuousOn_abs_det_fderivWithin_ext_coord_change (I := I) x x').mono hKsource)
  refine ⟨|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y₀).det|, ?_, fun y hy ↦ hy₀min hy⟩
  exact abs_pos.mpr (det_ne_zero_fderivWithin_ext_coord_change (I := I)
    (n := 2) (by norm_num) x x' (hKsource hy₀K))

/-- The absolute transition Jacobian is bounded above and below by positive constants on a
compact honest-overlap piece.  These constants control only the scalar measure density; they do
not bound inverse-differential or differentiated-Jacobian terms required for weak transport. -/
theorem exists_pos_abs_det_fderivWithin_ext_coord_change_bounds_on_compact
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {K : Set E}
    (hK : IsCompact K)
    (hKsource : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y ∈ K,
      c ≤ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| ∧
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| ≤ C := by
  obtain ⟨c, hc, hclow⟩ := exists_pos_le_abs_det_fderivWithin_ext_coord_change_on_compact
    (I := I) x x' hK hKsource
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_abs_det_fderivWithin_ext_coord_change (I := I) x x').mono hKsource)
  refine ⟨c, |A| + 1, hc, by positivity, fun y hy ↦ ⟨hclow y hy, ?_⟩⟩
  calc
    |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| =
        ‖|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|‖ := by
      rw [Real.norm_eq_abs, abs_abs]
    _ ≤ A := hA y hy
    _ ≤ |A| := le_abs_self _
    _ ≤ |A| + 1 := le_add_of_nonneg_right zero_le_one

section CompactJacobianMeasure

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- The raw Haar-side measure on a compact overlap is dominated by the Jacobian-weighted
source measure.  This is a scalar measure comparison derived from the positive compact lower
bound; it makes no integration-by-parts or target-chart assertion. -/
theorem smul_restrict_le_jacobianWeighted_ext_coord_change_on_compact
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {K : Set E}
    (hK : IsCompact K)
    (hKsource : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c • μ.restrict K ≤
      (μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict K := by
  obtain ⟨c, hc, hclow⟩ := exists_pos_le_abs_det_fderivWithin_ext_coord_change_on_compact
    (I := I) x x' hK hKsource
  refine ⟨c, hc, ?_⟩
  rw [restrict_withDensity hK.measurableSet, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  exact ENNReal.ofReal_le_ofReal (hclow y hy)

/-- The Jacobian-weighted source measure on a compact overlap is dominated by a scalar multiple
of raw Haar measure.  Together with the preceding lower domination, this compares the two
scalar measures but does not control any transformed derivative witness. -/
theorem jacobianWeighted_restrict_le_smul_ext_coord_change_on_compact
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {K : Set E}
    (hK : IsCompact K)
    (hKsource : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∃ C : ℝ, 0 < C ∧
      (μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict K ≤
        ENNReal.ofReal C • μ.restrict K := by
  obtain ⟨c, C, -, hC, hbounds⟩ :=
    exists_pos_abs_det_fderivWithin_ext_coord_change_bounds_on_compact (I := I) x x'
      hK hKsource
  refine ⟨C, hC, ?_⟩
  rw [restrict_withDensity hK.measurableSet, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  exact ENNReal.ofReal_le_ofReal (hbounds y hy).2

/-- Finite `L²` for the compact Jacobian-weighted source measure implies finite raw-Haar `L²`
on the same compact overlap.  This consumes only the proved scalar lower density bound; it does
not turn the raw weak identity into a weighted or target-chart identity. -/
theorem memLp_restrict_of_memLp_jacobianWeighted_ext_coord_change_on_compact
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {K : Set E}
    (hK : IsCompact K)
    (hKsource : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).source)
    {f : E → ℝ} (hf : MemLp f 2
      ((μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict K)) :
    MemLp f 2 (μ.restrict K) := by
  obtain ⟨c, hc, hdom⟩ := smul_restrict_le_jacobianWeighted_ext_coord_change_on_compact
    (μ := μ) (I := I) x x' hK hKsource
  let a : ℝ≥0∞ := ENNReal.ofReal c
  have ha0 : a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc
  have hatop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeasure : μ.restrict K ≤ a⁻¹ •
      (μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict K := by
    calc
      μ.restrict K = a⁻¹ • (a • μ.restrict K) := by
        rw [smul_smul, ENNReal.inv_mul_cancel ha0 hatop, one_smul]
      _ ≤ a⁻¹ • (μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict K := by
        gcongr
  exact hf.of_measure_le_smul (ENNReal.inv_ne_top.mpr ha0) hmeasure

/-- Finite raw-Haar `L²` on a compact overlap implies finite `L²` for its Jacobian-weighted
source measure.  Together with the reverse implication this is a compact scalar-measure
equivalence only: inverse-differential and Jacobian-derivative terms of weak transport remain
outside its scope. -/
theorem memLp_jacobianWeighted_of_memLp_restrict_ext_coord_change_on_compact
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {K : Set E}
    (hK : IsCompact K)
    (hKsource : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).source)
    {f : E → ℝ} (hf : MemLp f 2 (μ.restrict K)) :
    MemLp f 2
      ((μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict K) := by
  obtain ⟨C, hC, hdom⟩ := jacobianWeighted_restrict_le_smul_ext_coord_change_on_compact
    (μ := μ) (I := I) x x' hK hKsource
  exact hf.of_measure_le_smul ENNReal.ofReal_ne_top hdom

end CompactJacobianMeasure

/-- A compact subset of the interior of an honest chart overlap has a finite family of
inverse-differential germs.  For every point of the compact set, the selected family and its
inverse are `C¹` at that point, and finitely many of their derivative-agreement neighbourhoods
cover the compact set.  The conclusion is deliberately a *germ cover*: it makes no claim that
one selected family is `C¹` on a whole member of the cover, and hence does not yet supply the
coefficient bounds or integrability needed for the W²/Laplace argument. -/
theorem exists_finset_inverse_fderivWithin_ext_coord_change_germ_cover
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {K : Set E}
    (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∃ N : ∀ _ : K, E → E ≃L[ℝ] E, ∃ t : Finset K,
      (∀ y, ContDiffAt ℝ 1 (fun z ↦ (N y z : E →L[ℝ] E)) y) ∧
      (∀ y, ContDiffAt ℝ 1 (fun z ↦ ((N y z).symm : E →L[ℝ] E)) y) ∧
      K ⊆ ⋃ y ∈ t, {z | N y z = fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z} := by
  choose N hN hNinv hEq using fun y : K ↦
    exists_contDiffAt_inverse_fderivWithin_ext_coord_change_of_mem_interior_source x x'
      (hKsource y.2)
  rcases hK.elim_nhds_subcover'
      (fun y hy ↦ {z | N ⟨y, hy⟩ z = fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z})
      (fun y hy ↦ hEq ⟨y, hy⟩) with ⟨t, ht⟩
  exact ⟨N, t, hN, hNinv, ht⟩

/-- An inverse-differential germ at an interior overlap point can be represented on an honest
open patch.  On that patch both the equivalence family and its inverse are `C¹`, and the former
is exactly the canonical transition derivative. -/
theorem exists_open_contDiffOn_inverse_fderivWithin_ext_coord_change_of_mem_interior_source
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∃ (N : E → E ≃L[ℝ] E) (U : Set E), IsOpen U ∧ y ∈ U ∧
      ContDiffOn ℝ 1 (fun z ↦ (N z : E →L[ℝ] E)) U ∧
      ContDiffOn ℝ 1 (fun z ↦ ((N z).symm : E →L[ℝ] E)) U ∧
      ∀ z ∈ U, N z = fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z := by
  rcases exists_contDiffAt_inverse_fderivWithin_ext_coord_change_of_mem_interior_source x x'
      hy with ⟨N, hN, hNinv, hEq⟩
  rcases hN.contDiffOn le_rfl (by simp) with ⟨V, hV, hNV⟩
  rcases hNinv.contDiffOn le_rfl (by simp) with ⟨Vinv, hVinv, hNinvVinv⟩
  have hEq' : {z | N z = fderivWithin ℝ
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source z} ∈ 𝓝 y := hEq
  rcases mem_nhds_iff.mp (inter_mem hV (inter_mem hVinv hEq')) with ⟨U, hU, hUopen, hyU⟩
  refine ⟨N, U, hUopen, hyU, hNV.mono (fun z hz ↦ (hU hz).1),
    hNinvVinv.mono (fun z hz ↦ (hU hz).2.1), fun z hz ↦ (hU hz).2.2⟩

/-- Compact interior support admits a finite open cover on whose members the transition
derivative has a chosen `C¹` inverse-equivalence representation.  This is the finite smooth
coefficient-patch input for a later partition-of-unity argument; no partition, bounds, or
weak-derivative transport is asserted here. -/
theorem exists_finset_open_contDiffOn_inverse_fderivWithin_ext_coord_change_cover
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {K : Set E}
    (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∃ N : ∀ _ : K, E → E ≃L[ℝ] E, ∃ U : K → Set E, ∃ t : Finset K,
      (∀ y : K, IsOpen (U y) ∧ (y : E) ∈ U y ∧
        ContDiffOn ℝ 1 (fun z ↦ (N y z : E →L[ℝ] E)) (U y) ∧
        ContDiffOn ℝ 1 (fun z ↦ ((N y z).symm : E →L[ℝ] E)) (U y) ∧
        ∀ z ∈ U y, N y z = fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) ∧
      K ⊆ ⋃ y ∈ t, U y := by
  choose N U hUopen hyU hN hNinv hEq using fun y : K ↦
    exists_open_contDiffOn_inverse_fderivWithin_ext_coord_change_of_mem_interior_source x x'
      (hKsource y.2)
  rcases hK.elim_nhds_subcover' (fun y hy ↦ U ⟨y, hy⟩)
      (fun y hy ↦ (hUopen ⟨y, hy⟩).mem_nhds (hyU ⟨y, hy⟩)) with ⟨t, ht⟩
  exact ⟨N, U, t, fun y ↦ ⟨hUopen y, hyU y, hN y, hNinv y, hEq y⟩, ht⟩

/-- For the smooth geometry of Paper 1, the inverse of the canonical transition derivative is
smooth on the actual interior overlap.  This is stated for Mathlib's total operator-valued
`ContinuousLinearMap.inverse`; every derivative on this set is invertible, so no artificial
value of that total function is used there. -/
theorem contDiffOn_map_inverse_fderivWithin_ext_coord_change_interior
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] (x x' : M) :
    ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fun z ↦ ContinuousLinearMap.inverse
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z))
      (interior ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  have hderiv : ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fderivWithin ℝ
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source)
      ((extChartAt I x').symm.trans (extChartAt I x)).source :=
    (contDiffOn_ext_coord_change (I := I) (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) x x').fderivWithin
      (uniqueDiffOn_ext_coord_change_source (I := I) x x') (by simp)
  rw [IsOpen.contDiffOn_iff isOpen_interior]
  intro z hz
  have hsource : ((extChartAt I x').symm.trans (extChartAt I x)).source ∈ 𝓝 z :=
    mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset
  exact (isInvertible_fderivWithin_ext_coord_change (I := I) (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) (by simp) x x'
      (interior_subset hz)).contDiffAt_map_inverse.comp z
    ((hderiv z (interior_subset hz)).contDiffAt hsource)

/-- Applying the smooth inverse transition derivative to a fixed direction gives the smooth
point-dependent direction required by the overlap weak-pairing calculation.  This still does
not establish its finite-coordinate expansion or any integrability estimate. -/
theorem contDiffOn_apply_map_inverse_fderivWithin_ext_coord_change_interior
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] (x x' : M) (w : E) :
    ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fun z ↦ ContinuousLinearMap.inverse
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)
      (interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :=
  (contDiffOn_map_inverse_fderivWithin_ext_coord_change_interior x x').clm_apply contDiffOn_const

/-- Every coordinate of the smooth inverse-differential direction is smooth.  The basis is
arbitrary, but finite-dimensionality turns each unbundled coordinate functional into a continuous
linear map before using the ordinary smooth-composition theorem. -/
theorem contDiffOn_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) (x x' : M) (w : E) :
    ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fun z ↦ b.coord i
      (ContinuousLinearMap.inverse
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w))
      (interior ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  let c : E →L[ℝ] ℝ := (b.coord i).mkContinuousOfExistsBound (by
    rcases SemilinearMapClass.bound_of_continuous (b.coord i)
        (b.coord i).continuous_of_finiteDimensional with ⟨C, -, hC⟩
    exact ⟨C, hC⟩)
  let V : E → E := fun z ↦ ContinuousLinearMap.inverse
    (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source z) w
  have hV := contDiffOn_apply_map_inverse_fderivWithin_ext_coord_change_interior (I := I) x x' w
  have hcomp : ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (c ∘ V)
      (interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :=
    ContDiffOn.continuousLinearMap_comp c hV
  have heq : c ∘ V = fun z ↦ b.coord i (V z) := by
    funext z
    simp [c]
  exact heq ▸ hcomp

/-- The smooth inverse-differential direction has its exact finite expansion in every finite
basis.  Together with the preceding coordinate theorem, this supplies the algebraic and
regularity part of the variable-vector-field input; it supplies no localization or estimates. -/
theorem sum_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {z : E} (_hz : z ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∑ i, b.coord i (ContinuousLinearMap.inverse
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) w) • b i =
      ContinuousLinearMap.inverse
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w := by
  simpa only [Module.Basis.coord_apply] using b.sum_repr
    (ContinuousLinearMap.inverse
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)

/-- **Classical first-order pullback on an honest overlap.**  For a `C¹` scalar test function,
the derivative of its composition with the transition map is the expected composition of the
test derivative with the transition derivative.  The derivative of the transition is still the
canonical `fderivWithin` on the (possibly boundary/corner) overlap.  This is a classical chain
rule only: it does not transport a weak derivative or an `L²` norm. -/
theorem fderivWithin_comp_ext_coord_change {n : WithTop ℕ∞} [IsManifold I n M] (hn : n ≠ 0)
    (x x' : M) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {y : E}
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    fderivWithin ℝ
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))
        ((extChartAt I x').symm.trans (extChartAt I x)).source y =
      (fderiv ℝ φ
          ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)).comp
        (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) := by
  have hφd : HasFDerivAt φ
      (fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y))
      ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) :=
    (hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have htrans := hasFDerivWithinAt_ext_coord_change (I := I) (n := n) hn x x' y hy
  have hcomp := HasFDerivWithinAt.comp y hφd.hasFDerivWithinAt htrans
    (mapsTo_univ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) _)
  exact hcomp.fderivWithin
    (uniqueDiffOn_ext_coord_change_source (I := I) x x' y hy)

/-- A smooth Euclidean test remains smooth when pulled back by an extended-chart transition,
on the actual source of that transition.  This is deliberately an `On` statement: extending the
pullback by zero across the overlap boundary, and transporting weak derivatives, require further
work. -/
theorem contDiffOn_comp_ext_coord_change {n : WithTop ℕ∞} [IsManifold I n M]
    (x x' : M) {φ : E → ℝ} (hφ : ContDiff ℝ n φ) :
    ContDiffOn ℝ n (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))
      ((extChartAt I x').symm.trans (extChartAt I x)).source :=
  hφ.comp_contDiffOn (contDiffOn_ext_coord_change (I := I) (n := n) x x')

/-- A scalar function which is smooth on an open set and whose topological support stays inside
that set is globally smooth: outside the support it is locally zero.  This is the extension-by-zero
mechanism available for tests compactly contained in an overlap; it deliberately requires an open
set and therefore cannot by itself erase the boundary/corner part of an extended-chart source. -/
theorem contDiff_of_contDiffOn_of_tsupport_subset {n : WithTop ℕ∞} {f : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hsupp : tsupport f ⊆ U) :
    ContDiff ℝ n f := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hy)
  · have hytsupp : y ∉ tsupport f := fun hy' ↦ hy (hsupp hy')
    have hzero : f =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hytsupp] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero

/-- A compact subset of an open Euclidean set admits a global smooth cutoff equal to `1` on that
compact set and with topological support still in the open set.  The compact buffer is produced
before applying the smooth Urysohn theorem, so the conclusion concerns `tsupport`, not merely
the ordinary support. -/
theorem exists_contDiff_cutoff_one_on_compact_subset_open
    [FiniteDimensional ℝ E] {U K : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧ ∀ z ∈ K, χ z = 1 := by
  rcases exists_compact_closed_between hK hU hKU with ⟨L, hLc, hLclosed, hKL, hLU⟩
  rcases exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E)) hK.isClosed hKL
      (n := (⊤ : ℕ∞)) with ⟨χ, hχone, hχzero, -⟩
  have hsupport : Function.support (χ : E → ℝ) ⊆ L := by
    intro z hz
    by_contra hzL
    exact hz (hχzero z hzL)
  have hχsupp : tsupport (χ : E → ℝ) ⊆ L := closure_minimal hsupport hLclosed
  refine ⟨χ, χ.contMDiff.contDiff, HasCompactSupport.intro hLc hχzero,
    hχsupp.trans hLU, hχone, fun z hz ↦ hχone.self_of_nhdsSet z hz⟩

/-- A compact subset of the interior overlap admits a global smooth cutoff equal to `1` on that
compact set and with topological support still inside the interior overlap.  This is the
extended-chart specialization of `exists_contDiff_cutoff_one_on_compact_subset_open`. -/
theorem exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change
    [FiniteDimensional ℝ E] (x x' : M) {K : Set E} (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∃ χ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧
      ∀ z ∈ K, χ z = 1 := by
  exact exists_contDiff_cutoff_one_on_compact_subset_open hK isOpen_interior hKsource

/-- The interior-overlap cutoff can moreover be chosen with vanishing ordinary derivative on
the compact set.  This follows from its retained neighbourhood equality to `1`, not from a
pointwise equality alone, and is the cutoff fact needed before differentiating localized weak
integrands. -/
theorem exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change_fderiv_eq_zero
    [FiniteDimensional ℝ E] (x x' : M) {K : Set E} (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∃ χ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧
      ∀ z ∈ K, χ z = 1 ∧ fderiv ℝ χ z = 0 := by
  rcases exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change x x'
      hK hKsource with ⟨χ, hχ, hχc, hχsupp, hχone, hχK⟩
  refine ⟨χ, hχ, hχc, hχsupp, hχone, fun z hz ↦ ⟨hχK z hz, ?_⟩⟩
  have hχonez : χ =ᶠ[𝓝 z] fun _ : E ↦ (1 : ℝ) :=
    eventually_nhdsSet_iff_forall.mp hχone z hz
  rw [hχonez.fderiv_eq]
  exact fderiv_const_apply (1 : ℝ)

/-- A globally smooth cutoff whose topological support stays in the interior overlap turns an
inverse-differential coordinate into a globally smooth coefficient.  This uses the existing
extension-by-zero lemma only after the support condition has been exhibited explicitly. -/
theorem contDiffOn_coord_apply_fderivWithin_ext_coord_change_interior
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) (x x' : M) (w : E) :
    ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fun z ↦ b.coord i
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z w))
      (interior ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  let c : E →L[ℝ] ℝ := (b.coord i).mkContinuousOfExistsBound (by
    rcases SemilinearMapClass.bound_of_continuous (b.coord i)
        (b.coord i).continuous_of_finiteDimensional with ⟨C, -, hC⟩
    exact ⟨C, hC⟩)
  let V : E → E := fun z ↦ fderivWithin ℝ
    (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
    ((extChartAt I x').symm.trans (extChartAt I x)).source z w
  have hderiv : ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fderivWithin ℝ
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source)
      (interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :=
    ((contDiffOn_ext_coord_change (I := I)
      (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) x x').fderivWithin
      (uniqueDiffOn_ext_coord_change_source (I := I) x x') (by simp)).mono interior_subset
  have hV : ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) V
      (interior ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
    simpa only [V] using hderiv.clm_apply contDiffOn_const
  have hcomp : ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (c ∘ V)
      (interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :=
    ContDiffOn.continuousLinearMap_comp c hV
  have heq : c ∘ V = fun z ↦ b.coord i (V z) := by
    funext z
    simp [c]
  exact heq ▸ hcomp

/-- A compactly localized coordinate of the derivative of an extended-chart transition is
globally smooth.  Applying this theorem to the reverse transition produces the target-side
coefficient for a transported first weak witness; the identification with the direct inverse
derivative is deliberately left to
`inverse_fderivWithin_ext_coord_change_eq_fderivWithin_symm`. -/
theorem contDiff_mul_coord_apply_fderivWithin_ext_coord_change
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) (x x' : M) (w : E)
    {χ : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    (hχsupp : tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fun z ↦ χ z * b.coord i
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z w)) := by
  apply contDiff_of_contDiffOn_of_tsupport_subset isOpen_interior
  · exact hχ.contDiffOn.mul
      (contDiffOn_coord_apply_fderivWithin_ext_coord_change_interior b i x x' w)
  · exact tsupport_mul_subset_left.trans hχsupp

/-- A globally smooth cutoff whose topological support stays in the interior overlap turns an
inverse-differential coordinate into a globally smooth coefficient.  This uses the existing
extension-by-zero lemma only after the support condition has been exhibited explicitly. -/
theorem contDiff_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) (x x' : M) (w : E)
    {χ : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    (hχsupp : tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fun z ↦ χ z * b.coord i
      (ContinuousLinearMap.inverse
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) := by
  apply contDiff_of_contDiffOn_of_tsupport_subset isOpen_interior
  · exact hχ.contDiffOn.mul
      (contDiffOn_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior b i x x' w)
  · exact tsupport_mul_subset_left.trans hχsupp

/-- A compactly localized Jacobian times an inverse-differential coordinate is globally smooth.
This is the exact coefficient shape needed to apply the source weak formula after inserting the
Jacobian density.  The cutoff support remains in the interior overlap, so no smoothness is
asserted across its boundary; this theorem alone does not change variables or construct the
target-chart weak witness. -/
theorem contDiff_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) (x x' : M) (w : E)
    {χ : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    (hχsupp : tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fun z ↦ χ z *
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
      b.coord i (ContinuousLinearMap.inverse
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) := by
  apply contDiff_of_contDiffOn_of_tsupport_subset isOpen_interior
  · exact (hχ.contDiffOn.mul
      (contDiffOn_abs_det_fderivWithin_ext_coord_change_interior x x')).mul
      (contDiffOn_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior b i x x' w)
  · exact (tsupport_mul_subset_left.trans tsupport_mul_subset_left).trans hχsupp

/-- The finite source Jacobian-correction coefficient obtained by differentiating the localized
Jacobian-times-inverse-direction factors is smooth.  This is only the source-side coefficient:
passing its inverse-Jacobian pullback to the target remains a separate quotient/transition step. -/
theorem contDiff_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {χ : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    (hχsupp : tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fun y ↦ ∑ i,
      fderiv ℝ (fun z ↦ χ z * |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)) := by
  classical
  apply ContDiff.sum
  intro i _
  exact ((contDiff_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
    b i x x' w hχ hχsupp).fderiv_right (by simp)).clm_apply contDiff_const

/-- The localized source Jacobian-correction coefficient is smooth after pullback by the honest
inverse transition on its exact target overlap.  No inverse-Jacobian quotient is inserted here;
that additional nonvanishing/smoothness step remains explicit. -/
theorem contDiffOn_comp_inverse_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {χ : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    (hχsupp : tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) ((fun y ↦ ∑ i,
      fderiv ℝ (fun z ↦ χ z * |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)) ∘
      (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm))
      ((extChartAt I x).symm.trans (extChartAt I x')).source := by
  exact contDiffOn_comp_ext_coord_change (I := I) x' x
      (contDiff_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
        b x x' w hχ hχsupp)

/-- The localized smooth coordinates reconstruct exactly the localized inverse-differential
direction.  The equality is pointwise; later weak transport must separately discharge the
integrability premises for this particular cutoff. -/
theorem sum_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    (χ : E → ℝ) {z : E}
    (_hz : z ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ∑ i, (χ z * b.coord i (ContinuousLinearMap.inverse
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) • b i =
      χ z • ContinuousLinearMap.inverse
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w := by
  simpa only [Finset.smul_sum, smul_smul, Module.Basis.coord_apply] using congrArg (fun q : E ↦
    χ z • q) (b.sum_repr (ContinuousLinearMap.inverse
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) w))

/-- On the unit region of an interior-overlap cutoff, the derivative of a localized
inverse-differential coordinate has no cutoff correction.  Both `χ z = 1` and
`fderiv χ z = 0` are explicit hypotheses: the latter cannot be recovered from a pointwise
cutoff equality. -/
theorem fderiv_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) (x x' : M) (w : E)
    {χ : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    {z : E} (hz : z ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hχz : χ z = 1) (hχderiv : fderiv ℝ χ z = 0) (v : E) :
    fderiv ℝ (fun y ↦ χ y * b.coord i (ContinuousLinearMap.inverse
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z v =
      fderiv ℝ (fun y ↦ b.coord i (ContinuousLinearMap.inverse
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z v := by
  let c : E → ℝ := fun y ↦ b.coord i (ContinuousLinearMap.inverse
    (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)
  have hc : DifferentiableAt ℝ c z := by
    have hcc : ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) c z := by
      simpa only [c] using
        (contDiffOn_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior b i x x' w
          z hz).contDiffAt (isOpen_interior.mem_nhds hz)
    exact hcc.differentiableAt (by simp)
  have hχdiff : DifferentiableAt ℝ χ z := hχ.differentiable (by simp) z
  have hprod := (hχdiff.hasFDerivAt.mul hc.hasFDerivAt).fderiv
  change fderiv ℝ (χ * c) z v = fderiv ℝ c z v
  have happly := congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hprod
  simpa [hχz, hχderiv] using happly

/-- On the unit region of an interior-overlap cutoff, localization does not alter the derivative
of the Jacobian-weighted inverse-differential coefficient.  The proof uses the actual smooth
absolute Jacobian and the vanishing cutoff derivative; it retains the Jacobian derivative within
the unlocalized coefficient rather than suppressing it. -/
theorem fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) (x x' : M) (w : E)
    {χ : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    {z : E} (hz : z ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hχz : χ z = 1) (hχderiv : fderiv ℝ χ z = 0) (v : E) :
    fderiv ℝ (fun y ↦ χ y *
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
      b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z v =
      fderiv ℝ (fun y ↦
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z v := by
  let A : E → ℝ := fun y ↦
    |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
    b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)
  have hA : DifferentiableAt ℝ A z := by
    have hAc : ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) A z := by
      simpa only [A] using
        ((contDiffOn_abs_det_fderivWithin_ext_coord_change_interior (I := I) x x').mul
          (contDiffOn_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior
            b i x x' w) z hz).contDiffAt (isOpen_interior.mem_nhds hz)
    exact hAc.differentiableAt (by simp)
  have hχdiff : DifferentiableAt ℝ χ z := hχ.differentiable (by simp) z
  have hprod := (hχdiff.hasFDerivAt.mul hA.hasFDerivAt).fderiv
  have hfinal : fderiv ℝ (χ * A) z v = fderiv ℝ A z v := by
    have happly := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hprod
    simpa [hχz, hχderiv] using happly
  change fderiv ℝ (fun y ↦ χ y * A y) z v = fderiv ℝ A z v at hfinal
  simpa only [A, mul_assoc] using hfinal

/-- On the unit region of a source cutoff, the entire finite differentiated
Jacobian-inverse-direction coefficient agrees with its unlocalized form.  This is a pointwise
coefficient identity only, not yet a target quotient or weak-witness statement. -/
theorem sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {χ : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    {z : E} (hz : z ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hχz : χ z = 1) (hχderiv : fderiv ℝ χ z = 0) :
    (∑ i, fderiv ℝ (fun y ↦ χ y * |(fderivWithin ℝ
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
      b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i)) =
      ∑ i, fderiv ℝ (fun y ↦ |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i) := by
  apply Finset.sum_congr rfl
  intro i _
  exact fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on
    b i x x' w hχ hz hχz hχderiv (b i)

/-- At an interior target-overlap point, a source cutoff which is one with zero derivative at
the inverse image leaves the literal inverse-Jacobian correction quotient unchanged.  This is a
pointwise target formula only; it does not yet identify derivatives of the quotient. -/
theorem div_abs_det_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on_inverse
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {χ : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    {z : E} (hz : z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hzint : z ∈ interior (range I))
    (hχz : χ (((extChartAt I x').symm.trans (extChartAt I x)).symm z) = 1)
    (hχderiv : fderiv ℝ χ (((extChartAt I x').symm.trans (extChartAt I x)).symm z) = 0) :
    (∑ i, fderiv ℝ (fun y ↦ χ y * |(fderivWithin ℝ
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
      b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w))
      (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i)) /
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det| =
      (∑ i, fderiv ℝ (fun y ↦ |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w))
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i)) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det| := by
  have hinv : ((extChartAt I x').symm.trans (extChartAt I x)).symm z ∈
      interior ((extChartAt I x').symm.trans (extChartAt I x)).source := by
    apply mem_interior_ext_coord_change_source_of_mem_interior_range x x'
      (((extChartAt I x').symm.trans (extChartAt I x)).symm.map_source (by
        simpa only [PartialEquiv.symm_source] using hz))
    have hzGsource : z ∈ ((extChartAt I x).symm.trans (extChartAt I x')).source := by
      change z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).symm.source
      simpa only [PartialEquiv.symm_source] using hz
    have hzGint := (mem_interior_range_ext_coord_change_iff x' x hzGsource).mp hzint
    simpa only [PartialEquiv.trans_symm_eq_symm_trans_symm, PartialEquiv.symm_symm] using hzGint
  rw [sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on
    b x x' w hχ hinv hχz hχderiv]

/-- On a compact interior target piece, the source-localized Jacobian correction quotient used
by the weak product witness agrees pointwise with the literal target quotient.  This aligns the
function slot only; it deliberately makes no claim about the derivative of that quotient. -/
theorem jacobian_correction_quotient_localized_eq_on_inverse
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {χ : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    {K : Set E}
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I))
    (hχK : ∀ z ∈ K, χ (((extChartAt I x').symm.trans (extChartAt I x)).symm z) = 1 ∧
      fderiv ℝ χ (((extChartAt I x').symm.trans (extChartAt I x)).symm z) = 0) :
    ∀ z ∈ K,
      (((fun y ↦ ∑ i, fderiv ℝ (fun q ↦ χ q * |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source q).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source q) w)) y (b i)) ∘
        (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)) z /
        ((fun y ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) ∘
          (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)) z =
      (∑ i, fderiv ℝ (fun y ↦ |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w))
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i)) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) := by
  intro z hz
  have hcomp : (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm) z =
      ((extChartAt I x').symm.trans (extChartAt I x)).symm z := by
    change ((extChartAt I x).symm.trans (extChartAt I x')) z =
      ((extChartAt I x').symm.trans (extChartAt I x)).symm z
    rfl
  dsimp only [Function.comp_apply]
  change (extChartAt I x') ((extChartAt I x).symm z) =
    ((extChartAt I x').symm.trans (extChartAt I x)).symm z at hcomp
  rw [hcomp]
  exact div_abs_det_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on_inverse
    b x x' w hχ (hKtarget hz) (hKint hz) (hχK z hz).1 (hχK z hz).2

/-- The full Jacobian-weighted weak integrand is unchanged by the interior cutoff on its unit
region.  In particular, the derivative of the Jacobian remains explicit in the unlocalized
term; only the cutoff derivative disappears. -/
theorem sum_localized_jacobian_inverse_weak_integrand_eq_on
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {χ f : E → ℝ} {g : ι → E → ℝ}
    (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    {z : E} (hz : z ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hχz : χ z = 1) (hχderiv : fderiv ℝ χ z = 0) :
    ∑ i, ((χ z * |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
      b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) * g i z + f z *
      fderiv ℝ (fun y ↦ χ y * |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i)) =
      ∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w) * g i z + f z *
        fderiv ℝ (fun y ↦ |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on
    b i x x' w hχ hz hχz hχderiv]
  simp [hχz]

/-- The finite coordinate divergence correction for a localized inverse-differential direction
has no cutoff contribution on the unit region.  This is the exact sum of the preceding
pointwise product-rule cancellations; it remains a pointwise algebraic identity, not an
integration-by-parts or chart-transport theorem. -/
theorem sum_fderiv_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {χ : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    {z : E} (hz : z ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hχz : χ z = 1) (hχderiv : fderiv ℝ χ z = 0) :
    ∑ i, fderiv ℝ (fun y ↦ χ y * b.coord i (ContinuousLinearMap.inverse
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i) =
      ∑ i, fderiv ℝ (fun y ↦ b.coord i (ContinuousLinearMap.inverse
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i) := by
  apply Finset.sum_congr rfl
  intro i _
  exact fderiv_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on b i x x' w hχ
    hz hχz hχderiv (b i)

/-- On the unit region of the cutoff, the complete localized weak-derivative integrand agrees
with the unlocalized inverse-differential integrand.  This combines the coefficient equality and
the finite divergence-correction cancellation pointwise only; it does not yet restrict an
integral to that region or make a chart-transport claim. -/
theorem sum_localized_inverse_weak_integrand_eq_on
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {χ f : E → ℝ} {g : ι → E → ℝ}
    (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    {z : E} (hz : z ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hχz : χ z = 1) (hχderiv : fderiv ℝ χ z = 0) :
    ∑ i, ((χ z * b.coord i (ContinuousLinearMap.inverse
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) * g i z + f z *
      fderiv ℝ (fun y ↦ χ y * b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i)) =
      ∑ i, (b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) w) * g i z + f z *
      fderiv ℝ (fun y ↦ b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i)) := by
  calc
    ∑ i, ((χ z * b.coord i (ContinuousLinearMap.inverse
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) * g i z + f z *
        fderiv ℝ (fun y ↦ χ y * b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i)) =
      ∑ i, (b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) w) * g i z + f z *
        fderiv ℝ (fun y ↦ χ y * b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [hχz]
    _ = (∑ i, b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) w) * g i z) + f z *
        ∑ i, fderiv ℝ (fun y ↦ χ y * b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∑ i, b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) w) * g i z) + f z *
        ∑ i, fderiv ℝ (fun y ↦ b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i) := by
        rw [sum_fderiv_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on
          b x x' w hχ hz hχz hχderiv]
    _ = ∑ i, (b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source z) w) * g i z + f z *
        fderiv ℝ (fun y ↦ b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) z (b i)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- A compact interior overlap admits the genuine raw-Haar weak pairing for its localized
inverse-differential direction.  This constructs the cutoff and the global smooth coefficient
functions, while raw `L²` witnesses discharge all integrability requirements.  It remains an
identity in the source chart; no nonlinear pullback or weighted transport is claimed. -/
theorem exists_integral_fderiv_apply_localized_inverse_fderivWithin_ext_coord_change
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) {K : Set E} (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    {f phi : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, WeakDeriv.HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hphi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) phi)
    (hphic : HasCompactSupport phi) :
    ∃ χ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧
        ∫ y, f y * fderiv ℝ phi y (∑ i, (χ y * b.coord i
          (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) • b i) ∂μ =
        -∫ y, (∑ i, ((χ y * b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) * g i y + f y *
          fderiv ℝ (fun z ↦ χ z * b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) * phi y ∂μ ∧
      ∀ z ∈ K, χ z = 1 := by
  rcases exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change x x'
      hK hKsource with ⟨χ, hχ, hχc, hχsupp, hχone, hχK⟩
  refine ⟨χ, hχ, hχc, hχsupp, hχone, ?_, hχK⟩
  apply WeakDeriv.integral_fderiv_apply_smooth_vectorField_of_memLp hweak hf hg ?_ hphi hphic
  intro i
  exact contDiff_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change b i x x' w hχ hχsupp

/-- A compact interior overlap admits the source weak integration-by-parts formula with the
actual absolute transition Jacobian inserted into its inverse-differential direction.  Every
coefficient is globally smooth only because it is localized by the interior cutoff.  This is the
precise density-aware source identity needed before applying the Haar change-of-variables theorem;
it is not yet a target-chart weak derivative statement. -/
theorem exists_integral_fderiv_apply_localized_jacobian_inverse_fderivWithin_ext_coord_change
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) {K : Set E} (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    {f phi : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, WeakDeriv.HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hphi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) phi)
    (hphic : HasCompactSupport phi) :
    ∃ χ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧
        ∫ y, f y * fderiv ℝ phi y (∑ i, (χ y *
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) • b i) ∂μ =
        -∫ y, (∑ i, ((χ y *
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) * g i y + f y *
          fderiv ℝ (fun z ↦ χ z *
            |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) * phi y ∂μ ∧
      ∀ z ∈ K, χ z = 1 := by
  rcases exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change x x'
      hK hKsource with ⟨χ, hχ, hχc, hχsupp, hχone, hχK⟩
  refine ⟨χ, hχ, hχc, hχsupp, hχone, ?_, hχK⟩
  apply WeakDeriv.integral_fderiv_apply_smooth_vectorField_of_memLp hweak hf hg ?_ hphi hphic
  intro i
  exact contDiff_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
    b i x x' w hχ hχsupp

/-- On a compact interior overlap, the actual Jacobian weak correction times a smooth test is
a.e.-strongly measurable.  The proof first localizes the transition coefficients by a cutoff and
then uses their pointwise agreement on the test support.  Thus this is a source-chart
measurability statement; it does not claim target measurability or an `L²` transport result. -/
theorem aestronglyMeasurable_jacobian_inverse_weak_correction_mul_of_tsupport_subset
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) {K : Set E} (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    {f phi : E → ℝ} {g : ι → E → ℝ}
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hphi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) phi) (hphiK : tsupport phi ⊆ K) :
    AEStronglyMeasurable (fun y ↦
      (∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
          fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) * phi y) μ := by
  rcases exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change x x'
      hK hKsource with ⟨χ, hχ, hχc, hχsupp, hχone, hχK⟩
  have hχderiv : ∀ z ∈ K, fderiv ℝ χ z = 0 := by
    intro z hz
    have hχonez : χ =ᶠ[𝓝 z] fun _ : E ↦ (1 : ℝ) :=
      eventually_nhdsSet_iff_forall.mp hχone z hz
    rw [hχonez.fderiv_eq]
    exact fderiv_const_apply (1 : ℝ)
  have hlocal : AEStronglyMeasurable (fun y ↦
      (∑ i, ((χ y * |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) * g i y + f y *
          fderiv ℝ (fun z ↦ χ z * |(fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) * phi y) μ :=
    WeakDeriv.aestronglyMeasurable_smooth_vectorField_correction_mul hf hg
      (fun i ↦ contDiff_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
        b i x x' w hχ hχsupp) hphi
  refine hlocal.congr (.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ K
  · rw [sum_localized_jacobian_inverse_weak_integrand_eq_on b x x' w hχ
      (hKsource hy) (hχK y hy) (hχderiv y hy)]
  · have hphizero : phi y = 0 := by
      by_contra hphiy
      exact hy (hphiK (subset_tsupport phi hphiy))
    simp [hphizero]

/-- The complete Jacobian inverse-chart correction, multiplied by a smooth test supported in a
compact interior overlap, is `L²` on the raw source Haar measure.  The cutoff is used only to
make its coefficient and derivative globally smooth before applying the finite vector-field
estimate; this does not assert `L²` for the untested correction or for a target witness. -/
theorem memLp_jacobian_inverse_weak_correction_mul_of_tsupport_subset
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) {K : Set E} (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    {f phi : E → ℝ} {g : ι → E → ℝ}
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hphi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) phi) (hphiK : tsupport phi ⊆ K) :
    MemLp (fun y ↦
      (∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
          fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) * phi y) 2 μ := by
  rcases exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change x x'
      hK hKsource with ⟨χ, hχ, hχc, hχsupp, hχone, hχK⟩
  have hχderiv : ∀ z ∈ K, fderiv ℝ χ z = 0 := by
    intro z hz
    have hχonez : χ =ᶠ[𝓝 z] fun _ : E ↦ (1 : ℝ) :=
      eventually_nhdsSet_iff_forall.mp hχone z hz
    rw [hχonez.fderiv_eq]
    exact fderiv_const_apply (1 : ℝ)
  have hphic : HasCompactSupport phi :=
    hK.of_isClosed_subset (isClosed_tsupport _) hphiK
  have hlocal : MemLp (fun y ↦
      (∑ i, ((χ y * |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) * g i y + f y *
          fderiv ℝ (fun z ↦ χ z * |(fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
              (extChartAt I x)).source z).det| * b.coord i
            (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
              ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
                (extChartAt I x)).source z) w)) y (b i))) * phi y) 2 μ :=
    WeakDeriv.memLp_smooth_vectorField_correction_mul hf hg
      (fun i ↦ contDiff_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
        b i x x' w hχ hχsupp) hphi hphic
  refine hlocal.congr_norm
    (aestronglyMeasurable_jacobian_inverse_weak_correction_mul_of_tsupport_subset
      b x x' w hK hKsource hf hg hphi hphiK) (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ K
  · rw [sum_localized_jacobian_inverse_weak_integrand_eq_on b x x' w hχ
      (hKsource hy) (hχK y hy) (hχderiv y hy)]
  · have hphizero : phi y = 0 := by
      by_contra hphiy
      exact hy (hphiK (subset_tsupport phi hphiy))
    simp [hphizero]

/-- A smooth test supported in a compact interior overlap removes the auxiliary cutoff from the
localized raw-Haar weak pairing.  The conclusion is still entirely a source-chart identity: it
does not perform the nonlinear change of variables or identify a target-chart weak derivative. -/
theorem integral_fderiv_apply_inverse_fderivWithin_ext_coord_change_of_tsupport_subset
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) {K : Set E} (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    {f phi : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, WeakDeriv.HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hphi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) phi)
    (hphic : HasCompactSupport phi) (hphiK : tsupport phi ⊆ K) :
    ∫ y, f y * fderiv ℝ phi y (ContinuousLinearMap.inverse
      (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) ∂μ =
      -∫ y, (∑ i, (b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
        fderiv ℝ (fun z ↦ b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) * phi y ∂μ := by
  rcases exists_integral_fderiv_apply_localized_inverse_fderivWithin_ext_coord_change
      b x x' w hK hKsource hweak hf hg hphi hphic with
    ⟨χ, hχ, hχc, hχsupp, hχone, hlocal, hχK⟩
  have hχderiv : ∀ z ∈ K, fderiv ℝ χ z = 0 := by
    intro z hz
    have hχonez : χ =ᶠ[𝓝 z] fun _ : E ↦ (1 : ℝ) :=
      eventually_nhdsSet_iff_forall.mp hχone z hz
    rw [hχonez.fderiv_eq]
    exact fderiv_const_apply (1 : ℝ)
  have hleft :
      ∫ y, f y * fderiv ℝ phi y (ContinuousLinearMap.inverse
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) ∂μ =
        ∫ y, f y * fderiv ℝ phi y (∑ i, (χ y * b.coord i
          (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) • b i) ∂μ := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only
    by_cases hy : y ∈ K
    · rw [sum_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior b x x' w χ
        (hKsource hy), hχK y hy]
      simp
    · have hytsupp : y ∉ tsupport phi := fun hy' ↦ hy (hphiK hy')
      simp [fderiv_of_notMem_tsupport ℝ hytsupp]
  have hright :
      ∫ y, (∑ i, ((χ y * b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) * g i y + f y *
        fderiv ℝ (fun z ↦ χ z * b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) * phi y ∂μ =
      ∫ y, (∑ i, (b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
        fderiv ℝ (fun z ↦ b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) * phi y ∂μ := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only
    by_cases hy : y ∈ K
    · rw [sum_localized_inverse_weak_integrand_eq_on b x x' w hχ (hKsource hy)
        (hχK y hy) (hχderiv y hy)]
    · have hphizero : phi y = 0 := by
        by_contra hphiy
        exact hy (hphiK (subset_tsupport phi hphiy))
      simp [hphizero]
  calc
    ∫ y, f y * fderiv ℝ phi y (ContinuousLinearMap.inverse
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) ∂μ =
        ∫ y, f y * fderiv ℝ phi y (∑ i, (χ y * b.coord i
          (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) • b i) ∂μ := hleft
    _ = -∫ y, (∑ i, ((χ y * b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w)) * g i y + f y *
        fderiv ℝ (fun z ↦ χ z * b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) * phi y ∂μ := hlocal
    _ = _ := congrArg Neg.neg hright

/-- A smooth test supported in a compact interior overlap also removes the auxiliary cutoff from
the Jacobian-weighted raw-Haar weak pairing.  The retained derivative of the Jacobian is part of
the displayed source correction term; this result does not yet change variables to the target
chart or construct its weak witness. -/
theorem integral_fderiv_apply_jacobian_inverse_fderivWithin_ext_coord_change_of_tsupport_subset
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) {K : Set E} (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    {f phi : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, WeakDeriv.HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hphi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) phi)
    (hphic : HasCompactSupport phi) (hphiK : tsupport phi ⊆ K) :
    ∫ y, f y * fderiv ℝ phi y
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| •
        ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
          ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) ∂μ =
      -∫ y, (∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| * b.coord i
          (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
              (extChartAt I x)).source y) w) * g i y + f y *
        fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| * b.coord i
            (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
              ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
                (extChartAt I x)).source z) w)) y (b i))) * phi y ∂μ := by
  rcases exists_integral_fderiv_apply_localized_jacobian_inverse_fderivWithin_ext_coord_change
      b x x' w hK hKsource hweak hf hg hphi hphic with
    ⟨χ, hχ, hχc, hχsupp, hχone, hlocal, hχK⟩
  have hχderiv : ∀ z ∈ K, fderiv ℝ χ z = 0 := by
    intro z hz
    have hχonez : χ =ᶠ[𝓝 z] fun _ : E ↦ (1 : ℝ) :=
      eventually_nhdsSet_iff_forall.mp hχone z hz
    rw [hχonez.fderiv_eq]
    exact fderiv_const_apply (1 : ℝ)
  have hleft :
      ∫ y, f y * fderiv ℝ phi y
        (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| •
          ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
              (extChartAt I x)).source y) w) ∂μ =
        ∫ y, f y * fderiv ℝ phi y (∑ i, (χ y *
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| * b.coord i
            (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
              ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
                (extChartAt I x)).source y) w)) • b i) ∂μ := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only
    by_cases hy : y ∈ K
    · rw [sum_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior b x x' w
        (fun z ↦ χ z * |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det|) (hKsource hy), hχK y hy]
      simp
    · have hytsupp : y ∉ tsupport phi := fun hy' ↦ hy (hphiK hy')
      simp [fderiv_of_notMem_tsupport ℝ hytsupp]
  have hright :
      ∫ y, (∑ i, ((χ y * |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| * b.coord i
          (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
              (extChartAt I x)).source y) w)) * g i y + f y *
        fderiv ℝ (fun z ↦ χ z * |(fderivWithin ℝ (↑(extChartAt I x) ∘
          ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
            (extChartAt I x)).source z).det| * b.coord i
          (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
              (extChartAt I x)).source z) w)) y (b i))) * phi y ∂μ =
      ∫ y, (∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| * b.coord i
          (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
              (extChartAt I x)).source y) w) * g i y + f y *
        fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| * b.coord i
            (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
              ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
                (extChartAt I x)).source z) w)) y (b i))) * phi y ∂μ := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only
    by_cases hy : y ∈ K
    · rw [sum_localized_jacobian_inverse_weak_integrand_eq_on b x x' w hχ
        (hKsource hy) (hχK y hy) (hχderiv y hy)]
    · have hphizero : phi y = 0 := by
        by_contra hphiy
        exact hy (hphiK (subset_tsupport phi hphiy))
      simp [hphizero]
  calc
    ∫ y, f y * fderiv ℝ phi y
        (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| •
          ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
              (extChartAt I x)).source y) w) ∂μ =
        ∫ y, f y * fderiv ℝ phi y (∑ i, (χ y *
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| * b.coord i
            (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
              ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
                (extChartAt I x)).source y) w)) • b i) ∂μ := hleft
    _ = -∫ y, (∑ i, ((χ y * |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| * b.coord i
          (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
              (extChartAt I x)).source y) w)) * g i y + f y *
        fderiv ℝ (fun z ↦ χ z * |(fderivWithin ℝ (↑(extChartAt I x) ∘
          ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
            (extChartAt I x)).source z).det| * b.coord i
          (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
              (extChartAt I x)).source z) w)) y (b i))) * phi y ∂μ := hlocal
    _ = _ := congrArg Neg.neg hright

/-- A transition-pulled test has a genuine global smooth extension by zero provided the
topological support of that specific indicator extension stays in the interior of the honest
source overlap.  The support condition is deliberately explicit: deriving it from a target test,
or crossing the boundary/corner part of the source, is separate work. -/
theorem contDiff_indicator_comp_ext_coord_change_of_tsupport_subset
    {n : WithTop ℕ∞} [IsManifold I n M] (x x' : M) {φ : E → ℝ}
    (hφ : ContDiff ℝ n φ)
    (hsupp : tsupport
      (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) ⊆
      interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ContDiff ℝ n
      (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) := by
  apply contDiff_of_contDiffOn_of_tsupport_subset isOpen_interior ?_ hsupp
  refine (contDiffOn_comp_ext_coord_change (I := I) (n := n) x x' hφ).congr_mono ?_
    interior_subset
  intro y hy
  simp only [indicator_of_mem hy]

/-- At an interior source point, the derivative of the literal zero extension of a transition
pullback is the ordinary chain-rule derivative.  The equality is local: the indicator agrees
with the composition on an open neighbourhood of that point.  No integral, weak identity, or
measure transport is used here. -/
theorem fderiv_indicator_comp_ext_coord_change_of_mem_interior_source
    [IsManifold I 1 M] (x x' : M) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    fderiv ℝ
        (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) y =
      (fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)).comp
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) := by
  have hqOn : ContDiffOn ℝ 1 (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))
      (interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :=
    (contDiffOn_comp_ext_coord_change (I := I) (n := 1) x x' hφ).mono interior_subset
  have hqAt := hqOn.contDiffAt (isOpen_interior.mem_nhds hy)
  have heq :
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) =ᶠ[𝓝 y]
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    simp only [indicator_of_mem hz]
  have hsource : ((extChartAt I x').symm.trans (extChartAt I x)).source ∈ 𝓝 y :=
    mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
  calc
    fderiv ℝ
        (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) y =
        fderiv ℝ (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y :=
      ((hqAt.differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq heq).fderiv
    _ = fderivWithin ℝ (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))
        ((extChartAt I x').symm.trans (extChartAt I x)).source y :=
      (fderivWithin_of_mem_nhds hsource).symm
    _ = _ := fderivWithin_comp_ext_coord_change (I := I) (n := 1) (by norm_num)
      x x' hφ (interior_subset hy)

set_option linter.unusedSectionVars false in
/-- On an interior overlap point, the classical second derivative of a pulled-back scalar has the
explicit chain-rule decomposition.  The transition is smooth on a neighbourhood supplied by the
interior hypothesis, so the formula uses ordinary Fréchet derivatives there.  This is the first
second-order overlap consumer; it does not transport weak representatives, cross the overlap
boundary, or identify the coordinate tensor with an invariant Hessian. -/
theorem fderiv_ext_coord_change_comp_second_apply_of_mem_interior_source
    [FiniteDimensional ℝ E] [IsManifold I 2 M] (x x' : M) {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (v w : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) z v) y w =
      fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)
          (fderiv ℝ (fun z ↦ fderiv ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z v) y w) +
        fderiv ℝ (fderiv ℝ φ)
          ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)
          (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y w)
          (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y v) := by
  let S := ((extChartAt I x').symm.trans (extChartAt I x)).source
  let T : E → E := ↑(extChartAt I x) ∘ ↑(extChartAt I x').symm
  have hsource : S ∈ 𝓝 y := by
    exact mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
  have hTOn : ContDiffOn ℝ 2 T S := by
    simpa only [T, S] using
      (contDiffOn_ext_coord_change (I := I) (n := 2) x x')
  have hT : ContDiffAt ℝ 2 T y := hTOn.contDiffAt hsource
  have hTd : DifferentiableAt ℝ T y := hT.differentiableAt (by norm_num)
  rcases mem_nhds_iff.mp hsource with ⟨V, hVS, hVopen, hyV⟩
  have hT_event : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 T z := by
    filter_upwards [hVopen.mem_nhds hyV] with z hz
    exact hTOn.contDiffAt (mem_of_superset (hVopen.mem_nhds hz) hVS)
  have hcomp : ∀ᶠ z in 𝓝 y, fderiv ℝ (φ ∘ T) z =
      (fderiv ℝ φ (T z)).comp (fderiv ℝ T z) := by
    filter_upwards [hT_event] with z hTz
    exact fderiv_comp (f := T) (x := z) (g := φ)
      ((hφ.differentiable (by norm_num)) (T z))
      (hTz.differentiableAt (by norm_num))
  have hφone : ContDiffAt ℝ 1 (fderiv ℝ φ) (T y) :=
    hφ.contDiffAt.fderiv_right (by norm_num)
  have hTone : ContDiffAt ℝ 1 (fderiv ℝ T) y :=
    hT.fderiv_right (by norm_num)
  have hc : DifferentiableAt ℝ (fun z ↦ fderiv ℝ φ (T z)) y :=
    (hφone.differentiableAt (by norm_num)).comp y hTd
  have hu : DifferentiableAt ℝ (fun z ↦ fderiv ℝ T z v) y :=
    ((hTone.clm_apply contDiffAt_const).differentiableAt (by norm_num))
  have hinner : fderiv ℝ (fun z ↦ fderiv ℝ T z v) y w =
      (fderiv ℝ (fderiv ℝ T) y w) v := by
    rw [fderiv_clm_apply]
    · simp
    · exact hTone.differentiableAt (by norm_num)
    · exact differentiableAt_const v
  have houter : fderiv ℝ (fun z ↦ fderiv ℝ φ (T z)) y =
      (fderiv ℝ (fderiv ℝ φ) (T y)).comp (fderiv ℝ T y) := by
    exact fderiv_comp (f := T) (x := y) (g := fderiv ℝ φ)
      (hφone.differentiableAt (by norm_num)) hTd
  have hresult : fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ T) z v) y w =
      fderiv ℝ φ (T y) (fderiv ℝ (fun z ↦ fderiv ℝ T z v) y w) +
        fderiv ℝ (fderiv ℝ φ) (T y) (fderiv ℝ T y w) (fderiv ℝ T y v) := by
    have heq : (fun z ↦ fderiv ℝ (φ ∘ T) z v) =ᶠ[𝓝 y]
        (fun z ↦ (fderiv ℝ φ (T z)) (fderiv ℝ T z v)) := by
      filter_upwards [hcomp] with z hz
      rw [hz]
      rfl
    rw [heq.fderiv_eq]
    rw [fderiv_clm_apply hc hu, houter]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
  simpa only [T] using hresult

/-- An interior target-overlap point in the interior model locus pulls back through the inverse
transition to the interior of the direct source overlap.  This is the pointwise geometry needed
to compose smooth source coefficients with the inverse transition before forming a local
inverse-Jacobian quotient. -/
theorem mem_interior_inverse_ext_coord_change_source_of_mem_interior_range
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (x x' : M) {z : E}
    (hz : z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hzint : z ∈ interior (range I)) :
    ((extChartAt I x').symm.trans (extChartAt I x)).symm z ∈
      interior ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  apply mem_interior_ext_coord_change_source_of_mem_interior_range x x'
    (((extChartAt I x').symm.trans (extChartAt I x)).symm.map_source (by
      simpa only [PartialEquiv.symm_source] using hz))
  have hzGsource : z ∈ ((extChartAt I x).symm.trans (extChartAt I x')).source := by
    change z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).symm.source
    simpa only [PartialEquiv.symm_source] using hz
  have hzGint := (mem_interior_range_ext_coord_change_iff x' x hzGsource).mp hzint
  simpa only [PartialEquiv.trans_symm_eq_symm_trans_symm, PartialEquiv.symm_symm] using hzGint

/-- A compact target piece inside the model interior admits a cutoff equal to one with vanishing
derivative there and supported simultaneously in the reverse-overlap interior and the model
interior.  This is the exact cutoff domain needed for a localized target Jacobian quotient. -/
theorem exists_contDiff_cutoff_one_on_compact_subset_interior_target_ext_coord_change_fderiv_eq_zero
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (x x' : M) {K : Set E} (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ η : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ interior ((extChartAt I x).symm.trans (extChartAt I x')).source ∩
        interior (range I) ∧ (∀ᶠ z in 𝓝ˢ K, η z = 1) ∧
      ∀ z ∈ K, η z = 1 ∧ fderiv ℝ η z = 0 := by
  have hKrev : K ⊆ interior ((extChartAt I x).symm.trans (extChartAt I x')).source := by
    intro z hz
    apply mem_interior_ext_coord_change_source_of_mem_interior_range x' x
    · change z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).symm.source
      simpa only [PartialEquiv.symm_source] using hKtarget hz
    · exact hKint hz
  rcases exists_contDiff_cutoff_one_on_compact_subset_open hK
      (isOpen_interior.inter isOpen_interior) (fun _ hz ↦ ⟨hKrev hz, hKint hz⟩)
      with ⟨η, hη, hηc, hηsupp, hηone, hηK⟩
  refine ⟨η, hη, hηc, hηsupp, hηone, fun z hz ↦ ⟨hηK z hz, ?_⟩⟩
  have hηonez : η =ᶠ[𝓝 z] fun _ : E ↦ (1 : ℝ) :=
    eventually_nhdsSet_iff_forall.mp hηone z hz
  rw [hηonez.fderiv_eq]
  exact fderiv_const_apply (1 : ℝ)

/-- On the interior target locus, the pulled-back finite source Jacobian-correction coefficient
divided by the direct absolute Jacobian is smooth.  This is only local multiplier regularity for
the correction term; no product-rule weak witness or full transformed second derivative is
asserted here. -/
theorem contDiffOn_div_abs_det_comp_inverse_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {χ : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    (hχsupp : tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
      (((fun y ↦ ∑ i,
        fderiv ℝ (fun z ↦ χ z * |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)) ∘
        (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)) /
        ((fun y ↦ |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) ∘
          (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)))
      (((extChartAt I x).symm.trans (extChartAt I x')).source ∩ interior (range I)) := by
  have hnum : ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
      ((fun y ↦ ∑ i,
        fderiv ℝ (fun z ↦ χ z * |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)) ∘
        (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm))
      (((extChartAt I x).symm.trans (extChartAt I x')).source ∩ interior (range I)) :=
    (contDiffOn_comp_inverse_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
      b x x' w hχ hχsupp).mono fun _ hz ↦ hz.1
  have hden : ContDiffOn ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
      ((fun y ↦ |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) ∘
        (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm))
      (((extChartAt I x).symm.trans (extChartAt I x')).source ∩ interior (range I)) :=
    (contDiffOn_abs_det_fderivWithin_ext_coord_change_interior (I := I) x x').comp
      ((contDiffOn_ext_coord_change (I := I)
        (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) x' x).mono fun _ hz ↦ hz.1)
      (fun z hz ↦ mem_interior_inverse_ext_coord_change_source_of_mem_interior_range
        x x' hz.1 hz.2)
  refine hnum.div hden fun z hz ↦ ?_
  change |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
    ((extChartAt I x').symm.trans (extChartAt I x)).source
    ((↑(extChartAt I x') ∘ ↑(extChartAt I x).symm) z)).det| ≠ 0
  exact abs_ne_zero.mpr (det_ne_zero_fderivWithin_ext_coord_change (I := I)
    (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) (by simp) x x'
    (interior_subset (mem_interior_inverse_ext_coord_change_source_of_mem_interior_range
      x x' hz.1 hz.2)))

/-- A global smooth cutoff supported in the interior target locus turns the local
inverse-Jacobian correction quotient into a globally smooth multiplier.  This is a support-local
regularity bridge only; it does not supply the product-rule weak derivative of the correction. -/
theorem contDiff_mul_div_abs_det_comp_inverse_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
    [FiniteDimensional ℝ E] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {χ η : E → ℝ} (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    (hχsupp : tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hη : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) η)
    (hηsupp : tsupport η ⊆
      ((extChartAt I x).symm.trans (extChartAt I x')).source ∩ interior (range I)) :
    ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (fun y ↦ η y *
      (((fun z ↦ ∑ i,
        fderiv ℝ (fun q ↦ χ q * |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source q).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source q) w)) z (b i)) ∘
        (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)) y /
        ((fun z ↦ |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det|) ∘
          (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)) y)) := by
  apply contDiff_of_contDiffOn_of_tsupport_subset
    (U := interior ((extChartAt I x).symm.trans (extChartAt I x')).source ∩
      interior (range I)) (isOpen_interior.inter isOpen_interior)
  · exact hη.contDiffOn.mul
      ((contDiffOn_div_abs_det_comp_inverse_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
        b x x' w hχ hχsupp).mono fun _ hy ↦ ⟨interior_subset hy.1, hy.2⟩)
  · refine tsupport_mul_subset_left.trans (hηsupp.trans fun y hy ↦ ⟨?_, hy.2⟩)
    exact mem_interior_ext_coord_change_source_of_mem_interior_range x' x hy.1 hy.2

/-- The smooth localized target Jacobian-correction quotient genuinely multiplies any existing
compact-local target weak witness.  The conclusion retains the cutoff explicitly, so it does not
identify the result with an unlocalized correction term or claim a full transformed second
derivative. -/
theorem WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_mul_jacobian_correction_quotient
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w v : E)
    {F Q χ : E → ℝ}
    (H : WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) F Q v
      (((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)))
    (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    (hχsupp : tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    {K : Set E} (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ η : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ interior ((extChartAt I x).symm.trans (extChartAt I x')).source ∩
        interior (range I) ∧ (∀ᶠ z in 𝓝ˢ K, η z = 1) ∧
      (∀ z ∈ K, η z = 1 ∧ fderiv ℝ η z = 0) ∧
      let C : E → ℝ :=
        (((fun y ↦ ∑ i,
          fderiv ℝ (fun q ↦ χ q * |(fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source q).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source q) w)) y (b i)) ∘
          (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)) /
          ((fun y ↦ |(fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) ∘
            (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)))
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
        (fun z ↦ (η z * C z) * F z)
        (fun z ↦ (η z * C z) * Q z + F z * fderiv ℝ (fun y ↦ η y * C y) z v) v K := by
  rcases exists_contDiff_cutoff_one_on_compact_subset_interior_target_ext_coord_change_fderiv_eq_zero
      x x' hK hKtarget hKint with ⟨η, hη, hηc, hηsupp, hηone, hηK⟩
  refine ⟨η, hη, hηc, hηsupp, hηone, hηK, ?_⟩
  dsimp only
  exact (H.restrict fun _ hz ↦ ⟨hKtarget hz, hKint hz⟩).mul_smooth_locallyL2
    (contDiff_mul_div_abs_det_comp_inverse_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
      b x x' w hχ hχsupp hη (fun z hz ↦
        ⟨interior_subset (hηsupp hz).1, (hηsupp hz).2⟩))

/-- A principal compact-local target witness can be added to the smooth localized
Jacobian-correction product on the same compact target piece.  The conclusion keeps the source
and target localizations, including their derivative term, explicit; it does not identify this
sum derivative with a derivative of the unlocalized correction quotient. -/
theorem WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_add_mul_jacobian_correction_quotient
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w v : E)
    {P R F Q χ : E → ℝ}
    (HP : WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) P R v
      (((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)))
    (H : WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) F Q v
      (((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)))
    (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    (hχsupp : tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    {K : Set E} (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ η : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ interior ((extChartAt I x).symm.trans (extChartAt I x')).source ∩
        interior (range I) ∧ (∀ᶠ z in 𝓝ˢ K, η z = 1) ∧
      (∀ z ∈ K, η z = 1 ∧ fderiv ℝ η z = 0) ∧
      let C : E → ℝ :=
        (((fun y ↦ ∑ i,
          fderiv ℝ (fun q ↦ χ q * |(fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source q).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source q) w)) y (b i)) ∘
          (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)) /
          ((fun y ↦ |(fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) ∘
            (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)))
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
        (fun z ↦ P z + (η z * C z) * F z)
        (fun z ↦ R z + ((η z * C z) * Q z +
          F z * fderiv ℝ (fun y ↦ η y * C y) z v)) v K := by
  rcases H.exists_mul_jacobian_correction_quotient μ b x x' w v hχ hχsupp hK hKtarget hKint with
    ⟨η, hη, hηc, hηsupp, hηone, hηK, Hη⟩
  refine ⟨η, hη, hηc, hηsupp, hηone, hηK, ?_⟩
  dsimp only
  exact (HP.restrict fun _ hz ↦ ⟨hKtarget hz, hKint hz⟩).add Hη

/-- Given a source cutoff which is one with zero derivative on an inverse image of a compact
interior target piece, add a principal local witness to the correction witness and retain the
literal correction function equality there. The derivative remains the displayed localized
product derivative, so this does not differentiate the literal unlocalized quotient. -/
theorem WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_add_mul_jacobian_correction_quotient_eq_on
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w v : E)
    {P R F Q χ : E → ℝ} {K : Set E}
    (HP : WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) P R v K)
    (H : WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) F Q v
      (((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)))
    (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    (hχsupp : tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I))
    (hχK : ∀ z ∈ K, χ (((extChartAt I x').symm.trans (extChartAt I x)).symm z) = 1 ∧
      fderiv ℝ χ (((extChartAt I x').symm.trans (extChartAt I x)).symm z) = 0) :
    let C : E → ℝ :=
        (((fun y ↦ ∑ i,
          fderiv ℝ (fun q ↦ χ q * |(fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source q).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source q) w)) y (b i)) ∘
          (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)) /
          ((fun y ↦ |(fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) ∘
            (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)))
      ∃ η : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ interior ((extChartAt I x).symm.trans (extChartAt I x')).source ∩
          interior (range I) ∧ (∀ᶠ z in 𝓝ˢ K, η z = 1) ∧
        (∀ z ∈ K, η z = 1 ∧ fderiv ℝ η z = 0) ∧
        (∀ z ∈ K, C z =
          (∑ i, fderiv ℝ (fun y ↦ |(fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source y) w))
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i)) /
            |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source
              (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2
          (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
          (fun z ↦ P z + (η z * C z) * F z)
          (fun z ↦ R z + ((η z * C z) * Q z +
            F z * fderiv ℝ (fun y ↦ η y * C y) z v)) v K := by
  dsimp only
  rcases H.exists_mul_jacobian_correction_quotient μ b x x' w v hχ hχsupp hK hKtarget hKint with
    ⟨η, hη, hηc, hηsupp, hηone, hηK, Hη⟩
  exact ⟨η, hη, hηc, hηsupp, hηone, hηK,
    jacobian_correction_quotient_localized_eq_on_inverse b x x' w hχ hKtarget hKint hχK, HP.add Hη⟩

/-- A compact target-side test support pulls back to a compact subset of the honest source
overlap.  This supplies the compactness part of a future transformed-test construction; it does
not prove that its extension by zero is smooth or that it transports a weak derivative. -/
theorem isCompact_inverse_image_ext_coord_change {n : WithTop ℕ∞} [IsManifold I n M]
    (x x' : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target) :
    IsCompact ((((extChartAt I x').symm.trans (extChartAt I x)).symm : PartialEquiv E E) '' K) ∧
      (((extChartAt I x').symm.trans (extChartAt I x)).symm : PartialEquiv E E) '' K ⊆
        ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  let F : PartialEquiv E E := (extChartAt I x').symm.trans (extChartAt I x)
  have hKsrc : K ⊆ F.symm.source := by
    simpa [F] using hKsub
  have hcont : ContinuousOn (F.symm : E → E) F.symm.source := by
    simpa [F, PartialEquiv.trans_symm_eq_symm_trans_symm] using
      (contDiffOn_ext_coord_change (I := I) (n := n) x' x).continuousOn
  constructor
  · simpa [F] using hK.image_of_continuousOn (hcont.mono hKsrc)
  · rintro z ⟨y, hy, rfl⟩
    simpa [F] using F.symm.map_source (hKsrc hy)

/-- A compact target-side set confined to the interior model locus pulls back to a compact set
inside the interior of the honest source overlap.  This closes the topological support-placement
subproblem for such interior tests, but makes no weak-derivative or norm-transport claim. -/
theorem isCompact_inverse_image_ext_coord_change_subset_interior_source
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (x x' : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    IsCompact ((((extChartAt I x').symm.trans (extChartAt I x)).symm : PartialEquiv E E) '' K) ∧
      (((extChartAt I x').symm.trans (extChartAt I x)).symm : PartialEquiv E E) '' K ⊆
        interior ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  obtain ⟨hcompact, hsource⟩ :=
    isCompact_inverse_image_ext_coord_change (n := (1 : WithTop ℕ∞)) x x' hK hKsub
  refine ⟨hcompact, ?_⟩
  rintro z ⟨y, hy, rfl⟩
  apply mem_interior_ext_coord_change_source_of_mem_interior_range x x'
    (hsource ⟨y, hy, rfl⟩)
  have hyGsource : y ∈ ((extChartAt I x).symm.trans (extChartAt I x')).source := by
    change y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).symm.source
    simpa only [PartialEquiv.symm_source] using hKsub hy
  have hyGint := (mem_interior_range_ext_coord_change_iff x' x hyGsource).mp (hKint hy)
  simpa only [PartialEquiv.trans_symm_eq_symm_trans_symm, PartialEquiv.symm_symm] using hyGint

/-- A compact target piece in the model interior has a smooth source cutoff equal to one with
vanishing derivative on its exact inverse image.  This aligns source-side localized Jacobian
coefficients with a target compact piece; it does not yet add their weak witnesses. -/
theorem exists_contDiff_cutoff_one_on_compact_inverse_image_ext_coord_change_fderiv_eq_zero
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (x x' : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ χ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source ∧
      ∀ z ∈ K, χ (((extChartAt I x').symm.trans (extChartAt I x)).symm z) = 1 ∧
        fderiv ℝ χ (((extChartAt I x').symm.trans (extChartAt I x)).symm z) = 0 := by
  obtain ⟨hcompact, hinterior⟩ :=
    isCompact_inverse_image_ext_coord_change_subset_interior_source x x' hK hKsub hKint
  rcases exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change_fderiv_eq_zero
      x x' hcompact hinterior with ⟨χ, hχ, hχc, hχsupp, -, hχimage⟩
  refine ⟨χ, hχ, hχc, hχsupp, fun z hz ↦ ?_⟩
  exact hχimage _ ⟨z, hz, rfl⟩

/-- The source cutoff for a compact interior target piece may be chosen inside both the honest
source overlap and the model interior.  The second support component follows by transporting
interior membership through the transition before applying the Euclidean cutoff construction.
This is support placement only: it supplies no weak derivative or chart gluing statement. -/
theorem exists_contDiff_cutoff_one_on_compact_inverse_image_ext_coord_change_interiorRange
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (x x' : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ χ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source ∩
        interior (range I) ∧
      (∀ᶠ y in 𝓝ˢ (((extChartAt I x').symm.trans (extChartAt I x)).symm '' K), χ y = 1) ∧
      ∀ z ∈ K, χ (((extChartAt I x').symm.trans (extChartAt I x)).symm z) = 1 ∧
        fderiv ℝ χ (((extChartAt I x').symm.trans (extChartAt I x)).symm z) = 0 := by
  let T : PartialEquiv E E := (extChartAt I x').symm.trans (extChartAt I x)
  obtain ⟨hcompact, hinterior⟩ :=
    isCompact_inverse_image_ext_coord_change_subset_interior_source x x' hK hKsub hKint
  have hsource : (T.symm : PartialEquiv E E) '' K ⊆
      interior T.source ∩ interior (range I) := by
    rintro y ⟨z, hz, rfl⟩
    refine ⟨hinterior ⟨z, hz, rfl⟩, ?_⟩
    have hy : T.symm z ∈ T.source := interior_subset (hinterior ⟨z, hz, rfl⟩)
    apply (mem_interior_range_ext_coord_change_iff x x' hy).mpr
    have hT : T (T.symm z) = z := T.right_inv (hKsub hz)
    rw [hT]
    exact hKint hz
  rcases exists_contDiff_cutoff_one_on_compact_subset_open hcompact
      (isOpen_interior.inter isOpen_interior) hsource with
    ⟨χ, hχ, hχc, hχsupp, hχone, hχK⟩
  refine ⟨χ, hχ, hχc, ?_, ?_, ?_⟩
  · simpa only [T] using hχsupp
  · simpa only [T] using hχone
  · intro z hz
    refine ⟨hχK _ ⟨z, hz, rfl⟩, ?_⟩
    have hχonez : χ =ᶠ[𝓝 (((((extChartAt I x').symm.trans (extChartAt I x)).symm :
        PartialEquiv E E) z))]
        fun _ : E ↦ (1 : ℝ) :=
      eventually_nhdsSet_iff_forall.mp hχone _ ⟨z, hz, rfl⟩
    rw [hχonez.fderiv_eq]
    exact fderiv_const_apply (1 : ℝ)

/-- The indicator extension of a test supported in a compact interior target set has topological
support in the interior overlap source.  This supplies the exact support hypothesis needed by the
global extension-by-zero lemma; it still does not transport weak derivatives or `L²` norms. -/
theorem tsupport_indicator_comp_ext_coord_change_subset_interior_source
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (x x' : M) {φ : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    tsupport
      (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) ⊆
      interior ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  obtain ⟨hcompact, hinterior⟩ :=
    isCompact_inverse_image_ext_coord_change_subset_interior_source x x' hK hKsub hKint
  rw [tsupport]
  refine (closure_minimal ?_ hcompact.isClosed).trans hinterior
  rintro z hz
  change (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) z ≠ 0 at hz
  by_cases hzint : z ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source
  · rw [indicator_of_mem hzint] at hz
    refine ⟨((extChartAt I x').symm.trans (extChartAt I x)) z, ?_, ?_⟩
    · exact hφK (subset_tsupport φ hz)
    · exact ((extChartAt I x').symm.trans (extChartAt I x)).left_inv (interior_subset hzint)
  · rw [indicator_of_notMem hzint] at hz
    exact (hz rfl).elim

/-- For a compact interior target test, the directional derivative of its literal extended
pullback has a global formula: away from the interior source both sides vanish by support, and
on that interior it is the ordinary chain-rule derivative.  This is still a pointwise test
calculus statement; it neither changes measure nor produces a transformed weak witness. -/
theorem fderiv_indicator_comp_ext_coord_change_apply_eq_indicator_chain
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (x x' : M) {φ : E → ℝ} {K : Set E}
    (hφ : ContDiff ℝ 1 φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) (v : E) (y : E) :
    fderiv ℝ
        (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) y v =
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (fun z ↦ ((fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z)).comp
          (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z)) v) y := by
  by_cases hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source
  · rw [indicator_of_mem hy]
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
      (fderiv_indicator_comp_ext_coord_change_of_mem_interior_source x x' hφ hy)
  · rw [indicator_of_notMem hy]
    have hytsupp : y ∉ tsupport
        (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) :=
      fun hy' ↦ hy
        (tsupport_indicator_comp_ext_coord_change_subset_interior_source
          x x' hK hKsub hKint hφK hy')
    simp only [fderiv_of_notMem_tsupport ℝ hytsupp, zero_apply]

/-- Pairing the derivative of the extended pullback with the point-dependent inverse transition
direction gives the target test derivative in a fixed direction.  This records the exact
first-order geometric identity needed for chart transport.  It remains pointwise: the current
weak derivative predicate only accepts a constant source direction, so this theorem alone cannot
be inserted into a weak identity. -/
theorem fderiv_indicator_comp_ext_coord_change_apply_inverse
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (x x' : M) {φ : E → ℝ} {K : Set E}
    (hφ : ContDiff ℝ 1 φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) (w y : E) :
    fderiv ℝ
        (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) y
        ((fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).inverse w) =
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (fun z ↦ fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z) w) y := by
  by_cases hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source
  · rw [indicator_of_mem hy]
    calc
      fderiv ℝ
          (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
            (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) y
          ((fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).inverse w) =
          ((fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)).comp
            (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source y))
            ((fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source y).inverse w) :=
        congrArg (fun L : E →L[ℝ] ℝ ↦ L
          ((fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).inverse w))
          (fderiv_indicator_comp_ext_coord_change_of_mem_interior_source x x' hφ hy)
      _ = fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) w := by
        rw [ContinuousLinearMap.comp_apply,
          (isInvertible_fderivWithin_ext_coord_change (I := I) (n := 1) (by norm_num)
            x x' (interior_subset hy)).self_apply_inverse]
  · rw [indicator_of_notMem hy]
    have hytsupp : y ∉ tsupport
        (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) :=
      fun hy' ↦ hy
        (tsupport_indicator_comp_ext_coord_change_subset_interior_source
          x x' hK hKsub hKint hφK hy')
    simp only [fderiv_of_notMem_tsupport ℝ hytsupp, zero_apply]

/-- On the honest overlap source, the interior-source indicator in a transported test derivative
is redundant when the target test support lies in a compact interior target set.  At a source
boundary point the transition image cannot meet that support, so the ordinary target derivative
vanishes there.  This is a support statement only, not a change of variables. -/
theorem indicator_fderiv_comp_ext_coord_change_eq_on_source
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (x x' : M) {φ : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) (w y : E)
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
      (fun z ↦ fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z) w) y =
      fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) w := by
  by_cases hyint : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source
  · rw [indicator_of_mem hyint]
  · rw [indicator_of_notMem hyint]
    have hyt : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y ∉ tsupport φ := by
      intro hyt
      have hyimage : y ∈ (((extChartAt I x').symm.trans (extChartAt I x)).symm :
          PartialEquiv E E) '' K := by
        refine ⟨(↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y, hφK hyt, ?_⟩
        exact ((extChartAt I x').symm.trans (extChartAt I x)).left_inv hy
      exact hyint ((isCompact_inverse_image_ext_coord_change_subset_interior_source
        x x' hK hKsub hKint).2 hyimage)
    rw [fderiv_of_notMem_tsupport ℝ hyt]
    simp

/-- On the honest source, the interior indicator in the literal transition pullback of a compact
interior target test is redundant.  A point of the source boundary cannot map into the target
test support, so the target test itself vanishes there. -/
theorem indicator_comp_ext_coord_change_eq_on_source
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (x x' : M) {φ : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) (y : E)
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
      (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y =
      φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) := by
  by_cases hyint : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source
  · rw [indicator_of_mem hyint]
    rfl
  · rw [indicator_of_notMem hyint]
    have hyt : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y ∉ tsupport φ := by
      intro hyt
      have hyimage : y ∈ (((extChartAt I x').symm.trans (extChartAt I x)).symm :
          PartialEquiv E E) '' K := by
        refine ⟨(↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y, hφK hyt, ?_⟩
        exact ((extChartAt I x').symm.trans (extChartAt I x)).left_inv hy
      exact hyint ((isCompact_inverse_image_ext_coord_change_subset_interior_source
        x x' hK hKsub hKint).2 hyimage)
    by_contra hφ
    have hφne : φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) ≠ 0 := by
      simpa [eq_comm] using hφ
    exact hyt (subset_tsupport φ hφne)

/-- Under the same compact interior-target hypotheses, the globally extended transition pullback
is compactly supported.  Together with the following smoothness theorem this produces an actual
test function admissible for the weak-derivative identities. -/
theorem hasCompactSupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (x x' : M) {φ : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    HasCompactSupport
      (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) := by
  obtain ⟨hcompact, _⟩ :=
    isCompact_inverse_image_ext_coord_change_subset_interior_source x x' hK hKsub hKint
  exact IsCompact.of_isClosed_subset hcompact (isClosed_tsupport _)
    (by
      rw [tsupport]
      refine closure_minimal ?_ hcompact.isClosed
      rintro z hz
      change (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) z ≠ 0 at hz
      by_cases hzint : z ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source
      · rw [indicator_of_mem hzint] at hz
        refine ⟨((extChartAt I x').symm.trans (extChartAt I x)) z, ?_, ?_⟩
        · exact hφK (subset_tsupport φ hz)
        · exact ((extChartAt I x').symm.trans (extChartAt I x)).left_inv (interior_subset hzint)
      · rw [indicator_of_notMem hzint] at hz
        exact (hz rfl).elim)

/-- The support of the globally extended compact interior transition pullback is itself a compact
source-side set.  This records the exact compact set usable as the localization set for the
variable inverse-differential weak pairing; it makes no statement about a target measure. -/
theorem isCompact_tsupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (x x' : M) {φ : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    IsCompact (tsupport
      (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)))) :=
  hasCompactSupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
    x x' hK hKsub hKint hφK

/-- A smooth test whose topological support is contained in a compact interior target set has a
globally smooth transition pullback by zero extension.  All support-placement hypotheses are
explicit; this is classical test transport only, not a weak-derivative chain rule. -/
theorem contDiff_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
    {n : WithTop ℕ∞} [IsManifold I n M] [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (x x' : M) {φ : E → ℝ} {K : Set E} (hφ : ContDiff ℝ n φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    ContDiff ℝ n
      (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) :=
  contDiff_indicator_comp_ext_coord_change_of_tsupport_subset x x' hφ
    (tsupport_indicator_comp_ext_coord_change_subset_interior_source x x' hK hKsub hKint hφK)

end ChartOverlap

/-! ## 3b. Applying a source weak identity to the transported test

The preceding section constructs a globally smooth compactly supported test on the source model
space.  It can therefore be inserted into a raw-Haar weak identity.  This is intentionally kept
as a source-side statement: the nonlinear chain rule needed to rewrite its derivative and move
the integral to the target has not been assumed. -/

section WeakTransitionTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A raw-Haar source weak derivative identity is valid against the actual globally extended
pullback of a smooth compact target test.  The target support is required to lie in the honest
target and interior model locus, exactly as in the extension-by-zero construction.  This theorem
does not change measure or direction and hence is not a weak derivative transport theorem. -/
theorem WeakDeriv.HasWeakLineDerivAt.indicator_comp_ext_coord_change
    {f g : E → ℝ} {v : E} (hweak : WeakDeriv.HasWeakLineDerivAt μ f g v)
    (x x' : M) {φ : E → ℝ} {K : Set E}
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    ∫ y, f y * fderiv ℝ
        (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) y v ∂μ
      = -∫ y, g y *
        indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y ∂μ := by
  exact hweak _
    (contDiff_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
      (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) x x' hφ hK hKsub hKint hφK)
    (hasCompactSupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
      x x' hK hKsub hKint hφK)

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The source weak identity for a compact interior transition-pulled test can be rewritten
globally with the literal first-order chain expression.  Both integrals remain over the original
raw-Haar source measure and use the original direction `v`; this is not a chart-change weak
derivative theorem. -/
theorem WeakDeriv.HasWeakLineDerivAt.indicator_comp_ext_coord_change_chain
    {f g : E → ℝ} {v : E} (hweak : WeakDeriv.HasWeakLineDerivAt μ f g v)
    (x x' : M) {φ : E → ℝ} {K : Set E}
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    ∫ y, f y * indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (fun z ↦ ((fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z)).comp
          (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z)) v) y ∂μ =
      -∫ y, g y * indicator
        (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y ∂μ := by
  calc
    ∫ y, f y * indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (fun z ↦ ((fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z)).comp
          (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z)) v) y ∂μ =
      ∫ y, f y * fderiv ℝ
        (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) y v ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [fderiv_indicator_comp_ext_coord_change_apply_eq_indicator_chain
          x x' (hφ.of_le (by norm_num)) hK hKsub hKint hφK v y]
    _ = _ := hweak.indicator_comp_ext_coord_change x x' hφ hK hKsub hKint hφK

/-- The complete Jacobian source correction in the compact target-test pairing is a.e.-strongly
measurable on the raw source Haar measure.  This instantiates the compact source correction
lemma with the genuine extension-by-zero transition pullback of the target test.  It is not a
target-chart measurability or `L²` assertion. -/
theorem aestronglyMeasurable_jacobian_inverse_weak_correction_indicator_comp_ext_coord_change
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : ι → E → ℝ} (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    {φ : E → ℝ} {K : Set E}
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    AEStronglyMeasurable (fun y ↦
      (∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
          fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) *
        indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y) μ := by
  exact aestronglyMeasurable_jacobian_inverse_weak_correction_mul_of_tsupport_subset
    b x x' w
    (isCompact_tsupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
      x x' hK hKsub hKint hφK)
    (tsupport_indicator_comp_ext_coord_change_subset_interior_source x x' hK hKsub hKint hφK)
    hf hg
    (contDiff_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
      (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) x x' hφ hK hKsub hKint hφK) (by rfl)

/-- The actual extension-by-zero source correction paired with a compact interior target test
is `L²` on raw Haar measure.  This is exactly the localized product needed for the later
Jacobian change of variables; it does not say that the bare correction is globally `L²`. -/
theorem memLp_jacobian_inverse_weak_correction_indicator_comp_ext_coord_change
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : ι → E → ℝ} (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    {φ : E → ℝ} {K : Set E}
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    MemLp (fun y ↦
      (∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
          fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) *
        indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y) 2 μ := by
  exact memLp_jacobian_inverse_weak_correction_mul_of_tsupport_subset
    b x x' w
    (isCompact_tsupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
      x x' hK hKsub hKint hφK)
    (tsupport_indicator_comp_ext_coord_change_subset_interior_source x x' hK hKsub hKint hφK)
    hf hg
    (contDiff_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
      (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) x x' hφ hK hKsub hKint hφK) (by rfl)

omit [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] in
/-- Dividing an actual compactly tested source correction by the forward absolute Jacobian
preserves `L²` for the Jacobian-weighted measure on its compact source support.  The conclusion
is deliberately localized to that support; it neither asserts a global quotient bound nor yet
transports the quotient to the target chart. -/
theorem memLp_div_abs_det_jacobianWeighted_tsupport_indicator_comp_ext_coord_change
    [IsManifold I 2 M] (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {R φ : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K)
    (hR : MemLp (fun y ↦ R y *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y) 2 μ) :
    MemLp (fun y ↦ (R y *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y) /
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) 2
      ((μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict
        (tsupport (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))))) := by
  let ψ : E → ℝ := indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))
  let L : Set E := tsupport ψ
  have hL : IsCompact L := by
    simpa only [L, ψ] using
      (isCompact_tsupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
        x x' hK hKsub hKint hφK)
  have hLsource : L ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).source := by
    exact (tsupport_indicator_comp_ext_coord_change_subset_interior_source
      x x' hK hKsub hKint hφK).trans interior_subset
  have hweighted : MemLp (fun y ↦ R y * ψ y) 2
      ((μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict L) := by
    apply memLp_jacobianWeighted_of_memLp_restrict_ext_coord_change_on_compact
      (μ := μ) x x' hL hLsource
    simpa only [ψ] using hR.restrict L
  obtain ⟨c, hc, hclow⟩ :=
    exists_pos_le_abs_det_fderivWithin_ext_coord_change_on_compact (I := I) x x'
      hL hLsource
  have hmeas : AEStronglyMeasurable (fun y ↦ (R y * ψ y) /
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|)
      ((μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict L) := by
    apply (hweighted.aemeasurable.div ?_).aestronglyMeasurable
    have hJraw : AEStronglyMeasurable (fun y ↦
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|)
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
      apply (continuous_abs.measurable.comp_aemeasurable
        (ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable
          (aemeasurable_fderivWithin μ (measurableSet_ext_coord_change_source x x')
            (hasFDerivWithinAt_ext_coord_change (I := I) (n := 2) (by norm_num) x x')))).aestronglyMeasurable
    rw [restrict_withDensity hL.measurableSet]
    exact (hJraw.mono_ac ((withDensity_absolutelyContinuous _ _).trans (by
      rw [← Measure.restrict_restrict_of_subset hLsource]
      exact Measure.restrict_le_self.absolutelyContinuous))).aemeasurable
  refine hweighted.of_le_mul (c := c⁻¹) hmeas ?_
  filter_upwards [ae_restrict_mem hL.measurableSet] with y hy
  change abs (R y * ψ y /
    abs ((fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det)) ≤
    c⁻¹ * abs (R y * ψ y)
  rw [abs_div, abs_abs]
  refine (div_le_iff₀ (abs_pos.mpr
    (det_ne_zero_fderivWithin_ext_coord_change (I := I) (n := 2) (by norm_num)
      x x' (hLsource hy)))).2 ?_
  calc
    |R y * ψ y| = (c⁻¹ * |R y * ψ y|) * c := by
      field_simp
    _ ≤ (c⁻¹ * |R y * ψ y|) *
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| :=
      mul_le_mul_of_nonneg_left (hclow y hy)
        (mul_nonneg (inv_nonneg.mpr hc.le) (abs_nonneg _))

omit [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] in
/-- The preceding compact-support quotient bound extends to the whole honest source overlap
because the compact test factor is zero outside its topological support.  This remains a
source-side Jacobian-weighted statement, not a bare global quotient assertion. -/
theorem memLp_div_abs_det_jacobianWeighted_restrict_source_indicator_comp_ext_coord_change
    [IsManifold I 2 M] (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {R φ : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K)
    (hR : MemLp (fun y ↦ R y *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y) 2 μ) :
    MemLp (fun y ↦ (R y *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y) /
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) 2
      ((μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict
        ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  let ψ : E → ℝ := indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))
  let L : Set E := tsupport ψ
  have hL : IsCompact L := by
    simpa only [L, ψ] using
      (isCompact_tsupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
        x x' hK hKsub hKint hφK)
  have hLsource : L ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).source := by
    exact (tsupport_indicator_comp_ext_coord_change_subset_interior_source
      x x' hK hKsub hKint hφK).trans interior_subset
  have hlocal : MemLp (fun y ↦ (R y * ψ y) /
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) 2
      ((μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict L) := by
    simpa only [ψ, L] using
      (memLp_div_abs_det_jacobianWeighted_tsupport_indicator_comp_ext_coord_change
        (I := I) μ x x' hK hKsub hKint hφK hR)
  have hraw : AEStronglyMeasurable (fun y ↦ (R y * ψ y) /
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|)
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
    have hnum : AEStronglyMeasurable (fun y ↦ R y * ψ y)
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
      simpa only [ψ] using hR.aestronglyMeasurable.restrict
    apply (hnum.aemeasurable.div ?_).aestronglyMeasurable
    refine continuous_abs.measurable.comp_aemeasurable ?_
    refine ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable ?_
    exact aemeasurable_fderivWithin μ (measurableSet_ext_coord_change_source x x')
      (hasFDerivWithinAt_ext_coord_change (I := I) (n := 2) (by norm_num) x x')
  have hmeas : AEStronglyMeasurable (fun y ↦ (R y * ψ y) /
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|)
      ((μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict
        ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
    rw [restrict_withDensity (measurableSet_ext_coord_change_source x x')]
    exact hraw.mono_ac (withDensity_absolutelyContinuous _ _)
  apply memLp_iff.mpr
  rw [← eLpNorm_restrict_eq_of_support_subset (s := L) hmeas]
  · rw [Measure.restrict_restrict_of_subset hLsource]
    exact hlocal.eLpNorm_lt_top
  · intro y hy
    apply subset_tsupport ψ
    intro hψ
    change (R y * ψ y) /
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| ≠ 0 at hy
    exact hy (by simp [hψ])

/-- A compact interior target test can be paired with the source weak witnesses in the actual
inverse transition direction.  The left side is the literal target test derivative pulled back to
the source; the right side keeps the exact coordinate divergence correction.  Both integrals are
still raw-Haar source integrals: this theorem neither changes measure nor constructs a
target-chart weak witness. -/
theorem integral_indicator_comp_ext_coord_change_apply_inverse
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, WeakDeriv.HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    {φ : E → ℝ} {K : Set E}
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    ∫ y, f y * indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (fun z ↦ fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z) w) y ∂μ =
      -∫ y, (∑ i, (b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
        fderiv ℝ (fun z ↦ b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) *
        indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y ∂μ := by
  have hpair := integral_fderiv_apply_inverse_fderivWithin_ext_coord_change_of_tsupport_subset
    b x x' w
    (isCompact_tsupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
      x x' hK hKsub hKint hφK)
    (tsupport_indicator_comp_ext_coord_change_subset_interior_source x x' hK hKsub hKint hφK)
    hweak hf hg
    (contDiff_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
      (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) x x' hφ hK hKsub hKint hφK)
    (hasCompactSupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
      x x' hK hKsub hKint hφK) (by rfl)
  calc
    ∫ y, f y * indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (fun z ↦ fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z) w) y ∂μ =
      ∫ y, f y * fderiv ℝ
        (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) y
        (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) ∂μ := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only
        rw [fderiv_indicator_comp_ext_coord_change_apply_inverse x x'
          (hφ.of_le (by norm_num)) hK hKsub hKint hφK w y]
    _ = _ := hpair

/-- A compact interior target test can likewise be paired with the Jacobian-weighted source
weak identity.  The left side is the target test derivative pulled back to the source with the
exact `|det DT|` factor; the right side retains the complete differentiated-Jacobian correction.
Both sides are still source raw-Haar integrals, so this is not yet a target-chart weak witness. -/
theorem integral_indicator_comp_ext_coord_change_apply_jacobian_inverse
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, WeakDeriv.HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    {φ : E → ℝ} {K : Set E}
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    ∫ y, f y * (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (fun z ↦ fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z) w) y) ∂μ =
      -∫ y, (∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| * b.coord i
          (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
              (extChartAt I x)).source y) w) * g i y + f y *
        fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| * b.coord i
            (ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
              ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
                (extChartAt I x)).source z) w)) y (b i))) *
        indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y ∂μ := by
  have hpair := integral_fderiv_apply_jacobian_inverse_fderivWithin_ext_coord_change_of_tsupport_subset
    b x x' w
    (isCompact_tsupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
      x x' hK hKsub hKint hφK)
    (tsupport_indicator_comp_ext_coord_change_subset_interior_source x x' hK hKsub hKint hφK)
    hweak hf hg
    (contDiff_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
      (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) x x' hφ hK hKsub hKint hφK)
    (hasCompactSupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
      x x' hK hKsub hKint hφK) (by rfl)
  calc
    ∫ y, f y * (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (fun z ↦ fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z) w) y) ∂μ =
      ∫ y, f y * fderiv ℝ
        (indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))) y
        (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| •
          ContinuousLinearMap.inverse (fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
              (extChartAt I x)).source y) w) ∂μ := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only
        rw [map_smul]
        rw [fderiv_indicator_comp_ext_coord_change_apply_inverse x x'
          (hφ.of_le (by norm_num)) hK hKsub hKint hφK w y]
        ring
    _ = _ := hpair

end WeakTransitionTest

/-! ## 4. Capstone: two chart densities related by the cocycle define the same measure on the
overlap. -/

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M]

/-- **Chart-overlap change of variables, manifolds with boundary and corners included.**

Let `x`, `x'` be two points of a `C^n` manifold (`n ≥ 1`) modelled on `(E, H)` with corners,
let `f = extChartAt I x ∘ (extChartAt I x').symm` be the transition map and `U` its natural
domain.  If two densities `ρU`, `ρV` on the model space are related on `U` by the Jacobian
cocycle, then the weighted measure carried by the chart at `x'` pushes forward, along the
transition map, exactly to the weighted measure carried by the chart at `x`.

This is the compatibility condition that a chart-by-chart definition of a measure must
satisfy; the definition itself is completed by `SteklovLean.MeasureGluing`. -/
theorem map_withDensity_ext_coord_change_of_cocycle (hn : n ≠ 0) (μ : Measure E)
    [μ.IsAddHaarMeasure] (x x' : M) {ρU ρV : E → ℝ≥0∞} (hρV : Measurable ρV)
    (hcoc : ∀ y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source,
      ρU y = ENNReal.ofReal
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|
        * ρV ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)) :
    Measure.map (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((μ.withDensity ρU).restrict ((extChartAt I x').symm.trans (extChartAt I x)).source)
      = (μ.withDensity ρV).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).target := by
  have himg : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) ''
      ((extChartAt I x').symm.trans (extChartAt I x)).source
      = ((extChartAt I x').symm.trans (extChartAt I x)).target := by
    rw [← PartialEquiv.coe_trans]
    exact ((extChartAt I x').symm.trans (extChartAt I x)).image_source_eq_target
  rw [← himg]
  exact map_withDensity_restrict_of_cocycle μ (measurableSet_ext_coord_change_source x x')
    (hasFDerivWithinAt_ext_coord_change (n := n) hn x x') (injOn_ext_coord_change x x')
    hρV hcoc

/-- Pushing raw Haar measure on the honest target through the inverse extended transition gives
the source Haar measure weighted by the forward absolute Jacobian.  This is derived by applying
the already proved forward Jacobian transport and then the honest partial inverse; no
inverse-Jacobian differentiation formula is assumed. -/
theorem map_inverse_ext_coord_change_restrict_eq_jacobianWeighted (hn : n ≠ 0) (μ : Measure E)
    [μ.IsAddHaarMeasure] (x x' : M) :
    Measure.map (((extChartAt I x').symm.trans (extChartAt I x)).symm : E → E)
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) =
      (μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict
        ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  let T := ((extChartAt I x').symm.trans (extChartAt I x))
  let J : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
    (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) T.source y).det|
  have hforward' : Measure.map (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).source) =
        (μ.withDensity (1 : E → ℝ≥0∞)).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).target :=
    map_withDensity_ext_coord_change_of_cocycle (I := I)
      (ρU := fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|)
      (ρV := fun _ ↦ (1 : ℝ≥0∞)) hn μ x x' measurable_const (fun y hy ↦ by simp)
  have hforward : Measure.map (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((μ.withDensity J).restrict T.source) = μ.restrict T.target := by
    simpa only [T, J, withDensity_one] using hforward'
  have hT : AEMeasurable (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((μ.withDensity J).restrict T.source) :=
    aemeasurable_restrict_withDensity (measurableSet_ext_coord_change_source x x')
      (hasFDerivWithinAt_ext_coord_change (n := n) hn x x') J
  have hStrans : ((extChartAt I x).symm.trans (extChartAt I x')) = T.symm := by
    rfl
  have hSsource : ((extChartAt I x).symm.trans (extChartAt I x')).source = T.target := by
    rw [hStrans, PartialEquiv.symm_source]
  have hSfun : (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm) = (T.symm : E → E) := by
    rw [← PartialEquiv.coe_trans]
    rfl
  have hS : AEMeasurable (T.symm : E → E) (μ.restrict T.target) := by
    rw [← hSfun, ← hSsource]
    have hS' := aemeasurable_restrict_withDensity
      (μ := μ) (measurableSet_ext_coord_change_source (I := I) x' x)
      (hasFDerivWithinAt_ext_coord_change (n := n) hn x' x) (1 : E → ℝ≥0∞)
    rwa [withDensity_one] at hS'
  have hST : ((T.symm : E → E) ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))
      =ᵐ[(μ.withDensity J).restrict T.source] id := by
    filter_upwards [ae_restrict_mem (measurableSet_ext_coord_change_source x x')] with y hy
    change T.symm ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) = y
    have hTy : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y = T y := by
      rw [← PartialEquiv.coe_trans]
    rw [hTy, T.left_inv hy]
  calc
    Measure.map (T.symm : E → E) (μ.restrict T.target) =
        Measure.map (T.symm : E → E)
          (Measure.map (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((μ.withDensity J).restrict T.source)) := by rw [hforward]
    _ = Measure.map ((T.symm : E → E) ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))
          ((μ.withDensity J).restrict T.source) :=
        by
          have hSmap : AEMeasurable (T.symm : E → E)
              (Measure.map (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
                ((μ.withDensity J).restrict T.source)) := by
            rw [hforward]
            exact hS
          exact hSmap.map_map_of_aemeasurable hT
    _ = (μ.withDensity J).restrict T.source := by
        rw [Measure.map_congr hST, Measure.map_id]
    _ = _ := by rfl

/-- A.e.-strong measurability transports from the forward-Jacobian-weighted honest source to
the raw honest target through the inverse extended transition.  The measure identity is the
preceding theorem, so this does not assume a global measurable equivalence or an inverse-Jacobian
formula outside the actual overlap. -/
theorem aestronglyMeasurable_comp_inverse_ext_coord_change_of_jacobian
    {F : Type*} [TopologicalSpace F] (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {g : E → F}
    (hg : AEStronglyMeasurable g
      ((μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).source)) :
    AEStronglyMeasurable
      (g ∘ (((extChartAt I x').symm.trans (extChartAt I x)).symm : E → E))
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
  let T := ((extChartAt I x').symm.trans (extChartAt I x))
  have hStrans : ((extChartAt I x).symm.trans (extChartAt I x')) = T.symm := by
    rfl
  have hSsource : ((extChartAt I x).symm.trans (extChartAt I x')).source = T.target := by
    rw [hStrans, PartialEquiv.symm_source]
  have hSfun : (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm) = (T.symm : E → E) := by
    rw [← PartialEquiv.coe_trans]
    rfl
  have hS : AEMeasurable (T.symm : E → E) (μ.restrict T.target) := by
    rw [← hSfun, ← hSsource]
    have hS' := aemeasurable_restrict_withDensity
      (μ := μ) (measurableSet_ext_coord_change_source (I := I) x' x)
      (hasFDerivWithinAt_ext_coord_change (n := n) hn x' x) (1 : E → ℝ≥0∞)
    rwa [withDensity_one] at hS'
  rw [← map_inverse_ext_coord_change_restrict_eq_jacobianWeighted (I := I) hn μ x x'] at hg
  exact hg.comp_aemeasurable hS

omit [FiniteDimensional ℝ E] in
/-- Restricting an a.e.-strongly measurable source function to the forward-Jacobian weighted
overlap is legitimate by absolute continuity.  This is the source half needed before applying
the inverse measurable transport; it makes no integrability claim. -/
theorem aestronglyMeasurable_jacobianWeighted_restrict_of_restrict
    {F : Type*} [TopologicalSpace F] (μ : Measure E) (x x' : M) {g : E → F}
    (hg : AEStronglyMeasurable g
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source)) :
    AEStronglyMeasurable g
      ((μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  rw [restrict_withDensity (measurableSet_ext_coord_change_source x x')]
  exact hg.mono_ac (withDensity_absolutelyContinuous _ _)

/-- The same, in integral form and with the weakest hypotheses: no measurability of either
density is needed. -/
theorem lintegral_ext_coord_change_of_cocycle (hn : n ≠ 0) (μ : Measure E)
    [μ.IsAddHaarMeasure] (x x' : M) {ρU ρV : E → ℝ≥0∞}
    (hcoc : ∀ y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source,
      ρU y = ENNReal.ofReal
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|
        * ρV ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)) (g : E → ℝ≥0∞) :
    ∫⁻ z in ((extChartAt I x').symm.trans (extChartAt I x)).target, g z * ρV z ∂μ
      = ∫⁻ y in ((extChartAt I x').symm.trans (extChartAt I x)).source,
          g ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) * ρU y ∂μ := by
  have himg : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) ''
      ((extChartAt I x').symm.trans (extChartAt I x)).source
      = ((extChartAt I x').symm.trans (extChartAt I x)).target := by
    rw [← PartialEquiv.coe_trans]
    exact ((extChartAt I x').symm.trans (extChartAt I x)).image_source_eq_target
  rw [← himg]
  exact lintegral_image_withDensity_of_cocycle μ (measurableSet_ext_coord_change_source x x')
    (hasFDerivWithinAt_ext_coord_change (n := n) hn x x') (injOn_ext_coord_change x x') hcoc g

/-- The extended-chart cocycle in Bochner-integral form.  The target integrand is required to be
almost-everywhere strongly measurable for the target weighted measure; the conclusion is only an
exact change-of-variables identity.  In particular, it does not assert a transported weak
derivative or any `L²` estimate. -/
theorem integral_ext_coord_change_of_cocycle {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {ρU ρV : E → ℝ≥0∞} (hρV : Measurable ρV)
    (hcoc : ∀ y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source,
      ρU y = ENNReal.ofReal
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|
        * ρV ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y))
    {g : E → F}
    (hg : AEStronglyMeasurable g ((μ.withDensity ρV).restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target)) :
    ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
        g z ∂(μ.withDensity ρV)
      = ∫ y in ((extChartAt I x').symm.trans (extChartAt I x)).source,
          g ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) ∂(μ.withDensity ρU) := by
  have himg : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) ''
      ((extChartAt I x').symm.trans (extChartAt I x)).source
      = ((extChartAt I x').symm.trans (extChartAt I x)).target := by
    rw [← PartialEquiv.coe_trans]
    exact ((extChartAt I x').symm.trans (extChartAt I x)).image_source_eq_target
  rw [← himg] at hg ⊢
  exact integral_withDensity_image_of_cocycle μ (measurableSet_ext_coord_change_source x x')
    (hasFDerivWithinAt_ext_coord_change (n := n) hn x x') (injOn_ext_coord_change x x')
    hρV hcoc hg

/-- The raw-Haar change-of-variables formula for an extended chart transition.  A target Haar
integral pulls back to the source with the absolute transition Jacobian as its density.  This is
the exact measure relation relevant to the raw source weak identity, but it deliberately does
not erase that density or claim a transported weak derivative. -/
theorem integral_ext_coord_change_of_jacobian {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {g : E → F}
    (hg : AEStronglyMeasurable g (μ.restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target)) :
    ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target, g z ∂μ =
      ∫ y in ((extChartAt I x').symm.trans (extChartAt I x)).source,
        g ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) ∂(μ.withDensity fun y ↦
          ENNReal.ofReal |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) := by
  have hg' : AEStronglyMeasurable g ((μ.withDensity (1 : E → ℝ≥0∞)).restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
    simpa only [withDensity_one] using hg
  simpa only [withDensity_one, mul_one] using
    (integral_ext_coord_change_of_cocycle (I := I) (n := n) hn μ x x'
      (ρU := fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|)
      (ρV := (1 : E → ℝ≥0∞)) measurable_const (fun y hy ↦ by simp) hg')

/-- On the honest overlap source, integrating against the Jacobian-weighted measure is exactly
raw-Haar integration with the real factor `|det DT|`.  This is the measure-side conversion needed
to combine the Jacobian-weighted source weak identity with change of variables; it does not by
itself identify any target weak derivative. -/
theorem setIntegral_withDensity_ext_coord_change_jacobian (hn : n ≠ 0)
    (μ : Measure E) [μ.IsAddHaarMeasure] (x x' : M) (F : E → ℝ) :
    ∫ y in ((extChartAt I x').symm.trans (extChartAt I x)).source, F y ∂(μ.withDensity fun y ↦
      ENNReal.ofReal |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) =
      ∫ y in ((extChartAt I x').symm.trans (extChartAt I x)).source,
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| * F y ∂μ := by
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (aemeasurable_ofReal_abs_det_fderivWithin μ
      (measurableSet_ext_coord_change_source x x')
      (hasFDerivWithinAt_ext_coord_change (I := I) (n := n) hn x x'))
    (Filter.Eventually.of_forall fun _ ↦ lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top) F
    (measurableSet_ext_coord_change_source x x')]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- A raw-Haar integrand which vanishes off the honest overlap can be written exactly as a
Jacobian-weighted set integral.  This is the support-sensitive bridge from the source weak
identity to the change-of-variables measure; it does not introduce a target integrand or a weak
witness. -/
theorem integral_eq_setIntegral_withDensity_ext_coord_change_jacobian_of_forall_compl_eq_zero
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure] (x x' : M) (F : E → ℝ)
    (hF : ∀ y ∉ ((extChartAt I x').symm.trans (extChartAt I x)).source, F y = 0) :
    ∫ y, |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| * F y ∂μ =
      ∫ y in ((extChartAt I x').symm.trans (extChartAt I x)).source,
        F y ∂(μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) := by
  rw [setIntegral_withDensity_ext_coord_change_jacobian hn μ x x' F]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy ↦ by simp [hF y hy])]

/-- On the honest source overlap, division of an a.e.-strongly measurable scalar correction by
the absolute transition Jacobian remains a.e.-strongly measurable.  The result is only a
source-side measurability fact; transporting it to the target still requires the restricted
partial-equivalence measurable-embedding interface. -/
theorem aestronglyMeasurable_restrict_div_abs_det_fderivWithin_ext_coord_change
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure] (x x' : M) (R : E → ℝ)
    (hR : AEStronglyMeasurable R (μ.restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).source)) :
    AEStronglyMeasurable (fun y ↦ R y /
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|)
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  apply (hR.aemeasurable.div ?_).aestronglyMeasurable
  refine continuous_abs.measurable.comp_aemeasurable ?_
  refine ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable ?_
  exact aemeasurable_fderivWithin μ (measurableSet_ext_coord_change_source x x')
    (hasFDerivWithinAt_ext_coord_change (I := I) (n := n) hn x x')

/-- The literal source quotient by the forward absolute Jacobian becomes a.e.-strongly
measurable on the honest target after composition with the inverse transition.  This combines
source quotient measurability with the proved inverse pushforward identity; it still does not
assert an `L²` bound for the quotient. -/
theorem aestronglyMeasurable_div_abs_det_comp_inverse_ext_coord_change
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure] (x x' : M) (R : E → ℝ)
    (hR : AEStronglyMeasurable R
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source)) :
    AEStronglyMeasurable
      ((fun y ↦ R y / |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) ∘
        (((extChartAt I x').symm.trans (extChartAt I x)).symm : E → E))
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
  apply aestronglyMeasurable_comp_inverse_ext_coord_change_of_jacobian hn μ x x'
  apply aestronglyMeasurable_jacobianWeighted_restrict_of_restrict μ x x'
  exact aestronglyMeasurable_restrict_div_abs_det_fderivWithin_ext_coord_change hn μ x x' R hR

/-- A compact interior target test transfers the a.e.-strong measurability of an actual
extension-by-zero source pairing to the literal inverse-Jacobian target coefficient times that
test.  The equality is only on the honest target overlap, exactly the measure being used. -/
theorem aestronglyMeasurable_div_abs_det_comp_inverse_ext_coord_change_mul
    [IsManifold I 1 M] (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {R φ : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K)
    (hR : AEStronglyMeasurable (fun y ↦ R y *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y) μ) :
    AEStronglyMeasurable (fun z ↦
      (R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z)
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
  let T := ((extChartAt I x').symm.trans (extChartAt I x))
  have htransport := aestronglyMeasurable_div_abs_det_comp_inverse_ext_coord_change
    (I := I) (n := n) hn μ x x'
    (fun y ↦ R y * indicator (interior T.source)
      (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y) hR.restrict
  apply htransport.congr
  have hTmeas : MeasurableSet T.target := by
    have hStrans : ((extChartAt I x).symm.trans (extChartAt I x')) = T.symm := by rfl
    change MeasurableSet T.symm.source
    rw [← hStrans]
    exact measurableSet_ext_coord_change_source x' x
  filter_upwards [ae_restrict_mem hTmeas] with z hz
  have hzS : T.symm z ∈ T.source := T.map_target hz
  have hT : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) (T.symm z) = z := by
    rw [← PartialEquiv.coe_trans]
    exact T.right_inv hz
  dsimp only [Function.comp_apply]
  rw [indicator_comp_ext_coord_change_eq_on_source x x' hK hKsub hKint hφK (T.symm z) hzS,
    hT]
  ring

/-- A source a.e.-strongly measurable coefficient gives an a.e.-strongly measurable target
pairing with the derivative of a smooth target test through the inverse overlap.  This is only
the left test-pairing measurability needed for change of variables, not an `L²` transport. -/
theorem aestronglyMeasurable_comp_inverse_ext_coord_change_mul_fderiv
    [IsManifold I 1 M] (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {f φ : E → ℝ} (w : E)
    (hf : AEStronglyMeasurable f
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source))
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ) :
    AEStronglyMeasurable (fun z ↦
      f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) * fderiv ℝ φ z w)
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
  have hcomp : AEStronglyMeasurable
      (f ∘ (((extChartAt I x').symm.trans (extChartAt I x)).symm : E → E))
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
    apply aestronglyMeasurable_comp_inverse_ext_coord_change_of_jacobian hn μ x x'
    exact aestronglyMeasurable_jacobianWeighted_restrict_of_restrict μ x x' hf
  exact hcomp.mul
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable

/-- The Jacobian-weighted source pairing of a compact interior target test is exactly its
target-chart Haar pairing, provided the displayed target pullback integrand is a.e. strongly
measurable on the honest target.  The measurability premise is retained rather than inferred from
the source `L²` data; this theorem transports only the left test pairing and does not yet build
the transformed divergence witness. -/
theorem integral_indicator_comp_ext_coord_change_apply_jacobian_eq_target
    [IsManifold I 1 M] (hn : n ≠ 0) (μ : Measure E)
    [μ.IsAddHaarMeasure] (x x' : M) {f φ : E → ℝ} {K : Set E} (w : E)
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K)
    (hg : AEStronglyMeasurable
      (fun z ↦ f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) *
        fderiv ℝ φ z w) (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)) :
    ∫ y, f y * (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (fun z ↦ fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z) w) y) ∂μ =
      ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
        f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) * fderiv ℝ φ z w ∂μ := by
  calc
    ∫ y, f y * (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (fun z ↦ fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z) w) y) ∂μ =
      ∫ y, |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        (f y * indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (fun z ↦ fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z) w) y) ∂μ := by
        refine integral_congr_ae (.of_forall fun y ↦ by ring)
    _ = ∫ y in ((extChartAt I x').symm.trans (extChartAt I x)).source,
        f y * indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
          (fun z ↦ fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z) w) y ∂
          (μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) :=
      integral_eq_setIntegral_withDensity_ext_coord_change_jacobian_of_forall_compl_eq_zero
        hn μ x x' _ (fun y hy ↦ by
          have hyint : y ∉ interior ((extChartAt I x').symm.trans (extChartAt I x)).source :=
            fun hy' ↦ hy (interior_subset hy')
          rw [indicator_of_notMem hyint]
          ring)
    _ = ∫ y in ((extChartAt I x').symm.trans (extChartAt I x)).source,
        f (((extChartAt I x').symm.trans (extChartAt I x)).symm
          ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)) *
          fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) w ∂
          (μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) := by
        apply setIntegral_congr_fun (measurableSet_ext_coord_change_source x x')
        intro y hy
        dsimp only
        rw [indicator_fderiv_comp_ext_coord_change_eq_on_source
          x x' hK hKsub hKint hφK w y hy]
        have hT : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y =
            ((extChartAt I x').symm.trans (extChartAt I x)) y := by
          rw [← PartialEquiv.coe_trans]
        rw [hT, ((extChartAt I x').symm.trans (extChartAt I x)).left_inv hy]
    _ = ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
        f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) * fderiv ℝ φ z w ∂μ :=
      (integral_ext_coord_change_of_jacobian (I := I) (n := n) hn μ x x' hg).symm

/-- The left Jacobian target-test pairing needs no separate target measurability assumption when
the source coefficient is `L²`: its a.e.-strong measurability transports through the proved
inverse-Jacobian measure identity and multiplies the continuous derivative of the test. -/
theorem integral_indicator_comp_ext_coord_change_apply_jacobian_eq_target_of_memLp
    [IsManifold I 1 M] (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {f φ : E → ℝ} {K : Set E} (w : E) (hf : MemLp f 2 μ)
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    ∫ y, f y * (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (fun z ↦ fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z) w) y) ∂μ =
      ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
        f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) * fderiv ℝ φ z w ∂μ := by
  apply integral_indicator_comp_ext_coord_change_apply_jacobian_eq_target hn μ x x'
    w hK hKsub hKint hφK
  exact aestronglyMeasurable_comp_inverse_ext_coord_change_mul_fderiv hn μ x x'
    w hf.aestronglyMeasurable.restrict hφ

/-- A source correction term transports to a target correction coefficient once its honest-source
pullback is exactly the Jacobian times that coefficient.  The target product's a.e. strong
measurability is an explicit premise.  This is the right-hand CoV bridge for the weak identity;
it deliberately does not assert that a concrete quotient-by-Jacobian candidate has that property
or belongs to `L²`. -/
theorem integral_source_indicator_comp_eq_target_of_jacobian_pullback
    [IsManifold I 1 M] (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {R h φ : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K)
    (hpull : ∀ y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source,
      R y = |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        h ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y))
    (hh : AEStronglyMeasurable (fun z ↦ h z * φ z)
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)) :
    ∫ y, R y * indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
      (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y ∂μ =
      ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target, h z * φ z ∂μ := by
  calc
    ∫ y, R y * indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y ∂μ =
      ∫ y, |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        (h ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) *
          indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
            (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y) ∂μ := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        by_cases hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source
        · rw [hpull y hy]
          ring
        · have hyint : y ∉ interior ((extChartAt I x').symm.trans (extChartAt I x)).source :=
            fun hy' ↦ hy (interior_subset hy')
          rw [indicator_of_notMem hyint]
          ring
    _ = ∫ y in ((extChartAt I x').symm.trans (extChartAt I x)).source,
        h ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) *
          indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
            (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y ∂
          (μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) :=
      integral_eq_setIntegral_withDensity_ext_coord_change_jacobian_of_forall_compl_eq_zero
        hn μ x x' _ (fun y hy ↦ by
          have hyint : y ∉ interior ((extChartAt I x').symm.trans (extChartAt I x)).source :=
            fun hy' ↦ hy (interior_subset hy')
          rw [indicator_of_notMem hyint]
          ring)
    _ = ∫ y in ((extChartAt I x').symm.trans (extChartAt I x)).source,
        h ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) *
          φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) ∂
          (μ.withDensity fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|) := by
        apply setIntegral_congr_fun (measurableSet_ext_coord_change_source x x')
        intro y hy
        dsimp only
        rw [indicator_comp_ext_coord_change_eq_on_source x x' hK hKsub hKint hφK y hy]
    _ = ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target, h z * φ z ∂μ :=
      (integral_ext_coord_change_of_jacobian (I := I) (n := n) hn μ x x' hh).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The literal target coefficient obtained by pulling a source correction back through the
inverse transition and dividing by the absolute Jacobian has exactly the required source
Jacobian pullback.  This is pointwise on the honest source; no measurability or `L²` property of
that quotient is asserted here. -/
theorem jacobian_mul_pullback_div_ext_coord_change_eq
    (hn : n ≠ 0) (x x' : M) (R : E → ℝ) (y : E)
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
      (R (((extChartAt I x').symm.trans (extChartAt I x)).symm
        ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm
              ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y))).det|) = R y := by
  have hT : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y =
      ((extChartAt I x').symm.trans (extChartAt I x)) y := by
    rw [← PartialEquiv.coe_trans]
  rw [hT, ((extChartAt I x').symm.trans (extChartAt I x)).left_inv hy]
  exact mul_div_cancel₀ _ (abs_ne_zero.mpr
    (det_ne_zero_fderivWithin_ext_coord_change (I := I) (n := n) hn x x' hy))

/-- The right-hand change-of-variables bridge applies to the literal inverse-Jacobian quotient
whenever the actual extension-by-zero source pairing is a.e.-strongly measurable.  Thus the
target test pairing is now a theorem rather than a retained measurability premise; no `L²`
property of the quotient or weak-derivative witness is asserted. -/
theorem integral_source_indicator_comp_eq_target_of_div_abs_det
    [IsManifold I 1 M] (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {R φ : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K)
    (hR : AEStronglyMeasurable (fun y ↦ R y *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y) μ) :
    ∫ y, R y * indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
      (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y ∂μ =
      ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
        (R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source
              (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z ∂μ := by
  apply integral_source_indicator_comp_eq_target_of_jacobian_pullback hn μ x x'
    hK hKsub hKint hφK
  · intro y hy
    exact (jacobian_mul_pullback_div_ext_coord_change_eq (I := I) (n := n) hn x x' R y hy).symm
  · exact aestronglyMeasurable_div_abs_det_comp_inverse_ext_coord_change_mul
      hn μ x x' hK hKsub hKint hφK hR

/-- The actual differentiated-Jacobian correction from the source weak identity has a proved
target test pairing through the literal inverse transition quotient.  This closes the RHS
change-of-variables/measurability substep for the paper-specific correction, while deliberately
leaving its target `L²` membership and weak-witness role open. -/
theorem integral_jacobian_inverse_weak_correction_indicator_comp_eq_target
    [IsManifold I 1 M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : ι → E → ℝ} (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    {φ : E → ℝ} {K : Set E}
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    ∫ y, (∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
      b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
      fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘
        ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y ∂μ =
      ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
        ((∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source
              (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) w) *
          g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z) +
          f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) *
          fderiv ℝ (fun q ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source q).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source q) w))
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i))) /
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source
              (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z ∂μ := by
  apply integral_source_indicator_comp_eq_target_of_div_abs_det hn μ x x'
    hK hKsub hKint hφK
  exact aestronglyMeasurable_jacobian_inverse_weak_correction_indicator_comp_ext_coord_change
    b x x' w hf hg hφ hK hKsub hKint hφK

/-- For every compact interior target test, the Jacobian source weak identity is now an exact
target test-pairing identity with the literal transformed correction.  Its right coefficient is
only a measurable test pairing here: this theorem neither declares it an `L²` function nor a
target weak derivative. -/
theorem integral_jacobian_inverse_weak_target_test_pairing
    [IsManifold I 1 M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, WeakDeriv.HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    {φ : E → ℝ} {K : Set E}
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    let R : E → ℝ := fun y ↦ (∑ i,
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
        fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)))
    ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
      f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) * fderiv ℝ φ z w ∂μ =
      -∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
        (R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source
              (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z ∂μ := by
  dsimp
  calc
    ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
        f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) * fderiv ℝ φ z w ∂μ =
        ∫ y, f y * (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
            (fun z ↦ fderiv ℝ φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z) w) y) ∂μ :=
      (integral_indicator_comp_ext_coord_change_apply_jacobian_eq_target_of_memLp
        hn μ x x' w hf hφ hK hKsub hKint hφK).symm
    _ = -∫ y, (∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
          fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))) *
          indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
            (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y ∂μ :=
      integral_indicator_comp_ext_coord_change_apply_jacobian_inverse
        b x x' w hweak hf hg hφ hK hKsub hKint hφK
    _ = -∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
        ((∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source
              (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) w) *
          g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z) +
          f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) *
          fderiv ℝ (fun q ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source q).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source q) w))
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i))) /
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source
              (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z ∂μ := by
      rw [integral_jacobian_inverse_weak_correction_indicator_comp_eq_target
        hn μ b x x' w hf hg hφ hK hKsub hKint hφK]

/-- The literal inverse-chart function has the displayed Jacobian correction as a weak
directional derivative on the honest interior target overlap.  This is a genuinely local
raw-Haar witness: compact tests are required to stay in that open set, so no assertion is made
across a chart-overlap or model-boundary edge. -/
theorem hasWeakLineDerivAtOn_jacobian_inverse_weak_target
    [IsManifold I 1 M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, WeakDeriv.HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) :
    let R : E → ℝ := fun y ↦ (∑ i,
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
        fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)))
    WeakDeriv.HasWeakLineDerivAtOn
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (fun z ↦ f (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
      (fun z ↦ R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|)
      w (((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)) := by
  dsimp only
  intro φ hφ hφc hφU
  change ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
      f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) * fderiv ℝ φ z w ∂μ =
    -∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
      ((∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source
              (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) w) *
          g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z) +
          f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) *
          fderiv ℝ (fun q ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans (extChartAt I x)).source q).det| *
            b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source q) w))
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i))) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z ∂μ
  exact integral_jacobian_inverse_weak_target_test_pairing hn μ b x x' w hweak hf hg hφ
    hφc (fun z hz ↦ (hφU hz).1) (fun z hz ↦ (hφU hz).2) (by rfl)

/-- The density cocycle also transports every measurable almost-everywhere predicate across the
actual extended-chart partial equivalence.  This is an a.e.-fact transport statement only; it
neither turns raw-Haar weak identities into weighted ones nor produces a derivative witness. -/
theorem ae_ext_coord_change_of_cocycle (hn : n ≠ 0) (μ : Measure E)
    [μ.IsAddHaarMeasure] (x x' : M) {ρU ρV : E → ℝ≥0∞} (hρV : Measurable ρV)
    (hcoc : ∀ y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source,
      ρU y = ENNReal.ofReal
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|
        * ρV ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y))
    {p : E → Prop} (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂(μ.withDensity ρV).restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target, p z)
      ↔ ∀ᵐ y ∂(μ.withDensity ρU).restrict
        ((extChartAt I x').symm.trans (extChartAt I x)).source,
          p ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) := by
  rw [← map_withDensity_ext_coord_change_of_cocycle hn μ x x' hρV hcoc]
  exact ae_map_iff
    (aemeasurable_restrict_withDensity (measurableSet_ext_coord_change_source x x')
      (hasFDerivWithinAt_ext_coord_change (n := n) hn x x') ρU) hp

/-- Exact `eLpNorm` transport for a scalar or vector-valued function across the two restricted
measures related by the extended-chart density cocycle.  The required strong measurability stays
on the target weighted measure.  This is deliberately not a raw-Haar or weak-derivative claim. -/
theorem eLpNorm_ext_coord_change_of_cocycle {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure] (x x' : M)
    {ρU ρV : E → ℝ≥0∞} (hρV : Measurable ρV)
    (hcoc : ∀ y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source,
      ρU y = ENNReal.ofReal
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|
        * ρV ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y))
    {g : E → F} {p : ℝ≥0∞}
    (hg : AEStronglyMeasurable g ((μ.withDensity ρV).restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target)) :
    eLpNorm g p ((μ.withDensity ρV).restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target)
      = eLpNorm (g ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) p
          ((μ.withDensity ρU).restrict
            ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  rw [← map_withDensity_ext_coord_change_of_cocycle hn μ x x' hρV hcoc] at hg ⊢
  exact eLpNorm_map_measure hg
    (aemeasurable_restrict_withDensity (measurableSet_ext_coord_change_source x x')
      (hasFDerivWithinAt_ext_coord_change (n := n) hn x x') ρU)

/-- The corresponding exact `MemLp` equivalence for the weighted overlap measures.  It gives
the legitimate `L²` transport supplied by the cocycle, without falsely identifying either side
with the raw-Haar weak-derivative measure. -/
theorem memLp_ext_coord_change_of_cocycle {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure] (x x' : M)
    {ρU ρV : E → ℝ≥0∞} (hρV : Measurable ρV)
    (hcoc : ∀ y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source,
      ρU y = ENNReal.ofReal
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|
        * ρV ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y))
    {g : E → F} {p : ℝ≥0∞}
    (hg : AEStronglyMeasurable g ((μ.withDensity ρV).restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target)) :
    MemLp g p ((μ.withDensity ρV).restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target)
      ↔ MemLp (g ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) p
          ((μ.withDensity ρU).restrict
            ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  rw [← map_withDensity_ext_coord_change_of_cocycle hn μ x x' hρV hcoc] at hg ⊢
  exact memLp_map_measure_iff hg
    (aemeasurable_restrict_withDensity (measurableSet_ext_coord_change_source x x')
      (hasFDerivWithinAt_ext_coord_change (n := n) hn x x') ρU)

/-- A raw-Haar `L²` source function pulls back to a raw-Haar `L²` target function after a
compact interior target cutoff.  The proof passes through the exact Jacobian-weighted measure
only on the compact pulled-back support, where the density is controlled; it makes no assertion
about the uncut target pullback. -/
theorem memLp_comp_inverse_ext_coord_change_mul
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {f φ : E → ℝ} (hf : MemLp f 2 μ) {K : Set E}
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    MemLp (fun z ↦ f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) * φ z) 2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
  let T := ((extChartAt I x').symm.trans (extChartAt I x))
  let ψ : E → ℝ := indicator (interior T.source)
    (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm))
  let L : Set E := tsupport ψ
  let J : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |(fderivWithin ℝ
    (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) T.source y).det|
  have hψcont : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) ψ := by
    simpa only [ψ, T] using
      (contDiff_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
        (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) x x' hφ hK hKsub hKint hφK)
  have hψc : HasCompactSupport ψ := by
    simpa only [ψ, T] using
      (hasCompactSupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
        x x' hK hKsub hKint hφK)
  have hL : IsCompact L := by
    simpa only [L, ψ, T] using
      (isCompact_tsupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
        x x' hK hKsub hKint hφK)
  have hLsource : L ⊆ T.source := by
    simpa only [L, ψ, T] using
      (tsupport_indicator_comp_ext_coord_change_subset_interior_source
        x x' hK hKsub hKint hφK).trans interior_subset
  have hraw : MemLp (fun y ↦ f y * ψ y) 2 μ := by
    have htop : MemLp ψ (⊤ : ℝ≥0∞) μ :=
      hψcont.continuous.memLp_top_of_hasCompactSupport hψc μ
    have hmul := hf.mul htop (p := 2) (q := (⊤ : ℝ≥0∞)) (r := 2)
    exact hmul
  have hweightedL : MemLp (fun y ↦ f y * ψ y) 2
      ((μ.withDensity J).restrict L) := by
    simpa only [J, T] using
      (memLp_jacobianWeighted_of_memLp_restrict_ext_coord_change_on_compact
        (μ := μ) x x' hL hLsource (hraw.restrict L))
  have hsource : MemLp (fun y ↦ f y * ψ y) 2 ((μ.withDensity J).restrict T.source) := by
    have hm : AEStronglyMeasurable (fun y ↦ f y * ψ y)
        ((μ.withDensity J).restrict T.source) := by
      apply aestronglyMeasurable_jacobianWeighted_restrict_of_restrict μ x x'
      exact hraw.aestronglyMeasurable.restrict
    apply memLp_iff.mpr
    rw [← eLpNorm_restrict_eq_of_support_subset (s := L) hm]
    · rw [Measure.restrict_restrict_of_subset hLsource]
      exact hweightedL.eLpNorm_lt_top
    · intro y hy
      apply subset_tsupport ψ
      intro hψ
      change f y * ψ y ≠ 0 at hy
      exact hy (by simp [hψ])
  have htarget : AEStronglyMeasurable
      (fun z ↦ f (T.symm z) * φ z) (μ.restrict T.target) := by
    have htransport := aestronglyMeasurable_comp_inverse_ext_coord_change_of_jacobian
      (I := I) hn μ x x' hsource.aestronglyMeasurable
    apply htransport.congr
    have hTmeas : MeasurableSet T.target := by
      have hStrans : ((extChartAt I x).symm.trans (extChartAt I x')) = T.symm := by rfl
      change MeasurableSet T.symm.source
      rw [← hStrans]
      exact measurableSet_ext_coord_change_source x' x
    filter_upwards [ae_restrict_mem hTmeas] with z hz
    have hzS : T.symm z ∈ T.source := T.map_target hz
    have hT : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) (T.symm z) = z := by
      rw [← PartialEquiv.coe_trans]
      exact T.right_inv hz
    change f (T.symm z) * ψ (T.symm z) = f (T.symm z) * φ z
    congr 1
    dsimp only [ψ]
    rw [indicator_comp_ext_coord_change_eq_on_source x x' hK hKsub hKint hφK
      (T.symm z) hzS, hT]
  have hcoc : ∀ y ∈ T.source, J y = ENNReal.ofReal
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) T.source y).det| *
        (1 : E → ℝ≥0∞) ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) := by
    intro y hy
    simp only [J]
    simp
  have hcomp : MemLp ((fun z ↦ f (T.symm z) * φ z) ∘
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) 2
      ((μ.withDensity J).restrict T.source) := by
    apply hsource.ae_eq
    filter_upwards [ae_restrict_mem (measurableSet_ext_coord_change_source x x')] with y hy
    have hT : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y = T y := by
      rw [← PartialEquiv.coe_trans]
    change f y * ψ y = f (T.symm ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)) *
        φ ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)
    rw [hT, T.left_inv hy]
    dsimp only [ψ]
    rw [indicator_comp_ext_coord_change_eq_on_source x x' hK hKsub hKint hφK y hy]
    rw [hT]
  have htarget' : AEStronglyMeasurable (fun z ↦ f (T.symm z) * φ z)
      ((μ.withDensity (1 : E → ℝ≥0∞)).restrict T.target) := by
    simpa only [withDensity_one] using htarget
  simpa only [T, J, withDensity_one] using
    (memLp_ext_coord_change_of_cocycle (I := I) hn μ x x'
      (ρU := J) (ρV := (1 : E → ℝ≥0∞)) (p := 2) measurable_const hcoc htarget').mpr hcomp

/-- A compactly tested source correction that is `L²` on raw Haar measure yields an `L²` literal
inverse-Jacobian target pairing.  The proof uses the compact lower Jacobian bound only for the
tested quotient and then the proved exact cocycle transport.  It does not make the untested
correction globally square-integrable or construct a transformed weak witness. -/
theorem memLp_div_abs_det_comp_inverse_ext_coord_change_mul
    [IsManifold I 2 M] (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {R φ : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K)
    (hR : MemLp (fun y ↦ R y *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y) 2 μ) :
    MemLp (fun z ↦
      (R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z) 2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
  let T := ((extChartAt I x').symm.trans (extChartAt I x))
  have htarget : AEStronglyMeasurable (fun z ↦
      (R (T.symm z) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) T.source
          (T.symm z)).det|) * φ z) (μ.restrict T.target) := by
    simpa only [T] using
      (aestronglyMeasurable_div_abs_det_comp_inverse_ext_coord_change_mul
        (I := I) hn μ x x' hK hKsub hKint hφK hR.aestronglyMeasurable)
  have hcoc : ∀ y ∈ T.source, (fun y ↦ ENNReal.ofReal
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) T.source y).det|) y =
      ENNReal.ofReal |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        T.source y).det| * (1 : E → ℝ≥0∞)
          ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) := by
    intro y hy
    simp
  have htargetWeighted : AEStronglyMeasurable (fun z ↦
      (R (T.symm z) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) T.source
          (T.symm z)).det|) * φ z)
      ((μ.withDensity (1 : E → ℝ≥0∞)).restrict T.target) := by
    simpa only [withDensity_one] using htarget
  have htransport := memLp_ext_coord_change_of_cocycle (I := I) hn μ x x'
    (ρU := fun y ↦ ENNReal.ofReal
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) T.source y).det|)
    (ρV := (1 : E → ℝ≥0∞)) (p := 2) measurable_const hcoc htargetWeighted
  have hsource :=
    memLp_div_abs_det_jacobianWeighted_restrict_source_indicator_comp_ext_coord_change
      (I := I) μ x x' hK hKsub hKint hφK hR
  have hcomp : MemLp ((fun z ↦
      (R (T.symm z) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) T.source
          (T.symm z)).det|) * φ z) ∘
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) 2
      ((μ.withDensity fun y ↦ ENNReal.ofReal
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) T.source y).det|).restrict
        T.source) := by
    apply hsource.ae_eq
    filter_upwards [ae_restrict_mem (measurableSet_ext_coord_change_source x x')] with y hy
    have hT : extChartAt I x ((extChartAt I x').symm y) = T y := by
      change (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y = T y
      rw [← PartialEquiv.coe_trans]
    dsimp only [Function.comp_apply]
    rw [hT, T.left_inv hy,
      indicator_comp_ext_coord_change_eq_on_source x x' hK hKsub hKint hφK y hy]
    simp only [T, Function.comp_apply]
    have hT' : extChartAt I x ((extChartAt I x').symm y) =
        ((extChartAt I x').symm.trans (extChartAt I x)) y := by
      simpa only [T] using hT
    rw [hT']
    ring
  simpa only [T, withDensity_one] using htransport.mpr hcomp

/-- The differentiated-Jacobian correction in the finite smooth vector-field weak formula has
the literal inverse-Jacobian `L²` target pairing for every compact interior target test.  This
is a tested, local conclusion; it is not a target weak-derivative witness or an untested global
integrability assertion. -/
theorem memLp_jacobian_inverse_weak_correction_div_abs_det_comp_inverse
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : ι → E → ℝ} (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    {φ : E → ℝ} {K : Set E}
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ) (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K) :
    let R : E → ℝ := fun y ↦ ∑ i,
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y +
        f y * fderiv ℝ (fun z ↦ |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))
    MemLp (fun z ↦
      (R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z) 2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
  dsimp only
  refine memLp_div_abs_det_comp_inverse_ext_coord_change_mul (I := I)
    (R := fun y ↦ ∑ i,
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y +
        f y * fderiv ℝ (fun z ↦ |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)))
    hn μ x x' hK hKsub hKint hφK ?_
  exact memLp_jacobian_inverse_weak_correction_indicator_comp_ext_coord_change
    b x x' w hf hg hφ hK hKsub hKint hφK

/-- Compact target-local `L²` follows from `L²` after every smooth compact cutoff supported in
the interior overlap.  The cutoff is built in the reverse transition so its support is literally
target-side; the conclusion is only on the prescribed compact measurable restriction. -/
theorem memLp_restrict_of_memLp_mul_compact_target_cutoffs
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x x' : M) {q : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I))
    (hlocal : ∀ χ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ →
      HasCompactSupport χ →
      tsupport χ ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target ∩
        interior (range I) →
      MemLp (fun z ↦ q z * χ z) 2
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)) :
    MemLp q 2 (μ.restrict K) := by
  have hKrev : K ⊆ interior ((extChartAt I x).symm.trans (extChartAt I x')).source := by
    intro z hz
    apply mem_interior_ext_coord_change_source_of_mem_interior_range x' x
    · change z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).symm.source
      simpa only [PartialEquiv.symm_source] using hKsub hz
    · exact hKint hz
  rcases exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change x' x hK hKrev
    with ⟨χ, hχ, hχc, hχsupp, -, hχK⟩
  apply WeakDeriv.memLp_restrict_of_memLp_mul_eq_one_on_restrict
    (μ := μ) hK.measurableSet hKsub
  · apply hlocal χ hχ hχc
    intro z hz
    constructor
    ·
      change z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).symm.source
      simpa only [PartialEquiv.trans_symm_eq_symm_trans_symm, PartialEquiv.symm_symm] using
        interior_subset (hχsupp hz)
    ·
      exact interior_mono (by
        rw [ext_coord_change_source_eq]
        exact inter_subset_right) (hχsupp hz)
  · exact hχK

/-- The inverse-chart pullback of a raw-Haar `L²` source function is raw-Haar `L²` on each
compact subset of the interior target overlap.  Compact localization is essential here: the
statement does not identify the two unrestricted raw-Haar measures. -/
theorem memLp_restrict_comp_inverse_ext_coord_change
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {f : E → ℝ} (hf : MemLp f 2 μ) {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    MemLp (fun z ↦ f (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) 2
      (μ.restrict K) := by
  apply memLp_restrict_of_memLp_mul_compact_target_cutoffs μ x x' hK hKsub hKint
  intro χ hχ hχc hχsupp
  exact memLp_comp_inverse_ext_coord_change_mul hn μ x x' hf hχ hχc
    (fun z hz ↦ (hχsupp hz).1) (fun z hz ↦ (hχsupp hz).2) (by rfl)

/-- The literal inverse-Jacobian correction from the coordinate weak formula is `L²` on each
compact subset of the interior target overlap.  This is obtained by a reverse-chart cutoff and
does not upgrade the correction to an unlocalized or global `L²` function. -/
theorem memLp_restrict_jacobian_inverse_weak_correction_div_abs_det_comp_inverse
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : ι → E → ℝ} (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    let R : E → ℝ := fun y ↦ ∑ i,
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y +
        f y * fderiv ℝ (fun z ↦ |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i))
    MemLp (fun z ↦
      R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) 2
      (μ.restrict K) := by
  dsimp only
  apply memLp_restrict_of_memLp_mul_compact_target_cutoffs μ x x' hK hKsub hKint
  intro χ hχ hχc hχsupp
  exact memLp_jacobian_inverse_weak_correction_div_abs_det_comp_inverse
    hn μ b x x' w hf hg hχ hχc (fun z hz ↦ (hχsupp hz).1)
      (fun z hz ↦ (hχsupp hz).2) (by rfl)

/-- The target overlap derivative witness carries compact-local raw-Haar `L²` control of both
the inverse-chart function and its literal Jacobian correction.  The local `L²` slots use the
same restricted target measure as the weak identity, and remain restricted to compact subsets
of the interior overlap. -/
theorem hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, WeakDeriv.HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) :
    let R : E → ℝ := fun y ↦ (∑ i,
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
        fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)))
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (fun z ↦ f (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
      (fun z ↦ R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|)
      w (((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)) := by
  dsimp only
  constructor
  · exact hasWeakLineDerivAtOn_jacobian_inverse_weak_target hn μ b x x' w hweak hf hg
  · intro K hK hKU
    have hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target :=
      fun z hz ↦ (hKU hz).1
    have hKint : K ⊆ interior (range I) := fun z hz ↦ (hKU hz).2
    constructor
    · rw [Measure.restrict_restrict_of_subset hKsub]
      exact memLp_restrict_comp_inverse_ext_coord_change hn μ x x' hf hK hKsub hKint
    · rw [Measure.restrict_restrict_of_subset hKsub]
      exact memLp_restrict_jacobian_inverse_weak_correction_div_abs_det_comp_inverse
        hn μ b x x' w hf hg hK hKsub hKint

/-- A compact target first representative which agrees pointwise with the proved
Jacobian-divided weak representative can be used as the middle slot of an ordered local second
weak witness.  The second derivative remains the separately supplied local witness `D`; this
does not claim an unlocalized quotient differentiation formula. -/
theorem hasWeakSecondLineDerivAtOnLocallyL2_jacobian_inverse_weak_target_of_first_eq
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w v : E)
    {f : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, WeakDeriv.HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    {K : Set E} (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) {L D : E → ℝ}
    (hL : ∀ z ∈ K,
      (∑ i, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) w) *
        g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z) +
        f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) *
        fderiv ℝ (fun y ↦ |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w))
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i))) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det| = L z)
    (HD : WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) L D v K) :
    WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (fun z ↦ f (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) L D w v K := by
  have Hfirst := hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target (I := I) (n := n)
    hn μ b x x' w hweak hf hg
  have HfirstK := Hfirst.restrict (fun z hz ↦ ⟨hKtarget hz, hKint hz⟩)
  exact HfirstK.second_congr_on HD hL

/-- A source first weak-derivative witness can itself be transported to the target overlap when
the source has an ordered basis-indexed second weak witness.  For fixed `i`, the theorem uses
`h i j` as the derivative of `g i` in direction `b j`; it is therefore the genuine derivative
input needed for the next second-order chart calculation.  It does not yet differentiate the
full Jacobian-corrected target first witness or assert a transformed second derivative. -/
theorem hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target_of_second
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : ι → E → ℝ} {h : ι → ι → E → ℝ}
    (hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAt μ f (g i) (h i j) (b i) (b j))
    (hg : ∀ i, MemLp (g i) 2 μ) (hh : ∀ i j, MemLp (h i j) 2 μ) (i : ι) :
    let R : E → ℝ := fun y ↦ (∑ j,
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord j (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * h i j y + g i y *
        fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord j (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b j)))
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (fun z ↦ g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
      (fun z ↦ R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|)
      w (((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)) := by
  exact hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target hn μ b x x' w
    (f := g i) (g := fun j ↦ h i j) (fun j ↦ (hweak i j).2) (hg i) (fun j ↦ hh i j)

/-- A target-side compact-local weak witness can be multiplied by one coordinate of the reverse
transition derivative on a compact interior overlap piece.  The cutoff is globally smooth and
has value one with zero derivative on the compact set; hence callers may use
`inverse_fderivWithin_ext_coord_change_eq_fderivWithin_symm` to identify this coefficient with
the direct inverse-differential coordinate.  This is the actual local product assembly for one
term, not the finite sum or the derivative of the remaining Jacobian correction. -/
theorem WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_reverse_coeff_mul
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*}
    (b : Module.Basis ι ℝ E) (i : ι) (x x' : M) (w v : E)
    {f g : E → ℝ} {U : Set E}
    (H : WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) f g v U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ χ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ interior ((extChartAt I x).symm.trans (extChartAt I x')).source ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧ (∀ z ∈ K, χ z = 1 ∧ fderiv ℝ χ z = 0) ∧
      let A : E → ℝ := fun z ↦ χ z * b.coord i
        (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
          ((extChartAt I x).symm.trans (extChartAt I x')).source z w)
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
        (fun z ↦ A z * f z)
        (fun z ↦ A z * g z + f z * fderiv ℝ A z v) v K := by
  have hKrev : K ⊆ interior ((extChartAt I x).symm.trans (extChartAt I x')).source := by
    intro z hz
    apply mem_interior_ext_coord_change_source_of_mem_interior_range x' x
    · change z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).symm.source
      simpa only [PartialEquiv.symm_source] using hKtarget hz
    · exact hKint hz
  rcases exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change_fderiv_eq_zero
      x' x hK hKrev with ⟨χ, hχ, hχc, hχsupp, hχone, hχK⟩
  refine ⟨χ, hχ, hχc, hχsupp, hχone, hχK, ?_⟩
  have hA := contDiff_mul_coord_apply_fderivWithin_ext_coord_change b i x' x w hχ hχsupp
  exact (H.restrict hKU).mul_smooth_locallyL2 hA

/-- A single smooth cutoff on the reverse transition source simultaneously carries a finite
family of target local weak witnesses through the reverse-derivative coefficients.  The result
is deliberately stated on the chosen smaller test domain: it is the principal finite sum only,
and contains neither the inverse-Jacobian correction nor its derivative. -/
theorem WeakDeriv.HasWeakLineDerivAtOnLocallyL2.reverse_coeff_finset_sum_mul
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (s : Finset ι) (x x' : M) (w v : E)
    {f g : ι → E → ℝ} {U K : Set E}
    (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) (f i) (g i) v U)
    (hKU : K ⊆ U) {χ : E → ℝ}
    (hχ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ)
    (hχsupp : tsupport χ ⊆ interior ((extChartAt I x).symm.trans (extChartAt I x')).source) :
    let A : ι → E → ℝ := fun i z ↦ χ z * b.coord i
      (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
        ((extChartAt I x).symm.trans (extChartAt I x')).source z w)
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (fun z ↦ s.sum fun i ↦ A i z * f i z)
      (fun z ↦ s.sum fun i ↦ A i z * g i z + f i z * fderiv ℝ (A i) z v) v K := by
  dsimp only
  apply WeakDeriv.HasWeakLineDerivAtOnLocallyL2.finset_sum s
  intro i
  have hA := contDiff_mul_coord_apply_fderivWithin_ext_coord_change b i x' x w hχ hχsupp
  exact (H i).restrict hKU |>.mul_smooth_locallyL2 hA

/-- On a compact interior target-overlap piece, one cutoff can be chosen for an entire finite
principal sum.  The cutoff is one and has zero derivative on that piece, while the conclusion
remains solely the localized finite principal sum and intentionally omits the Jacobian
correction. -/
theorem WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_reverse_coeff_finset_sum_mul
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (s : Finset ι) (x x' : M) (w v : E)
    {f g : ι → E → ℝ} {U K : Set E}
    (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) (f i) (g i) v U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ χ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ interior ((extChartAt I x).symm.trans (extChartAt I x')).source ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧ (∀ z ∈ K, χ z = 1 ∧ fderiv ℝ χ z = 0) ∧
      let A : ι → E → ℝ := fun i z ↦ χ z * b.coord i
        (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
          ((extChartAt I x).symm.trans (extChartAt I x')).source z w)
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
        (fun z ↦ s.sum fun i ↦ A i z * f i z)
        (fun z ↦ s.sum fun i ↦ A i z * g i z + f i z * fderiv ℝ (A i) z v) v K := by
  have hKrev : K ⊆ interior ((extChartAt I x).symm.trans (extChartAt I x')).source := by
    intro z hz
    apply mem_interior_ext_coord_change_source_of_mem_interior_range x' x
    · change z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).symm.source
      simpa only [PartialEquiv.symm_source] using hKtarget hz
    · exact hKint hz
  rcases exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change_fderiv_eq_zero
      x' x hK hKrev with ⟨χ, hχ, hχc, hχsupp, hχone, hχK⟩
  refine ⟨χ, hχ, hχc, hχsupp, hχone, hχK, ?_⟩
  exact WeakDeriv.HasWeakLineDerivAtOnLocallyL2.reverse_coeff_finset_sum_mul
    μ b s x x' w v H hKU hχ hχsupp

/-- The finite principal part of the transformed first witness has an actual compact-local weak
derivative when every source first witness has the ordered second weak witnesses.  The first
summand is the reverse-coefficient product rule and the second is the transported derivative of
each source witness.  This does not claim that their sum is the derivative of the full target
first witness: the differentiated Jacobian correction remains a separate term. -/
theorem exists_reverse_coeff_finset_sum_mul_of_second
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w v : E)
    {f : E → ℝ} {g : ι → E → ℝ} {h : ι → ι → E → ℝ}
    (hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAt μ f (g i) (h i j) (b i) (b j))
    (hg : ∀ i, MemLp (g i) 2 μ) (hh : ∀ i j, MemLp (h i j) 2 μ)
    {K : Set E} (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    let G : ι → E → ℝ := fun i z ↦ g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z)
    let Q : ι → E → ℝ := fun i z ↦
      (∑ j, (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det| *
          b.coord j (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) v) *
          h i j (((extChartAt I x').symm.trans (extChartAt I x)).symm z) +
          g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z) *
          fderiv ℝ (fun y ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘
            ↑(extChartAt I x').symm) ((extChartAt I x').symm.trans
              (extChartAt I x)).source y).det| *
            b.coord j (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source y) v))
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b j))) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|
    ∃ χ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ interior ((extChartAt I x).symm.trans (extChartAt I x')).source ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧ (∀ z ∈ K, χ z = 1 ∧ fderiv ℝ χ z = 0) ∧
      let A : ι → E → ℝ := fun i z ↦ χ z * b.coord i
        (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
          ((extChartAt I x).symm.trans (extChartAt I x')).source z w)
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
        (fun z ↦ Finset.univ.sum fun i ↦ A i z * G i z)
        (fun z ↦ Finset.univ.sum fun i ↦ A i z * Q i z + G i z * fderiv ℝ (A i) z v) v K := by
  classical
  dsimp only
  exact WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_reverse_coeff_finset_sum_mul
    μ b Finset.univ x x' w v
    (fun i ↦ hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target_of_second
      hn μ b x x' v hweak hg hh i)
    hK (fun _ hz ↦ ⟨hKtarget hz, hKint hz⟩) hKtarget hKint

/-- The full literal transformed first-order expression has a compact-local weak derivative
when the source has the ordered basis-indexed second weak data.  The function slot is exactly
the finite reverse-coefficient term plus the unlocalized Jacobian correction on `K`.  Only the
existence of its local weak derivative is asserted: its representative still comes from the
localized product construction and is not identified with a derivative of the literal quotient. -/
theorem exists_weakLineDerivAtOnLocallyL2_full_transformed_first_of_second
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w v : E)
    {f : E → ℝ} {g : ι → E → ℝ} {h : ι → ι → E → ℝ}
    (hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAt μ f (g i) (h i j) (b i) (b j))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) (hh : ∀ i j, MemLp (h i j) 2 μ)
    {K : Set E} (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ D : E → ℝ, WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (fun z ↦
        (∑ i, b.coord i (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
          ((extChartAt I x).symm.trans (extChartAt I x')).source z w) *
          g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) +
        ((∑ i, fderiv ℝ (fun y ↦ |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y) w))
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i)) /
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) *
          f (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) D v K := by
  classical
  have HF := hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target (I := I) (n := n)
    hn μ b x x' v (fun i ↦ (hweak i i).1) hf hg
  rcases exists_reverse_coeff_finset_sum_mul_of_second hn μ b x x' w v hweak hg hh hK
      hKtarget hKint with ⟨α, hα, hαc, hαsupp, hαone, hαK, HP⟩
  rcases exists_contDiff_cutoff_one_on_compact_inverse_image_ext_coord_change_fderiv_eq_zero
      x x' hK hKtarget hKint with ⟨χ, hχ, hχc, hχsupp, hχK⟩
  rcases HP.exists_add_mul_jacobian_correction_quotient_eq_on μ b x x' w v HF hχ hχsupp hK
      hKtarget hKint hχK with ⟨η, hη, hηc, hηsupp, hηone, hηK, hCeq, Hη⟩
  refine ⟨_, Hη.congr_on ?_ (fun _ _ ↦ rfl)⟩
  intro z hz
  dsimp only
  rw [(hαK z hz).1, (hηK z hz).1]
  simp only [one_mul]
  rw [hCeq z hz]

/-- The literal first representative obtained by differentiating a source weak representative
through an honest chart transition.  It is a named formula only: no regularity claim is contained
in this definition. -/
def fullTransformedFirst {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (x x' : M) (w : E) (f : E → ℝ) (g : ι → E → ℝ) : E → ℝ := fun z ↦
  (∑ i, b.coord i (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
    ((extChartAt I x).symm.trans (extChartAt I x')).source z w) *
    g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) +
  ((∑ i, fderiv ℝ (fun y ↦ |(fderivWithin ℝ
    (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
    ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
    b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y) w))
    (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i)) /
    |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source
      (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) *
    f (((extChartAt I x').symm.trans (extChartAt I x)).symm z)

/-- The literal transformed first-order expression itself is the middle slot of a compact-local
ordered target second weak witness.  Its final derivative representative is existential and
localized; no derivative of the unlocalized Jacobian quotient is asserted. -/
theorem exists_weakSecondLineDerivAtOnLocallyL2_full_transformed_first_of_second
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w v : E)
    {f : E → ℝ} {g : ι → E → ℝ} {h : ι → ι → E → ℝ}
    (hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAt μ f (g i) (h i j) (b i) (b j))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) (hh : ∀ i j, MemLp (h i j) 2 μ)
    {K : Set E} (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    let L : E → ℝ := fun z ↦
      (∑ i, b.coord i (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
        ((extChartAt I x).symm.trans (extChartAt I x')).source z w) *
        g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) +
      ((∑ i, fderiv ℝ (fun y ↦ |(fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w))
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i)) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) *
        f (((extChartAt I x').symm.trans (extChartAt I x)).symm z)
    ∃ D : E → ℝ, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (fun z ↦ f (((extChartAt I x').symm.trans (extChartAt I x)).symm z)) L D w v K := by
  dsimp only
  rcases exists_weakLineDerivAtOnLocallyL2_full_transformed_first_of_second
      hn μ b x x' w v hweak hf hg hh hK hKtarget hKint with ⟨D, HD⟩
  refine ⟨D, hasWeakSecondLineDerivAtOnLocallyL2_jacobian_inverse_weak_target_of_first_eq
    hn μ b x x' w v (fun i ↦ (hweak i i).1) hf hg hKtarget hKint ?_ HD⟩
  intro z hz
  exact (transformed_first_eq_jacobian_inverse_weak_representative hn b x x' w (hKtarget hz)).symm

/-- The preceding compact-local target witness with its literal first representative exposed by
`fullTransformedFirst`.  This is a definitional restatement only, intended for later family-level
selection; it supplies no new regularity or chart-transition identity. -/
theorem exists_weakSecondLineDerivAtOnLocallyL2_fullTransformedFirst_of_second
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w v : E)
    {f : E → ℝ} {g : ι → E → ℝ} {h : ι → ι → E → ℝ}
    (hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAt μ f (g i) (h i j) (b i) (b j))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) (hh : ∀ i j, MemLp (h i j) 2 μ)
    {K : Set E} (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ D : E → ℝ, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (fun z ↦ f (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
      (fullTransformedFirst (I := I) b x x' w f g) D w v K := by
  exact exists_weakSecondLineDerivAtOnLocallyL2_full_transformed_first_of_second
    hn μ b x x' w v hweak hf hg hh hK hKtarget hKint

/-- The named transformed first representatives for a finite source basis admit one coherent
family of compact-local ordered second witnesses on the target overlap.  This is finite classical
choice over the displayed basis indices only; it neither makes the representatives compatible in
arbitrary directions nor promotes the local overlap statement to global chart `H²`. -/
theorem exists_fullTransformedFirst_second_family_of_second
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M)
    {f : E → ℝ} {g : ι → E → ℝ} {h : ι → ι → E → ℝ}
    (hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAt μ f (g i) (h i j) (b i) (b j))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) (hh : ∀ i j, MemLp (h i j) 2 μ)
    {K : Set E} (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ D : ι → ι → E → ℝ, ∀ i j,
      WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
        (fun z ↦ f (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
        (fullTransformedFirst (I := I) b x x' (b i) f g) (D i j) (b i) (b j) K := by
  apply WeakDeriv.exists_second_family_of_forall
  intro i j
  exact exists_weakSecondLineDerivAtOnLocallyL2_fullTransformedFirst_of_second
    hn μ b x x' (b i) (b j) hweak hf hg hh hK hKtarget hKint

omit [FiniteDimensional ℝ E] in
/-- On an honest target overlap, the generic local-`L²` pairing theorem specializes without any
measure identification beyond the explicit nested restriction equality.  This is the reusable
non-vacuity bridge for local target weak witnesses; it does not assert a global raw-Haar identity
outside the target overlap. -/
theorem WeakDeriv.HasWeakLineDerivAtOnLocallyL2.integrable_pairings_target_restrict
    (μ : Measure E) [μ.IsAddHaarMeasure] (x x' : M)
    {f g φ : E → ℝ} {v : E} {U K : Set E}
    (H : WeakDeriv.HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) f g v U)
    (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKU : K ⊆ U)
    (hφ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφK : tsupport φ ⊆ K) :
    Integrable (fun z ↦ f z * fderiv ℝ φ z v)
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) ∧
      Integrable (fun z ↦ g z * φ z)
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) ∧
      ∫ z, f z * fderiv ℝ φ z v ∂(μ.restrict
        ((extChartAt I x').symm.trans (extChartAt I x)).target) =
        - ∫ z, g z * φ z ∂(μ.restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
  exact H.integrable_pairings_of_restrict_eq (μ := μ) Measure.restrict_le_self
    (Measure.restrict_restrict_of_subset hKtarget) hK hKU hφ hφc hφK

/-- The literal inverse-Jacobian target formula has genuinely integrable two-sided pairings for
every smooth compact test in the interior overlap.  This is the non-vacuous compact-test form of
the local weak derivative, and remains deliberately restricted to the honest target overlap. -/
theorem integrable_pairings_jacobian_inverse_weak_target
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M] [IsManifold I 2 M]
    (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, WeakDeriv.HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) :
    let R : E → ℝ := fun y ↦ (∑ i,
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y + f y *
        fderiv ℝ (fun z ↦ |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)))
    ∀ {K : Set E}, IsCompact K →
      K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target →
      K ⊆ interior (range I) →
      ∀ φ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ K →
        Integrable (fun z ↦
          f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) * fderiv ℝ φ z w)
          (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) ∧
        Integrable (fun z ↦
          (R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
            |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z)
          (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) ∧
        (∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
          f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) * fderiv ℝ φ z w ∂μ) =
          - ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
            (R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
              |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
                ((extChartAt I x').symm.trans (extChartAt I x)).source
                  (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z ∂μ := by
  dsimp only
  intro K hK hKtarget hKint φ hφ hφc hφK
  exact (hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target
    hn μ b x x' w hweak hf hg).integrable_pairings_target_restrict μ x x' hK hKtarget
      (fun z hz ↦ ⟨hKtarget hz, hKint hz⟩) hφ hφc hφK

/-- A compactly tested source correction has, in one interface, both its exact target pairing
and the target `L²` membership of that same literal inverse-Jacobian product.  This packages
only test-level data: it does not claim that the quotient is an untested global function or that
the pairing defines a target weak derivative. -/
theorem integral_source_indicator_comp_eq_target_of_div_abs_det_memLp
    [IsManifold I 2 M] (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x x' : M) {R φ : E → ℝ} {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) (hφK : tsupport φ ⊆ K)
    (hR : MemLp (fun y ↦ R y *
      indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
        (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y) 2 μ) :
    (∫ y, R y * indicator (interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
      (φ ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) y ∂μ) =
      ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
        (R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source
              (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z ∂μ ∧
      MemLp (fun z ↦
        (R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source
              (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z) 2
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
  constructor
  · exact integral_source_indicator_comp_eq_target_of_div_abs_det (I := I) hn μ x x'
      hK hKsub hKint hφK hR.aestronglyMeasurable
  · exact memLp_div_abs_det_comp_inverse_ext_coord_change_mul (I := I) hn μ x x'
      hK hKsub hKint hφK hR

end Manifold

/-! ## 5. Non-vacuity on a manifold WITH boundary carrying two DISTINCT charts.

The instantiation is `M = Set.Icc (0:ℝ) 1`, whose atlas has two genuinely different charts
(`charts_ne`).  Everything is explicit: `ρV = 1`, `ρU` = the Jacobian factor, the cocycle
holding by `mul_one`.  The overlap and its image are shown to have strictly positive Lebesgue
measure, so `capstone_applied` is not an identity between null measures — `capstone_nondegenerate`
records that its two sides have positive total mass.

A remark on why this example and not the obvious one: `EuclideanHalfSpace m` charted on itself
looks like the natural test, but its atlas is a singleton, every transition map is the identity
and the densities are never instantiated — it verifies nothing. -/

section NonVacuity

open scoped Manifold

instance : Fact ((0:ℝ) < 1) := ⟨by norm_num⟩

abbrev MIcc := Set.Icc (0:ℝ) 1

def pq : MIcc := ⟨1/4, by constructor <;> norm_num⟩

theorem chart_bot : chartAt (EuclideanHalfSpace 1) (⊥ : MIcc) = IccLeftChart 0 1 :=
  Icc_chartedSpaceChartAt_of_le_top (by norm_num)

theorem chart_top : chartAt (EuclideanHalfSpace 1) (⊤ : MIcc) = IccRightChart 0 1 :=
  Icc_chartedSpaceChartAt_of_top_le (by norm_num)

/-- the two charts really are different: the atlas is not a singleton. -/
theorem charts_ne : chartAt (EuclideanHalfSpace 1) (⊥ : MIcc)
    ≠ chartAt (EuclideanHalfSpace 1) (⊤ : MIcc) := by
  rw [chart_bot, chart_top]
  intro h
  have := congrArg (fun e => e (pq : MIcc)) h
  simp only [IccLeftChart_apply, IccRightChart_apply] at this
  have h2 := congrArg (fun z : EuclideanHalfSpace 1 => z.val 0) this
  norm_num [pq] at h2

theorem pq_mem_bot : (pq : MIcc) ∈ (chartAt (EuclideanHalfSpace 1) (⊥ : MIcc)).source := by
  rw [chart_bot]; show (pq : ℝ) < 1; norm_num [pq]

theorem pq_mem_top : (pq : MIcc) ∈ (chartAt (EuclideanHalfSpace 1) (⊤ : MIcc)).source := by
  rw [chart_top]; show (0:ℝ) < (pq : ℝ); norm_num [pq]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

theorem mem_ext_coord_change_source {x x' : M} (p : M)
    (hp' : p ∈ (chartAt H x').source) (hp : p ∈ (chartAt H x).source) :
    extChartAt I x' p ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  have hp'e : p ∈ (extChartAt I x').source := by rwa [extChartAt_source]
  have hpe : p ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage]
  refine ⟨(extChartAt I x').map_source hp'e, ?_⟩
  rw [PartialEquiv.left_inv _ hp'e]
  exact hpe

/-- the chart overlap `U` of the two Icc charts is NON-EMPTY. -/
theorem overlap_nonempty :
    (((extChartAt (𝓡∂ 1) (⊥ : MIcc)).symm.trans
      (extChartAt (𝓡∂ 1) (⊤ : MIcc))).source).Nonempty :=
  ⟨_, mem_ext_coord_change_source (I := 𝓡∂ 1) (x := (⊤ : MIcc)) (x' := (⊥ : MIcc))
    pq pq_mem_bot pq_mem_top⟩

/-- the transition map and its natural domain -/
def Utrans : Set (EuclideanSpace ℝ (Fin 1)) :=
  ((extChartAt (𝓡∂ 1) (⊥ : MIcc)).symm.trans (extChartAt (𝓡∂ 1) (⊤ : MIcc))).source

def ftrans : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  ↑(extChartAt (𝓡∂ 1) (⊤ : MIcc)) ∘ ↑(extChartAt (𝓡∂ 1) (⊥ : MIcc)).symm

/-- the Jacobian factor of the transition map: an EXPLICIT density -/
def Jtrans : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
  fun y => ENNReal.ofReal |(fderivWithin ℝ ftrans Utrans y).det|

/-- **The capstone, applied with completely explicit data.**  No hypothesis is left
open: `ρV = 1`, `ρU = Jtrans`, the cocycle holds by `mul_one`. -/
theorem capstone_applied :
    Measure.map ftrans ((volume.withDensity Jtrans).restrict Utrans)
      = volume.restrict ((extChartAt (𝓡∂ 1) (⊥ : MIcc)).symm.trans
          (extChartAt (𝓡∂ 1) (⊤ : MIcc))).target := by
  have h := map_withDensity_ext_coord_change_of_cocycle
    (I := 𝓡∂ 1) (M := MIcc) (n := 2) (by norm_num)
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (⊤ : MIcc) (⊥ : MIcc)
    (ρU := Jtrans) (ρV := fun _ => (1 : ℝ≥0∞)) measurable_const
    (fun y _ => (mul_one _).symm)
  rw [show ((fun _ => (1 : ℝ≥0∞)) : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) = 1 from rfl,
    withDensity_one] at h
  exact h

/-- and the set it speaks about is not empty -/
theorem Utrans_nonempty : Utrans.Nonempty := overlap_nonempty


/-! ### is the overlap merely non-empty, or does it have POSITIVE MEASURE? -/

/-- the open strip `0 < v 0 < 1` in the model space -/
def Sopen : Set (EuclideanSpace ℝ (Fin 1)) := {v | 0 < v 0 ∧ v 0 < 1}

theorem isOpen_Sopen : IsOpen Sopen := by
  have hc : Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
    @PiLp.continuous_apply 2 (Fin 1) (fun _ => ℝ) _ 0
  exact (isOpen_Ioo.preimage hc)

theorem Sopen_nonempty : Sopen.Nonempty := by
  refine ⟨(WithLp.toLp 2 fun _ => (1/2 : ℝ)), ?_, ?_⟩ <;> norm_num

theorem Sopen_subset : Sopen ⊆ Utrans := by
  rintro v ⟨hv0, hv1⟩
  have hp : (⟨v 0, ⟨hv0.le, hv1.le⟩⟩ : MIcc) ∈
      (chartAt (EuclideanHalfSpace 1) (⊥ : MIcc)).source := by
    rw [chart_bot]; exact hv1
  have hp' : (⟨v 0, ⟨hv0.le, hv1.le⟩⟩ : MIcc) ∈
      (chartAt (EuclideanHalfSpace 1) (⊤ : MIcc)).source := by
    rw [chart_top]; exact hv0
  have hmem := mem_ext_coord_change_source (I := 𝓡∂ 1) (x := (⊤ : MIcc)) (x' := (⊥ : MIcc))
    (⟨v 0, ⟨hv0.le, hv1.le⟩⟩ : MIcc) hp hp'
  have hval : extChartAt (𝓡∂ 1) (⊥ : MIcc) (⟨v 0, ⟨hv0.le, hv1.le⟩⟩ : MIcc) = v := by
    rw [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply, chart_bot]
    ext i
    have : i = 0 := Subsingleton.elim i 0
    subst this
    simp [IccLeftChart_apply, modelWithCornersEuclideanHalfSpace]
  rw [hval] at hmem
  exact hmem

/-- **the chart overlap has strictly positive Lebesgue measure**: the capstone applied
above is not a statement about a null set. -/
theorem Utrans_volume_pos : 0 < volume Utrans :=
  lt_of_lt_of_le (isOpen_Sopen.measure_pos volume Sopen_nonempty)
    (measure_mono Sopen_subset)


/-! ### and the TARGET too, so the conclusion is an identity between two measures of
positive total mass -/

def Ttrans : Set (EuclideanSpace ℝ (Fin 1)) :=
  ((extChartAt (𝓡∂ 1) (⊥ : MIcc)).symm.trans (extChartAt (𝓡∂ 1) (⊤ : MIcc))).target

theorem Ttrans_eq : Ttrans =
    ((extChartAt (𝓡∂ 1) (⊤ : MIcc)).symm.trans (extChartAt (𝓡∂ 1) (⊥ : MIcc))).source := by
  rw [Ttrans, PartialEquiv.trans_target, PartialEquiv.trans_source, PartialEquiv.symm_source,
    PartialEquiv.symm_target]

theorem Sopen_subset_target : Sopen ⊆ Ttrans := by
  rintro v ⟨hv0, hv1⟩
  rw [Ttrans_eq]
  have hb : (⟨1 - v 0, by constructor <;> [linarith; linarith]⟩ : MIcc) ∈
      (chartAt (EuclideanHalfSpace 1) (⊥ : MIcc)).source := by
    rw [chart_bot]; show (1 : ℝ) - v 0 < 1; linarith
  have ht : (⟨1 - v 0, by constructor <;> [linarith; linarith]⟩ : MIcc) ∈
      (chartAt (EuclideanHalfSpace 1) (⊤ : MIcc)).source := by
    rw [chart_top]; show (0 : ℝ) < 1 - v 0; linarith
  have hmem := mem_ext_coord_change_source (I := 𝓡∂ 1) (x := (⊥ : MIcc)) (x' := (⊤ : MIcc))
    (⟨1 - v 0, by constructor <;> [linarith; linarith]⟩ : MIcc) ht hb
  have hval : extChartAt (𝓡∂ 1) (⊤ : MIcc)
      (⟨1 - v 0, by constructor <;> [linarith; linarith]⟩ : MIcc) = v := by
    rw [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply, chart_top]
    ext i
    have : i = 0 := Subsingleton.elim i 0
    subst this
    simp [IccRightChart_apply, modelWithCornersEuclideanHalfSpace]
  rw [hval] at hmem
  exact hmem

theorem Ttrans_volume_pos : 0 < volume Ttrans :=
  lt_of_lt_of_le (isOpen_Sopen.measure_pos volume Sopen_nonempty)
    (measure_mono Sopen_subset_target)

/-- consequently the identity proved by the capstone equates two measures of positive,
finite total mass; it is not `0 = 0`. -/
theorem capstone_nondegenerate :
    0 < (Measure.map ftrans ((volume.withDensity Jtrans).restrict Utrans)) univ := by
  rw [capstone_applied, Measure.restrict_apply_univ]
  exact Ttrans_volume_pos


end NonVacuity

end SteklovLean

section AxiomCheck
/-- info: 'SteklovLean.map_withDensity_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.map_withDensity_comp
/-- info: 'SteklovLean.lintegral_image_withDensity_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.lintegral_image_withDensity_of_cocycle
/-- info: 'SteklovLean.map_withDensity_restrict_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.map_withDensity_restrict_of_cocycle
/-- info: 'SteklovLean.aemeasurable_restrict_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.aemeasurable_restrict_withDensity
/-- info: 'SteklovLean.measure_image_inter_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.measure_image_inter_of_cocycle
/-- info: 'SteklovLean.lintegral_withDensity_image_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.lintegral_withDensity_image_of_cocycle
/-- info: 'SteklovLean.integral_withDensity_image_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_withDensity_image_of_cocycle
/-- info: 'SteklovLean.map_withDensity_source_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.map_withDensity_source_of_cocycle
/-- info: 'SteklovLean.density_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.density_map
/-- info: 'SteklovLean.density_map_clm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.density_map_clm
/-- info: 'SteklovLean.ext_coord_change_source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ext_coord_change_source_eq
/-- info: 'SteklovLean.measurableSet_ext_coord_change_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.measurableSet_ext_coord_change_source
/-- info: 'SteklovLean.mem_interior_ext_coord_change_source_of_mem_interior_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.mem_interior_ext_coord_change_source_of_mem_interior_range
/-- info: 'SteklovLean.mem_interior_range_ext_coord_change_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.mem_interior_range_ext_coord_change_iff
/-- info: 'SteklovLean.uniqueDiffOn_ext_coord_change_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.uniqueDiffOn_ext_coord_change_source
/-- info: 'SteklovLean.injOn_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.injOn_ext_coord_change
/-- info: 'SteklovLean.hasFDerivWithinAt_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.hasFDerivWithinAt_ext_coord_change
/-- info: 'SteklovLean.isInvertible_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.isInvertible_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.inverse_fderivWithin_ext_coord_change_eq_fderivWithin_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.inverse_fderivWithin_ext_coord_change_eq_fderivWithin_symm
/-- info: 'SteklovLean.sum_reverse_coord_mul_eq_div_abs_det_sum_mul_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.sum_reverse_coord_mul_eq_div_abs_det_sum_mul_coord
/-- info: 'SteklovLean.finset_sum_mul_add_div_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.finset_sum_mul_add_div_eq
/-- info: 'SteklovLean.finset_sum_mul_add_div_eq_sum_add_sum_div_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.finset_sum_mul_add_div_eq_sum_add_sum_div_mul
/-- info: 'SteklovLean.finset_sum_mul_div_add_sum_div_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.finset_sum_mul_div_add_sum_div_mul_eq
/-- info: 'SteklovLean.transformed_first_eq_jacobian_inverse_weak_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.transformed_first_eq_jacobian_inverse_weak_representative
/-- info: 'SteklovLean.det_ne_zero_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.det_ne_zero_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.contDiff_continuousLinearMap_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiff_continuousLinearMap_det
/-- info: 'SteklovLean.contDiffOn_abs_det_fderivWithin_ext_coord_change_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiffOn_abs_det_fderivWithin_ext_coord_change_interior
/-- info: 'SteklovLean.eventually_abs_det_fderivWithin_ext_coord_change_pos_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.eventually_abs_det_fderivWithin_ext_coord_change_pos_of_mem_interior_source
/-- info: 'SteklovLean.continuousOn_abs_det_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.continuousOn_abs_det_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.exists_pos_le_abs_det_fderivWithin_ext_coord_change_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_pos_le_abs_det_fderivWithin_ext_coord_change_on_compact
/-- info: 'SteklovLean.exists_pos_abs_det_fderivWithin_ext_coord_change_bounds_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_pos_abs_det_fderivWithin_ext_coord_change_bounds_on_compact
/-- info: 'SteklovLean.smul_restrict_le_jacobianWeighted_ext_coord_change_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.smul_restrict_le_jacobianWeighted_ext_coord_change_on_compact
/-- info: 'SteklovLean.jacobianWeighted_restrict_le_smul_ext_coord_change_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.jacobianWeighted_restrict_le_smul_ext_coord_change_on_compact
/-- info: 'SteklovLean.memLp_restrict_of_memLp_jacobianWeighted_ext_coord_change_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.memLp_restrict_of_memLp_jacobianWeighted_ext_coord_change_on_compact
/-- info: 'SteklovLean.memLp_jacobianWeighted_of_memLp_restrict_ext_coord_change_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.memLp_jacobianWeighted_of_memLp_restrict_ext_coord_change_on_compact
/-- info: 'SteklovLean.exists_contDiffWithinAt_inverse_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_contDiffWithinAt_inverse_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.exists_contDiffAt_inverse_fderivWithin_ext_coord_change_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_contDiffAt_inverse_fderivWithin_ext_coord_change_of_mem_interior_source
/-- info: 'SteklovLean.exists_finset_inverse_fderivWithin_ext_coord_change_germ_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_finset_inverse_fderivWithin_ext_coord_change_germ_cover
/-- info: 'SteklovLean.exists_open_contDiffOn_inverse_fderivWithin_ext_coord_change_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_open_contDiffOn_inverse_fderivWithin_ext_coord_change_of_mem_interior_source
/-- info: 'SteklovLean.exists_finset_open_contDiffOn_inverse_fderivWithin_ext_coord_change_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_finset_open_contDiffOn_inverse_fderivWithin_ext_coord_change_cover
/-- info: 'SteklovLean.contDiffOn_map_inverse_fderivWithin_ext_coord_change_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiffOn_map_inverse_fderivWithin_ext_coord_change_interior
/-- info: 'SteklovLean.contDiffOn_apply_map_inverse_fderivWithin_ext_coord_change_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiffOn_apply_map_inverse_fderivWithin_ext_coord_change_interior
/-- info: 'SteklovLean.contDiffOn_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiffOn_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior
/-- info: 'SteklovLean.contDiffOn_coord_apply_fderivWithin_ext_coord_change_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiffOn_coord_apply_fderivWithin_ext_coord_change_interior
/-- info: 'SteklovLean.sum_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.sum_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior
/-- info: 'SteklovLean.contDiff_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiff_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.contDiff_mul_coord_apply_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiff_mul_coord_apply_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.contDiff_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiff_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.contDiff_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiff_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.contDiffOn_comp_inverse_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiffOn_comp_inverse_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.contDiffOn_div_abs_det_comp_inverse_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiffOn_div_abs_det_comp_inverse_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.contDiff_mul_div_abs_det_comp_inverse_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiff_mul_div_abs_det_comp_inverse_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_mul_jacobian_correction_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_mul_jacobian_correction_quotient
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_add_mul_jacobian_correction_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_add_mul_jacobian_correction_quotient
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_add_mul_jacobian_correction_quotient_eq_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_add_mul_jacobian_correction_quotient_eq_on
/-- info: 'SteklovLean.sum_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.sum_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_interior
/-- info: 'SteklovLean.fderiv_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.fderiv_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on
/-- info: 'SteklovLean.fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on
/-- info: 'SteklovLean.sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on
/-- info: 'SteklovLean.div_abs_det_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.div_abs_det_sum_fderiv_mul_abs_det_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on_inverse
/-- info: 'SteklovLean.jacobian_correction_quotient_localized_eq_on_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.jacobian_correction_quotient_localized_eq_on_inverse
/-- info: 'SteklovLean.sum_fderiv_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.sum_fderiv_mul_coord_apply_map_inverse_fderivWithin_ext_coord_change_eq_on
/-- info: 'SteklovLean.sum_localized_jacobian_inverse_weak_integrand_eq_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.sum_localized_jacobian_inverse_weak_integrand_eq_on
/-- info: 'SteklovLean.sum_localized_inverse_weak_integrand_eq_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.sum_localized_inverse_weak_integrand_eq_on
/-- info: 'SteklovLean.exists_integral_fderiv_apply_localized_inverse_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_integral_fderiv_apply_localized_inverse_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.exists_integral_fderiv_apply_localized_jacobian_inverse_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_integral_fderiv_apply_localized_jacobian_inverse_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.aestronglyMeasurable_jacobian_inverse_weak_correction_mul_of_tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.aestronglyMeasurable_jacobian_inverse_weak_correction_mul_of_tsupport_subset
/-- info: 'SteklovLean.memLp_jacobian_inverse_weak_correction_mul_of_tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.memLp_jacobian_inverse_weak_correction_mul_of_tsupport_subset
/-- info: 'SteklovLean.aestronglyMeasurable_jacobian_inverse_weak_correction_indicator_comp_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.aestronglyMeasurable_jacobian_inverse_weak_correction_indicator_comp_ext_coord_change
/-- info: 'SteklovLean.memLp_jacobian_inverse_weak_correction_indicator_comp_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.memLp_jacobian_inverse_weak_correction_indicator_comp_ext_coord_change
/-- info: 'SteklovLean.memLp_div_abs_det_jacobianWeighted_restrict_source_indicator_comp_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.memLp_div_abs_det_jacobianWeighted_restrict_source_indicator_comp_ext_coord_change
/-- info: 'SteklovLean.memLp_div_abs_det_comp_inverse_ext_coord_change_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.memLp_div_abs_det_comp_inverse_ext_coord_change_mul
/-- info: 'SteklovLean.memLp_comp_inverse_ext_coord_change_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.memLp_comp_inverse_ext_coord_change_mul
/-- info: 'SteklovLean.memLp_jacobian_inverse_weak_correction_div_abs_det_comp_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.memLp_jacobian_inverse_weak_correction_div_abs_det_comp_inverse
/-- info: 'SteklovLean.memLp_restrict_of_memLp_mul_compact_target_cutoffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.memLp_restrict_of_memLp_mul_compact_target_cutoffs
/-- info: 'SteklovLean.memLp_restrict_comp_inverse_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.memLp_restrict_comp_inverse_ext_coord_change
/-- info: 'SteklovLean.memLp_restrict_jacobian_inverse_weak_correction_div_abs_det_comp_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.memLp_restrict_jacobian_inverse_weak_correction_div_abs_det_comp_inverse
/-- info: 'SteklovLean.hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target
/-- info: 'SteklovLean.hasWeakSecondLineDerivAtOnLocallyL2_jacobian_inverse_weak_target_of_first_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.hasWeakSecondLineDerivAtOnLocallyL2_jacobian_inverse_weak_target_of_first_eq
/-- info: 'SteklovLean.hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target_of_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target_of_second
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_reverse_coeff_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_reverse_coeff_mul
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.reverse_coeff_finset_sum_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.reverse_coeff_finset_sum_mul
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_reverse_coeff_finset_sum_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.exists_reverse_coeff_finset_sum_mul
/-- info: 'SteklovLean.exists_reverse_coeff_finset_sum_mul_of_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_reverse_coeff_finset_sum_mul_of_second
/-- info: 'SteklovLean.exists_weakLineDerivAtOnLocallyL2_full_transformed_first_of_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_weakLineDerivAtOnLocallyL2_full_transformed_first_of_second
/-- info: 'SteklovLean.exists_weakSecondLineDerivAtOnLocallyL2_full_transformed_first_of_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_weakSecondLineDerivAtOnLocallyL2_full_transformed_first_of_second
/-- info: 'SteklovLean.fullTransformedFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.fullTransformedFirst
/-- info: 'SteklovLean.exists_weakSecondLineDerivAtOnLocallyL2_fullTransformedFirst_of_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_weakSecondLineDerivAtOnLocallyL2_fullTransformedFirst_of_second
/-- info: 'SteklovLean.exists_fullTransformedFirst_second_family_of_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_fullTransformedFirst_second_family_of_second
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.integrable_pairings_target_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.integrable_pairings_target_restrict
/-- info: 'SteklovLean.integrable_pairings_jacobian_inverse_weak_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integrable_pairings_jacobian_inverse_weak_target
/-- info: 'SteklovLean.integral_source_indicator_comp_eq_target_of_div_abs_det_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_source_indicator_comp_eq_target_of_div_abs_det_memLp
/-- info: 'SteklovLean.integral_fderiv_apply_inverse_fderivWithin_ext_coord_change_of_tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_fderiv_apply_inverse_fderivWithin_ext_coord_change_of_tsupport_subset
/-- info: 'SteklovLean.integral_fderiv_apply_jacobian_inverse_fderivWithin_ext_coord_change_of_tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_fderiv_apply_jacobian_inverse_fderivWithin_ext_coord_change_of_tsupport_subset
/-- info: 'SteklovLean.fderivWithin_comp_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.fderivWithin_comp_ext_coord_change
/-- info: 'SteklovLean.fderiv_ext_coord_change_comp_second_apply_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.fderiv_ext_coord_change_comp_second_apply_of_mem_interior_source
/-- info: 'SteklovLean.contDiffOn_comp_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiffOn_comp_ext_coord_change
/-- info: 'SteklovLean.contDiff_of_contDiffOn_of_tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiff_of_contDiffOn_of_tsupport_subset
/-- info: 'SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_open
/-- info: 'SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change
/-- info: 'SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change_fderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_interior_ext_coord_change_fderiv_eq_zero
/-- info: 'SteklovLean.contDiff_indicator_comp_ext_coord_change_of_tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiff_indicator_comp_ext_coord_change_of_tsupport_subset
/-- info: 'SteklovLean.fderiv_indicator_comp_ext_coord_change_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.fderiv_indicator_comp_ext_coord_change_of_mem_interior_source
/-- info: 'SteklovLean.mem_interior_inverse_ext_coord_change_source_of_mem_interior_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.mem_interior_inverse_ext_coord_change_source_of_mem_interior_range
/-- info: 'SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_interior_target_ext_coord_change_fderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_interior_target_ext_coord_change_fderiv_eq_zero
/-- info: 'SteklovLean.isCompact_inverse_image_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.isCompact_inverse_image_ext_coord_change
/-- info: 'SteklovLean.isCompact_inverse_image_ext_coord_change_subset_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.isCompact_inverse_image_ext_coord_change_subset_interior_source
/-- info: 'SteklovLean.exists_contDiff_cutoff_one_on_compact_inverse_image_ext_coord_change_fderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_contDiff_cutoff_one_on_compact_inverse_image_ext_coord_change_fderiv_eq_zero
/-- info: 'SteklovLean.exists_contDiff_cutoff_one_on_compact_inverse_image_ext_coord_change_interiorRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.exists_contDiff_cutoff_one_on_compact_inverse_image_ext_coord_change_interiorRange
/-- info: 'SteklovLean.tsupport_indicator_comp_ext_coord_change_subset_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.tsupport_indicator_comp_ext_coord_change_subset_interior_source
/-- info: 'SteklovLean.fderiv_indicator_comp_ext_coord_change_apply_eq_indicator_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.fderiv_indicator_comp_ext_coord_change_apply_eq_indicator_chain
/-- info: 'SteklovLean.fderiv_indicator_comp_ext_coord_change_apply_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.fderiv_indicator_comp_ext_coord_change_apply_inverse
/-- info: 'SteklovLean.indicator_fderiv_comp_ext_coord_change_eq_on_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.indicator_fderiv_comp_ext_coord_change_eq_on_source
/-- info: 'SteklovLean.indicator_comp_ext_coord_change_eq_on_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.indicator_comp_ext_coord_change_eq_on_source
/-- info: 'SteklovLean.hasCompactSupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.hasCompactSupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
/-- info: 'SteklovLean.isCompact_tsupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.isCompact_tsupport_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
/-- info: 'SteklovLean.contDiff_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.contDiff_indicator_comp_ext_coord_change_of_tsupport_subset_interior_target
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAt.indicator_comp_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAt.indicator_comp_ext_coord_change
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAt.indicator_comp_ext_coord_change_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAt.indicator_comp_ext_coord_change_chain
/-- info: 'SteklovLean.integral_indicator_comp_ext_coord_change_apply_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_indicator_comp_ext_coord_change_apply_inverse
/-- info: 'SteklovLean.integral_indicator_comp_ext_coord_change_apply_jacobian_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_indicator_comp_ext_coord_change_apply_jacobian_inverse
/-- info: 'SteklovLean.map_withDensity_ext_coord_change_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.map_withDensity_ext_coord_change_of_cocycle
/-- info: 'SteklovLean.lintegral_ext_coord_change_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.lintegral_ext_coord_change_of_cocycle
/-- info: 'SteklovLean.integral_ext_coord_change_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_ext_coord_change_of_cocycle
/-- info: 'SteklovLean.integral_ext_coord_change_of_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_ext_coord_change_of_jacobian
/-- info: 'SteklovLean.setIntegral_withDensity_ext_coord_change_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.setIntegral_withDensity_ext_coord_change_jacobian
/-- info: 'SteklovLean.integral_eq_setIntegral_withDensity_ext_coord_change_jacobian_of_forall_compl_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_eq_setIntegral_withDensity_ext_coord_change_jacobian_of_forall_compl_eq_zero
/-- info: 'SteklovLean.aestronglyMeasurable_restrict_div_abs_det_fderivWithin_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.aestronglyMeasurable_restrict_div_abs_det_fderivWithin_ext_coord_change
/-- info: 'SteklovLean.map_inverse_ext_coord_change_restrict_eq_jacobianWeighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.map_inverse_ext_coord_change_restrict_eq_jacobianWeighted
/-- info: 'SteklovLean.aestronglyMeasurable_comp_inverse_ext_coord_change_of_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.aestronglyMeasurable_comp_inverse_ext_coord_change_of_jacobian
/-- info: 'SteklovLean.aestronglyMeasurable_jacobianWeighted_restrict_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.aestronglyMeasurable_jacobianWeighted_restrict_of_restrict
/-- info: 'SteklovLean.aestronglyMeasurable_div_abs_det_comp_inverse_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.aestronglyMeasurable_div_abs_det_comp_inverse_ext_coord_change
/-- info: 'SteklovLean.aestronglyMeasurable_div_abs_det_comp_inverse_ext_coord_change_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.aestronglyMeasurable_div_abs_det_comp_inverse_ext_coord_change_mul
/-- info: 'SteklovLean.aestronglyMeasurable_comp_inverse_ext_coord_change_mul_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.aestronglyMeasurable_comp_inverse_ext_coord_change_mul_fderiv
/-- info: 'SteklovLean.integral_indicator_comp_ext_coord_change_apply_jacobian_eq_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_indicator_comp_ext_coord_change_apply_jacobian_eq_target
/-- info: 'SteklovLean.integral_indicator_comp_ext_coord_change_apply_jacobian_eq_target_of_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_indicator_comp_ext_coord_change_apply_jacobian_eq_target_of_memLp
/-- info: 'SteklovLean.integral_source_indicator_comp_eq_target_of_jacobian_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_source_indicator_comp_eq_target_of_jacobian_pullback
/-- info: 'SteklovLean.jacobian_mul_pullback_div_ext_coord_change_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.jacobian_mul_pullback_div_ext_coord_change_eq
/-- info: 'SteklovLean.integral_source_indicator_comp_eq_target_of_div_abs_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_source_indicator_comp_eq_target_of_div_abs_det
/-- info: 'SteklovLean.integral_jacobian_inverse_weak_correction_indicator_comp_eq_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_jacobian_inverse_weak_correction_indicator_comp_eq_target
/-- info: 'SteklovLean.integral_jacobian_inverse_weak_target_test_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.integral_jacobian_inverse_weak_target_test_pairing
/-- info: 'SteklovLean.hasWeakLineDerivAtOn_jacobian_inverse_weak_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.hasWeakLineDerivAtOn_jacobian_inverse_weak_target
/-- info: 'SteklovLean.ae_ext_coord_change_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ae_ext_coord_change_of_cocycle
/-- info: 'SteklovLean.eLpNorm_ext_coord_change_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.eLpNorm_ext_coord_change_of_cocycle
/-- info: 'SteklovLean.memLp_ext_coord_change_of_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.memLp_ext_coord_change_of_cocycle
/-- info: 'SteklovLean.charts_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.charts_ne
/-- info: 'SteklovLean.capstone_applied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.capstone_applied
/-- info: 'SteklovLean.Utrans_volume_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Utrans_volume_pos
/-- info: 'SteklovLean.capstone_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.capstone_nondegenerate
end AxiomCheck
