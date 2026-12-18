module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

public import SteklovLean.ManifoldMeasure
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public section


/-!
# The Riemannian volume measure, via the tangent bundle's own coordinate change

This closes the last link of the chain begun in `SteklovLean.RiemannianDensity`: a Riemannian
metric on the tangent bundle produces a family of chart densities satisfying the Jacobian
cocycle, and `SteklovLean.ManifoldMeasure` then turns that family into a measure.

The construction goes through `tangentCoordChange`, the coordinate change of
`tangentBundleCore`, and the cocycle is deduced from `tangentCoordChange_comp` — the bundle's
own cocycle — together with the bilinear congruence `det (Cᵀ G C) = (det C)² det G`.
**No chain rule is used anywhere**; the only analytic input is that Mathlib's coordinate change
composes, and a bridge identifying it with the `fderivWithin` appearing in `CocycleFamily`.

## The design decision that makes it work

`TangentSpace I p` is definitionally `E`, but the identification is the frame of the chart
**at p**, not at `x` — so a coordinate change is unavoidable. The resolution is to record the
frame as an endomorphism of the model space,

  `chartFrame I x p : E →L[ℝ] E := tangentCoordChange I x p p`

rather than as a map into `TangentSpace I p`. Everything then happens on `E`, where
`Module.Basis` and `toMatrix` apply without fighting the fibre identification.

## Scope, stated precisely

The measure produced is the Riemannian volume measure **up to one normalisation constant**: the
statement is parameterised by a Haar measure `μ` on `E` and a basis `b` of `E`, with no
compatibility imposed between them, so replacing `μ` by `c • μ` or rescaling `b` rescales the
result. The `∃!` is exact; only the name would be loose without this remark. Taking
`μ := b.addHaar` fixes the constant.

The existence of a metric is *not* proved and cannot be from Mathlib as it stands: nothing there
builds one on a paracompact manifold by partition of unity, so `RiemannianBundle` stays a
hypothesis.

## Main results

* `riemannianChartDensity` — `√det g` at the model point `y`, read in the frame the chart at
  `x` induces, together with `riemannianChartDensity_pos` and its measurability.
* `cocycleFamily_riemannianChartDensity` — **the cocycle**, proved rather than assumed.
* `existsUnique_riemannianMeasure` — exactly one measure on `M` restricting in each chart to
  `√det g · μ`.

## Non-vacuity

Section 6 is not decoration. Mathlib's only `RiemannianBundle` instance for a tangent bundle is
on an inner product space charted on **itself** — a singleton atlas, where every transition map
is the identity and the cocycle is never exercised, which is exactly the degenerate witness this
project has repeatedly had to reject. So the instances are built here by hand on
`M = Set.Icc (0:ℝ) 1`, a manifold with corners whose atlas has two provably distinct charts, and
the headline theorem is fired there. The density is checked to be the right one: `g ↦ c • g`
scales it by `c^(n/2)`.

One residual gap, honestly: every compiled witness is one-dimensional, where the only chart
transition is a reflection and `|det J| = 1`. The general algebra holds in any finite dimension,
but no example yet exercises the Jacobian factor at a value other than `1`.
-/

open scoped Manifold Topology Bundle ENNReal
open Bundle Set MeasureTheory

noncomputable section

namespace SteklovLean

/-! ## 0.  Pure linear algebra: a bilinear form pulled back along an endomorphism -/

section Algebra

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [DecidableEq ι]

/-- Congruence: pulling a bilinear form back along `f` multiplies the determinant of its
matrix by `(det f)²`. -/
theorem det_toMatrix_bilin_comp (b : Module.Basis ι ℝ E) (B : LinearMap.BilinForm ℝ E)
    (f : E →ₗ[ℝ] E) :
    (LinearMap.BilinForm.toMatrix b (B.comp f f)).det
      = LinearMap.det f ^ 2 * (LinearMap.BilinForm.toMatrix b B).det := by
  rw [LinearMap.BilinForm.toMatrix_comp b b B f f, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix]
  ring

/-- The square-root version: `√det` transforms by `|det f|`.  This is the scalar identity that
becomes the Jacobian cocycle. -/
theorem sqrt_det_toMatrix_bilin_comp (b : Module.Basis ι ℝ E) (B : LinearMap.BilinForm ℝ E)
    (f : E →ₗ[ℝ] E) :
    Real.sqrt (LinearMap.BilinForm.toMatrix b (B.comp f f)).det
      = |LinearMap.det f| * Real.sqrt (LinearMap.BilinForm.toMatrix b B).det := by
  rw [det_toMatrix_bilin_comp b B f, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Algebra

/-! ## 1.  The chart frame, from the bundle's coordinate change -/

section Frame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]

/-- **The chart frame.**  `chartFrame I x p` is the linear identification of the model space `E`
with the tangent space at `p` determined by the chart at `x`.  It is *by definition* the
coordinate change of `tangentBundleCore` from the chart at `x` to the chart at `p`, and its
codomain `TangentSpace I p` is definitionally `E`, so it is recorded as an endomorphism of `E` —
which makes every statement below free of dependent types. -/
def chartFrame (x p : M) : E →L[ℝ] E := tangentCoordChange I x p p

theorem chartFrame_apply (x p : M) (v : E) :
    chartFrame I x p v = tangentCoordChange I x p p v := rfl

/-- The same map, with its codomain recorded as the fibre `TangentSpace I p` rather than as `E`.
The two are definitionally equal; the fibre spelling is what carries the `Inner ℝ` instance. -/
def chartFrameFib (x p : M) (v : E) : TangentSpace I p := chartFrame I x p v

theorem chartFrameFib_eq (x p : M) (v : E) :
    (chartFrameFib I x p v : E) = chartFrame I x p v := rfl

/-- The chart at `p` induces the tautological identification at `p`. -/
theorem chartFrame_center (p : M) : chartFrame I p p = ContinuousLinearMap.id ℝ E := by
  ext v
  exact tangentCoordChange_self (I := I) (x := p) (z := p) (v := v) (mem_extChartAt_source p)

/-- **THE BUNDLE COCYCLE, in frame form.**  Passing from the chart at `x'` to the chart at `x`
composes the frame with the transition differential.  This is `tangentCoordChange_comp`, i.e.
the cocycle identity of `tangentBundleCore`, and nothing else. -/
theorem chartFrame_comp {x x' p : M} (hx : p ∈ (extChartAt I x).source)
    (hx' : p ∈ (extChartAt I x').source) :
    chartFrame I x' p = (chartFrame I x p).comp (tangentCoordChange I x' x p) := by
  ext v
  exact (tangentCoordChange_comp (I := I) (w := x') (x := x) (y := p) (z := p) (v := v)
    ⟨⟨hx', hx⟩, mem_extChartAt_source p⟩).symm

set_option backward.isDefEq.respectTransparency false in
/-- The chart frame is the inverse trivialisation of the tangent bundle.  (Only used to get
continuity for free.) -/
theorem chartFrame_eq_symmL {x p : M} (hp : p ∈ (chartAt H x).source) :
    (chartFrame I x p : E →L[ℝ] TangentSpace I p)
      = Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) p :=
  (VectorBundleCore.trivializationAt_symmL (Z := tangentBundleCore I M) (R := ℝ) hp).symm

set_option backward.isDefEq.respectTransparency false in
theorem mk_chartFrame_eq_symm {x p : M} (hp : p ∈ (chartAt H x).source) (v : E) :
    (⟨p, chartFrameFib I x p v⟩ : TotalSpace E (TangentSpace I))
      = TotalSpace.mk' E p ((trivializationAt E (TangentSpace I) x).symm p v) := by
  have hbase : p ∈ (trivializationAt E (TangentSpace I) x).baseSet := hp
  have h1 : chartFrameFib I x p v
      = Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) p v :=
    DFunLike.congr_fun (chartFrame_eq_symmL I hp) v
  rw [h1, Trivialization.symmL_apply _ hbase]

/-- Consequently the chart frame field, read as a section of the tangent bundle over the chart
target, is continuous: in the trivialisation at `x` it is the CONSTANT section. -/
theorem continuousOn_mk_chartFrame (x : M) (v : E) :
    ContinuousOn
      (fun y : E ↦ (⟨(extChartAt I x).symm y, chartFrameFib I x ((extChartAt I x).symm y) v⟩ :
        TotalSpace E (TangentSpace I)))
      (extChartAt I x).target := by
  set e := trivializationAt E (TangentSpace I) x with he
  have hmaps : MapsTo (fun y : E ↦ (((extChartAt I x).symm y : M), v))
      (extChartAt I x).target (e.baseSet ×ˢ (univ : Set E)) := by
    intro y hy
    refine ⟨?_, mem_univ _⟩
    have := (extChartAt I x).map_target hy
    rwa [extChartAt_source] at this
  refine ContinuousOn.congr ?_ (fun y hy ↦ mk_chartFrame_eq_symm I ?_ v)
  · exact e.continuousOn_symm.comp
      ((continuousOn_extChartAt_symm x).prodMk continuousOn_const) hmaps
  · have := (extChartAt I x).map_target hy
    rwa [extChartAt_source] at this


/-- **The chart frame is invertible**, with inverse the reverse coordinate change.  (Again this
is nothing but the bundle cocycle.) -/
theorem chartFrame_leftInverse {x p : M} (hp : p ∈ (extChartAt I x).source) :
    (tangentCoordChange I p x p).comp (chartFrame I x p) = ContinuousLinearMap.id ℝ E := by
  ext v
  exact (tangentCoordChange_comp (I := I) (w := x) (x := p) (y := x) (z := p) (v := v)
    ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩).trans (tangentCoordChange_self (I := I) hp)

theorem det_chartFrame_ne_zero {x p : M} (hp : p ∈ (extChartAt I x).source) :
    LinearMap.det (chartFrame I x p).toLinearMap ≠ 0 := by
  have hid : (tangentCoordChange I p x p).toLinearMap ∘ₗ (chartFrame I x p).toLinearMap
      = LinearMap.id := by
    ext v
    exact DFunLike.congr_fun (chartFrame_leftInverse I hp) v
  have h1 : LinearMap.det (tangentCoordChange I p x p).toLinearMap
      * LinearMap.det (chartFrame I x p).toLinearMap = 1 := by
    rw [← LinearMap.det_comp, hid, LinearMap.det_id]
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

end Frame

/-! ## 2.  The metric read in the chart frame -/

section Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

/-- The fibre metric at `p`, read as a bilinear form on the model space (legitimate because
`TangentSpace I p` is definitionally `E`). -/
def metricOn (p : M) : LinearMap.BilinForm ℝ E :=
  (RiemannianBundle.g (E := fun z : M ↦ TangentSpace I z)).bilinForm p

omit [IsManifold I 1 M] in
theorem metricOn_apply (p : M) (v w : TangentSpace I p) :
    metricOn I p v w = inner ℝ v w := rfl

/-- **The metric in the chart-`x` frame at `p`**: the pullback of the fibre metric along
`chartFrame I x p`. -/
def chartMetric (x p : M) : LinearMap.BilinForm ℝ E :=
  (metricOn I p).comp (chartFrame I x p).toLinearMap (chartFrame I x p).toLinearMap

theorem chartMetric_apply (x p : M) (v w : E) :
    chartMetric I x p v w = metricOn I p (chartFrame I x p v) (chartFrame I x p w) := rfl

theorem chartMetric_center (p : M) : chartMetric I p p = metricOn I p := by
  ext v w
  rw [chartMetric_apply, chartFrame_center]
  rfl

/-- **THE COCYCLE, in bilinear-form form.**  The metric read in the chart at `x'` is the metric
read in the chart at `x`, pulled back along the transition differential. -/
theorem chartMetric_comp {x x' p : M} (hx : p ∈ (extChartAt I x).source)
    (hx' : p ∈ (extChartAt I x').source) :
    chartMetric I x' p
      = (chartMetric I x p).comp (tangentCoordChange I x' x p).toLinearMap
          (tangentCoordChange I x' x p).toLinearMap := by
  have hF : (chartFrame I x' p).toLinearMap
      = (chartFrame I x p).toLinearMap ∘ₗ (tangentCoordChange I x' x p).toLinearMap := by
    rw [chartFrame_comp I hx hx']; rfl
  rw [chartMetric, chartMetric, LinearMap.BilinForm.comp_comp, hF]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of the metric in the chart-`x` frame at `p`, in the model basis `b`. -/
def chartGram (b : Module.Basis ι ℝ E) (x p : M) : Matrix ι ι ℝ :=
  LinearMap.BilinForm.toMatrix b (chartMetric I x p)

theorem chartGram_apply (b : Module.Basis ι ℝ E) (x p : M) (i j : ι) :
    chartGram I b x p i j
      = inner ℝ (chartFrameFib I x p (b i)) (chartFrameFib I x p (b j)) :=
  LinearMap.BilinForm.toMatrix_apply b _ i j


/-- A model basis, transported once (at a `def`, never inside a proof) to the fibre. -/
def fibBasis (p : M) (b : Module.Basis ι ℝ E) : Module.Basis ι ℝ (TangentSpace I p) := b

omit [IsManifold I 1 M] in
/-- The metric itself has positive determinant in any model basis. -/
theorem det_metricOn_pos (p : M) (b : Module.Basis ι ℝ E) :
    0 < (LinearMap.BilinForm.toMatrix b (metricOn I p)).det :=
  Bundle.RiemannianMetric.det_toMatrix_bilinForm_pos
    (E := fun z : M ↦ TangentSpace I z) (b := p) (fibBasis I p b)

/-- **The chart Gram determinant is strictly positive** — so the density below is nowhere zero on
the chart target, and the construction is not the degenerate zero-density one. -/
theorem det_chartGram_pos (b : Module.Basis ι ℝ E) {x p : M} (hp : p ∈ (extChartAt I x).source) :
    0 < (chartGram I b x p).det := by
  rw [chartGram, chartMetric, det_toMatrix_bilin_comp]
  exact mul_pos (pow_two_pos_of_ne_zero (det_chartFrame_ne_zero I hp)) (det_metricOn_pos I p b)

variable [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

theorem continuousOn_chartGram_entry (x : M) (v w : E) :
    ContinuousOn (fun y : E ↦
        inner ℝ (chartFrameFib I x ((extChartAt I x).symm y) v)
          (chartFrameFib I x ((extChartAt I x).symm y) w))
      (extChartAt I x).target :=
  ContinuousOn.inner_bundle (continuousOn_mk_chartFrame I x v) (continuousOn_mk_chartFrame I x w)

theorem continuousOn_chartGram (b : Module.Basis ι ℝ E) (x : M) :
    ContinuousOn (fun y : E ↦ chartGram I b x ((extChartAt I x).symm y))
      (extChartAt I x).target := by
  have key : (fun y : E ↦ chartGram I b x ((extChartAt I x).symm y))
      = fun y : E ↦ Matrix.of fun i j ↦
          inner ℝ (chartFrameFib I x ((extChartAt I x).symm y) (b i))
            (chartFrameFib I x ((extChartAt I x).symm y) (b j)) := by
    ext y i j
    exact chartGram_apply I b x _ i j
  rw [key, continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i j ↦ ?_
  have h := continuousOn_chartGram_entry I x (b i) (b j)
  rw [continuousOn_iff_continuous_domRestrict] at h
  exact h

theorem continuousOn_sqrt_det_chartGram (b : Module.Basis ι ℝ E) (x : M) :
    ContinuousOn (fun y : E ↦ Real.sqrt (chartGram I b x ((extChartAt I x).symm y)).det)
      (extChartAt I x).target :=
  (Real.continuous_sqrt.comp (Continuous.matrix_det continuous_id)).comp_continuousOn
    (continuousOn_chartGram I b x)

end Metric

/-! ## 3.  The chart density on the model space, and its measurability -/

section Density

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **THE MISSING LINK.**  `√det g` at the model point `y`, read in the frame that the chart at
`x` induces, extended by `0` off the chart target.  This is the density that the capstone
`SteklovLean.existsUnique_measure_of_cocycle` consumes. -/
def riemannianChartDensity (b : Module.Basis ι ℝ E) (x : M) (y : E) : ℝ≥0∞ :=
  if y ∈ (extChartAt I x).target then
    ENNReal.ofReal (Real.sqrt (chartGram I b x ((extChartAt I x).symm y)).det)
  else 0

theorem riemannianChartDensity_of_mem (b : Module.Basis ι ℝ E) (x : M) {y : E}
    (hy : y ∈ (extChartAt I x).target) :
    riemannianChartDensity I b x y
      = ENNReal.ofReal (Real.sqrt (chartGram I b x ((extChartAt I x).symm y)).det) := by
  classical
  simp only [riemannianChartDensity, hy, ite_true]

/-- **The density at the centre of its own chart is `√det g` of the metric itself** — the frame
there is the identity, so no coordinate change intervenes. -/
theorem riemannianChartDensity_center (b : Module.Basis ι ℝ E) (x : M) :
    riemannianChartDensity I b x (extChartAt I x x)
      = ENNReal.ofReal (Real.sqrt (LinearMap.BilinForm.toMatrix b (metricOn I x)).det) := by
  rw [riemannianChartDensity_of_mem I b x ((extChartAt I x).map_source (mem_extChartAt_source x)),
    (extChartAt I x).left_inv (mem_extChartAt_source x), chartGram, chartMetric_center]


/-- **The density is strictly positive on the chart target.**  In particular it is not the
degenerate zero density, and the measure it produces is not the zero measure. -/
theorem riemannianChartDensity_pos (b : Module.Basis ι ℝ E) (x : M) {y : E}
    (hy : y ∈ (extChartAt I x).target) : 0 < riemannianChartDensity I b x y := by
  rw [riemannianChartDensity_of_mem I b x hy]
  exact ENNReal.ofReal_pos.mpr
    (Real.sqrt_pos.mpr (det_chartGram_pos I b ((extChartAt I x).map_target hy)))

variable [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

open Classical in
/-- **(b) MEASURABILITY**, with corners allowed: the extended chart target need not be open, but
it is measurable (`SteklovLean.measurableSet_extChartAt_target`). -/
theorem measurable_riemannianChartDensity [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis ι ℝ E) (x : M) :
    Measurable (riemannianChartDensity I b x) := by
  have h : riemannianChartDensity I b x
      = ((extChartAt I x).target).piecewise
        (fun y ↦ ENNReal.ofReal (Real.sqrt (chartGram I b x ((extChartAt I x).symm y)).det))
        (fun _ ↦ 0) := by
    ext y; simp [riemannianChartDensity, Set.piecewise]
  rw [h]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
    (measurableSet_extChartAt_target (I := I) x)
  exact ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_sqrt_det_chartGram I b x)

end Density

/-! ## 4.  The cocycle -/

section Cocycle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)] in
/-- **BRIDGE.**  The `fderivWithin` over the transition *source* appearing in
`SteklovLean.CocycleFamily` is exactly Mathlib's `tangentCoordChange` (an `fderivWithin` over
`range I`). -/
theorem fderivWithin_ext_coord_change_eq_tangentCoordChange (x x' : M) {y : E}
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y
      = tangentCoordChange I x' x ((extChartAt I x').symm y) := by
  have hy' : y ∈ (extChartAt I x').target := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy
    exact hy.1
  rw [tangentCoordChange_def, PartialEquiv.right_inv _ hy']
  rw [ext_coord_change_source_eq, Set.inter_comm]
  refine fderivWithin_inter ?_
  have hopen : IsOpen (↑I.symm ⁻¹' ((chartAt H x').symm.trans (chartAt H x)).source) :=
    ((chartAt H x').symm.trans (chartAt H x)).open_source.preimage I.continuous_symm
  refine hopen.mem_nhds ?_
  have h2 := hy
  rw [ext_coord_change_source_eq] at h2
  exact h2.1

/-- **(c) THE JACOBIAN COCYCLE.**  The family `riemannianChartDensity` satisfies
`SteklovLean.CocycleFamily`.

Proof structure — entirely Route A: the bundle cocycle `tangentCoordChange_comp` gives
`chartFrame_comp`, hence `chartMetric_comp` (the metric in the `x'`-frame is the metric in the
`x`-frame pulled back along the transition differential `D`); the algebraic congruence
`sqrt_det_toMatrix_bilin_comp` turns that into `√det G' = |det D| · √det G`; and the bridge
`fderivWithin_ext_coord_change_eq_tangentCoordChange` identifies `D` with the `fderivWithin`
demanded by `CocycleFamily`. -/
theorem cocycleFamily_riemannianChartDensity (b : Module.Basis ι ℝ E) :
    CocycleFamily (M := M) I (riemannianChartDensity I b) := by
  intro x x' y hy
  -- Memberships.
  have hyt' : y ∈ (extChartAt I x').target := by
    rw [ext_coord_change_source_eq'] at hy; exact hy.1
  have hp : (extChartAt I x').symm y ∈ (extChartAt I x).source := by
    rw [ext_coord_change_source_eq'] at hy; exact hy.2
  set p : M := (extChartAt I x').symm y with hpdef
  have hp' : p ∈ (extChartAt I x').source := (extChartAt I x').map_target hyt'
  have hyt : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hp
  have hback : (extChartAt I x).symm ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) = p :=
    (extChartAt I x).left_inv hp
  -- The transition differential.
  set D : E →L[ℝ] E := tangentCoordChange I x' x p with hD
  -- Rewrite both densities.
  rw [riemannianChartDensity_of_mem I b x' hyt', riemannianChartDensity_of_mem I b x hyt,
    hback, fderivWithin_ext_coord_change_eq_tangentCoordChange I x x' hy, ← hD, ← hpdef,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  -- The scalar identity.
  have hcomp : chartMetric I x' p = (chartMetric I x p).comp D.toLinearMap D.toLinearMap :=
    chartMetric_comp I hp hp'
  rw [chartGram, chartGram, hcomp, sqrt_det_toMatrix_bilin_comp b (chartMetric I x p)
    D.toLinearMap]

end Cocycle

/-! ## 5.  The Riemannian volume measure -/

section Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Riemannian volume measure.**

Let `M` be a second-countable `C¹` manifold with corners modelled on `(E, H)`, carrying a
continuous Riemannian metric on its tangent bundle, let `μ` be a Haar measure on `E` and `b` a
basis of `E`.  Then there is EXACTLY ONE measure on `M` which, in every chart, is
`√det g` (read in the frame that the chart induces, in the basis `b`) times `μ`.

The density is genuinely built from the metric and the compatibility across charts is the
Jacobian cocycle, so this is the Riemannian volume measure — up to the normalisation carried by
the pair `(μ, b)`, which enters only through `μ (parallelepiped b)`; see the module docstring. -/
theorem existsUnique_riemannianMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) :
    ∃! ν : Measure M, ∀ x : M,
      ν.restrict (chartAt H x).source
        = (Measure.map (extChartAt I x).symm
            ((μ.withDensity (riemannianChartDensity I b x)).restrict
              (extChartAt I x).target)).restrict (chartAt H x).source :=
  existsUnique_measure_of_cocycle (n := 1) (M := M) one_ne_zero μ
    (riemannianChartDensity I b) (measurable_riemannianChartDensity I b)
    (cocycleFamily_riemannianChartDensity I b)

/-- The same, with the coordinate formula: on a measurable subset of a chart source the measure is
the coordinate integral `∫ √det g dμ`. -/
theorem exists_riemannianMeasure_apply (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) :
    ∃ ν : Measure M, (∀ x : M, ν.restrict (chartAt H x).source
        = (chartPullback I x (μ.withDensity (riemannianChartDensity I b x))).restrict
            (chartAt H x).source)
      ∧ ∀ (x : M) (s : Set M), MeasurableSet s → s ⊆ (chartAt H x).source →
        ν s = ∫⁻ y in extChartAt I x '' s, riemannianChartDensity I b x y ∂μ :=
  exists_measure_apply_of_cocycle (n := 1) (M := M) one_ne_zero μ
    (riemannianChartDensity I b) (measurable_riemannianChartDensity I b)
    (cocycleFamily_riemannianChartDensity I b)

end Volume


/-! ## 6.  Non-vacuity: the coordinate change really is exercised

The trap this project has twice been caught by is a "witness" whose atlas is a SINGLETON, so that
every chart transition is the identity and the cocycle hypothesis is never tested.  Everything
above is proved for arbitrary `x x' : M`, so it is structurally immune; but here is a concrete
check on `M = Set.Icc (0:ℝ) 1` — a manifold WITH BOUNDARY whose atlas has two genuinely distinct
charts (`SteklovLean.charts_ne`) — that the coordinate change `D = tangentCoordChange I x' x p`
appearing in `chartMetric_comp` and in the cocycle is `-id`, hence NOT the identity. -/

section NonVacuity

open scoped Manifold

/-- The interior point `1/2` of `Icc 0 1`, read in the LEFT chart. -/
def yHalf : RefIcc.E1 := WithLp.toLp 2 (fun _ ↦ (1/2 : ℝ))

theorem yHalf_mem : yHalf ∈ RefIcc.S (⊤ : MIcc) (⊥ : MIcc) :=
  Sopen_subset (by constructor <;> norm_num [yHalf])

/-- The point `1/2 ∈ Icc 0 1`, obtained from `yHalf` through the left chart. -/
def pHalf : MIcc := (extChartAt (𝓡∂ 1) (⊥ : MIcc)).symm yHalf

/-- **The transition differential entering the cocycle is `-id` at the interior point `1/2`.** -/
theorem tangentCoordChange_pHalf :
    tangentCoordChange (𝓡∂ 1) (⊥ : MIcc) (⊤ : MIcc) pHalf
      = -ContinuousLinearMap.id ℝ RefIcc.E1 :=
  (fderivWithin_ext_coord_change_eq_tangentCoordChange (I := 𝓡∂ 1)
      (⊤ : MIcc) (⊥ : MIcc) yHalf_mem).symm.trans
    (RefIcc.fderiv_refl_case (⊤ : MIcc) (⊥ : MIcc)
      (RefIcc.ext_reflect (⊤ : MIcc) (⊥ : MIcc) (by norm_num) (by norm_num)) yHalf_mem)

/-- **NON-DEGENERACY.**  It is NOT the identity, so `chartMetric_comp` performs a genuine change
of frame and the cocycle hypothesis is genuinely exercised. -/
theorem tangentCoordChange_pHalf_ne_id :
    tangentCoordChange (𝓡∂ 1) (⊥ : MIcc) (⊤ : MIcc) pHalf
      ≠ ContinuousLinearMap.id ℝ RefIcc.E1 := by
  rw [tangentCoordChange_pHalf]
  intro h
  have h2 := congrArg ContinuousLinearMap.det h
  rw [RefIcc.det_neg_id, RefIcc.det_id] at h2
  norm_num at h2

/-- Equivalently, on `Icc 0 1` the two chart frames at the interior point `1/2` are different. -/
theorem chartFrame_pHalf_ne :
    chartFrame (𝓡∂ 1) (⊥ : MIcc) pHalf ≠ chartFrame (𝓡∂ 1) (⊤ : MIcc) pHalf := by
  intro h
  refine tangentCoordChange_pHalf_ne_id ?_
  have hb : pHalf ∈ (extChartAt (𝓡∂ 1) (⊥ : MIcc)).source := by
    have : yHalf ∈ (extChartAt (𝓡∂ 1) (⊥ : MIcc)).target :=
      RefIcc.S_subset_target (⊤ : MIcc) (⊥ : MIcc) yHalf_mem
    exact (extChartAt (𝓡∂ 1) (⊥ : MIcc)).map_target this
  have ht : pHalf ∈ (extChartAt (𝓡∂ 1) (⊤ : MIcc)).source := by
    have hy := yHalf_mem
    rw [RefIcc.S, ext_coord_change_source_eq'] at hy
    exact hy.2
  have hcomp := chartFrame_comp (𝓡∂ 1) (x := (⊤ : MIcc)) (x' := (⊥ : MIcc)) ht hb
  rw [h] at hcomp
  have hker : ∀ v, chartFrame (𝓡∂ 1) (⊤ : MIcc) pHalf v
      = chartFrame (𝓡∂ 1) (⊤ : MIcc) pHalf
        (tangentCoordChange (𝓡∂ 1) (⊥ : MIcc) (⊤ : MIcc) pHalf v) :=
    fun v ↦ DFunLike.congr_fun hcomp v
  -- `chartFrame I ⊤ pHalf` is invertible, so it can be cancelled.
  have hinv : ∀ w : RefIcc.E1,
      tangentCoordChange (𝓡∂ 1) pHalf (⊤ : MIcc) pHalf
        (chartFrame (𝓡∂ 1) (⊤ : MIcc) pHalf w) = w := by
    intro w
    have h1 := tangentCoordChange_comp (I := 𝓡∂ 1) (w := (⊤ : MIcc)) (x := pHalf)
      (y := (⊤ : MIcc)) (z := pHalf) (v := w)
      ⟨⟨ht, mem_extChartAt_source pHalf⟩, ht⟩
    exact h1.trans (tangentCoordChange_self (I := 𝓡∂ 1) ht)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h3 := congrArg (tangentCoordChange (𝓡∂ 1) pHalf (⊤ : MIcc) pHalf) (hker v)
  rw [hinv v, hinv (tangentCoordChange (𝓡∂ 1) (⊥ : MIcc) (⊤ : MIcc) pHalf v)] at h3
  simpa using h3.symm

end NonVacuity

end SteklovLean



/-! ## 6.  Non-vacuity: the construction on a manifold with two distinct charts -/

noncomputable section

namespace REF
open Bornology

abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev MI := SteklovLean.MIcc

set_option backward.isDefEq.respectTransparency false in
def gStd : RiemannianMetric (fun x : MI ↦ TangentSpace (𝓡∂ 1) x) where
  inner _ := (innerSL ℝ (E := E1) : E1 →L[ℝ] E1 →L[ℝ] ℝ)
  symm _ v w := by
    let V : E1 := v; let W : E1 := w
    show (inner ℝ V W : ℝ) = inner ℝ W V
    exact real_inner_comm _ _
  pos _ v hv := by
    let V : E1 := v
    show (0:ℝ) < inner ℝ V V
    exact real_inner_self_pos.2 (show V ≠ 0 from hv)
  continuousAt b := by
    show ContinuousAt (fun v : E1 ↦ (inner ℝ v v : ℝ)) 0
    fun_prop
  isVonNBounded b := by
    show IsVonNBounded ℝ {v : E1 | (inner ℝ v v : ℝ) < 1}
    have h : Metric.ball (0 : E1) 1 = {v : E1 | (inner ℝ v v : ℝ) < 1} := by
      ext v
      simp only [Metric.mem_ball, dist_zero_right, norm_eq_sqrt_re_inner (𝕜 := ℝ),
        RCLike.re_to_real, Set.mem_ofPred_eq]
      conv_lhs => rw [show (1 : ℝ) = √1 by simp]
      rw [Real.sqrt_lt_sqrt_iff]
      exact real_inner_self_nonneg
    rw [← h]
    exact NormedSpace.isVonNBounded_ball ℝ E1 1

set_option backward.isDefEq.respectTransparency false in
def gScal (c : ℝ) (hc : 0 < c) : RiemannianMetric (fun x : MI ↦ TangentSpace (𝓡∂ 1) x) where
  inner _ := c • (innerSL ℝ (E := E1) : E1 →L[ℝ] E1 →L[ℝ] ℝ)
  symm _ v w := by
    let V : E1 := v; let W : E1 := w
    show c * (inner ℝ V W : ℝ) = c * inner ℝ W V
    rw [real_inner_comm]
  pos _ v hv := by
    let V : E1 := v
    show (0:ℝ) < c * inner ℝ V V
    exact mul_pos hc (real_inner_self_pos.2 (show V ≠ 0 from hv))
  continuousAt b := by
    show ContinuousAt (fun v : E1 ↦ c * (inner ℝ v v : ℝ)) 0
    fun_prop
  isVonNBounded b := by
    show IsVonNBounded ℝ {v : E1 | c * (inner ℝ v v : ℝ) < 1}
    have h : Metric.ball (0 : E1) (Real.sqrt (1/c)) = {v : E1 | c * (inner ℝ v v : ℝ) < 1} := by
      ext v
      simp only [Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
      rw [show ‖v‖ = Real.sqrt (inner ℝ v v) from norm_eq_sqrt_real_inner v,
        Real.sqrt_lt_sqrt_iff real_inner_self_nonneg, lt_div_iff₀ hc, mul_comm]
    rw [← h]
    exact NormedSpace.isVonNBounded_ball ℝ E1 _




/-! ### Is it the right density?  Rescaling the metric must rescale it. -/

@[instance_reducible] def RBstd : RiemannianBundle (fun x : MI ↦ TangentSpace (𝓡∂ 1) x) := ⟨gStd⟩
@[instance_reducible] def RBscal (c : ℝ) (hc : 0 < c) : RiemannianBundle (fun x : MI ↦ TangentSpace (𝓡∂ 1) x) :=
  ⟨gScal c hc⟩

def b1 : Module.Basis (Fin 1) ℝ E1 := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis

theorem b1_zero : (b1 0 : E1) = EuclideanSpace.single (0 : Fin 1) (1:ℝ) := by
  simp [b1]

theorem inner_b1 : (inner ℝ (b1 0 : E1) (b1 0 : E1) : ℝ) = 1 := by
  rw [b1_zero]; simp

theorem gram_std (x : MI) :
    ((LinearMap.BilinForm.toMatrix b1)
      (@SteklovLean.metricOn E1 (EuclideanHalfSpace 1) MI _ _ _ _ (𝓡∂ 1) _ RBstd x)).det = 1 := by
  rw [Matrix.det_fin_one, LinearMap.BilinForm.toMatrix_apply]
  show (inner ℝ (b1 0 : E1) (b1 0 : E1) : ℝ) = 1
  exact inner_b1

theorem gram_scal (c : ℝ) (hc : 0 < c) (x : MI) :
    ((LinearMap.BilinForm.toMatrix b1)
      (@SteklovLean.metricOn E1 (EuclideanHalfSpace 1) MI _ _ _ _ (𝓡∂ 1) _
        (RBscal c hc) x)).det = c := by
  rw [Matrix.det_fin_one, LinearMap.BilinForm.toMatrix_apply]
  show c * (inner ℝ (b1 0 : E1) (b1 0 : E1) : ℝ) = c
  rw [inner_b1, mul_one]


/-! ### the density itself, at the chart centre -/

abbrev dens (h : RiemannianBundle (fun x : MI ↦ TangentSpace (𝓡∂ 1) x)) (x : MI) (y : E1) : ℝ≥0∞ :=
  @SteklovLean.riemannianChartDensity E1 (EuclideanHalfSpace 1) MI _ _ _ _ (𝓡∂ 1) _ _ h
    (Fin 1) _ _ b1 x y

theorem dens_std (x : MI) : dens RBstd x (extChartAt (𝓡∂ 1) x x) = 1 := by
  unfold dens
  rw [@SteklovLean.riemannianChartDensity_center E1 (EuclideanHalfSpace 1) MI _ _ _ _
    (𝓡∂ 1) _ _ RBstd (Fin 1) _ _ b1 x, gram_std]
  simp

theorem dens_scal (c : ℝ) (hc : 0 < c) (x : MI) :
    dens (RBscal c hc) x (extChartAt (𝓡∂ 1) x x) = ENNReal.ofReal (Real.sqrt c) := by
  unfold dens
  rw [@SteklovLean.riemannianChartDensity_center E1 (EuclideanHalfSpace 1) MI _ _ _ _
    (𝓡∂ 1) _ _ (RBscal c hc) (Fin 1) _ _ b1 x, gram_scal]

/-- **The density is NOT metric-independent**: quadrupling the metric doubles it. -/
theorem dens_differs (x : MI) :
    dens (RBscal 4 (by norm_num)) x (extChartAt (𝓡∂ 1) x x) = 2
      ∧ dens RBstd x (extChartAt (𝓡∂ 1) x x) = 1 := by
  refine ⟨?_, dens_std x⟩
  rw [dens_scal 4 (by norm_num)]
  rw [show Real.sqrt 4 = 2 by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  simp

/-! ### the COCYCLE, instantiated on a manifold with two genuinely distinct charts -/

theorem cocycle_icc_std :
    SteklovLean.CocycleFamily (M := MI) (𝓡∂ 1) (dens RBstd) :=
  @SteklovLean.cocycleFamily_riemannianChartDensity E1 (EuclideanHalfSpace 1) MI _ _ _ _
    (𝓡∂ 1) _ _ RBstd (Fin 1) _ _ b1

theorem cocycle_icc_scal (c : ℝ) (hc : 0 < c) :
    SteklovLean.CocycleFamily (M := MI) (𝓡∂ 1) (dens (RBscal c hc)) :=
  @SteklovLean.cocycleFamily_riemannianChartDensity E1 (EuclideanHalfSpace 1) MI _ _ _ _
    (𝓡∂ 1) _ _ (RBscal c hc) (Fin 1) _ _ b1


/-! ### attempt: IsContinuousRiemannianBundle -/

attribute [local instance] RBstd

open SteklovLean in
/-- The chart frame on `Icc 0 1` is `±id`. -/
theorem chartFrame_pm (x b : MI) (hb : b ∈ (chartAt (EuclideanHalfSpace 1) x).source) :
    SteklovLean.chartFrame (𝓡∂ 1) x b = ContinuousLinearMap.id ℝ E1
      ∨ SteklovLean.chartFrame (𝓡∂ 1) x b = -ContinuousLinearMap.id ℝ E1 := by
  have hy : extChartAt (𝓡∂ 1) x b
      ∈ ((extChartAt (𝓡∂ 1) x).symm.trans (extChartAt (𝓡∂ 1) b)).source :=
    SteklovLean.mem_ext_coord_change_source (I := 𝓡∂ 1) (x := b) (x' := x) b hb
      (mem_chart_source _ b)
  have hbsrc : b ∈ (extChartAt (𝓡∂ 1) x).source := by rwa [extChartAt_source]
  have hbridge := SteklovLean.fderivWithin_ext_coord_change_eq_tangentCoordChange
    (I := 𝓡∂ 1) b x hy
  rw [(extChartAt (𝓡∂ 1) x).left_inv hbsrc] at hbridge
  have hcf : SteklovLean.chartFrame (𝓡∂ 1) x b = tangentCoordChange (𝓡∂ 1) x b b := rfl
  rw [hcf, ← hbridge]
  by_cases hb1 : (b : ℝ) < 1 <;> by_cases hx1 : (x : ℝ) < 1
  · exact Or.inl (RefIcc.fderiv_id_case b x (by
      rw [Icc_chartedSpaceChartAt_of_le_top hb1, Icc_chartedSpaceChartAt_of_le_top hx1]) hy)
  · exact Or.inr (RefIcc.fderiv_refl_case b x
      (RefIcc.ext_reflect' b x hb1 (not_lt.mp hx1)) hy)
  · exact Or.inr (RefIcc.fderiv_refl_case b x
      (RefIcc.ext_reflect b x (not_lt.mp hb1) hx1) hy)
  · exact Or.inl (RefIcc.fderiv_id_case b x (by
      rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.mp hb1),
        Icc_chartedSpaceChartAt_of_top_le (not_lt.mp hx1)]) hy)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
instance instICRB : IsContinuousRiemannianBundle E1 (fun x : MI ↦ TangentSpace (𝓡∂ 1) x) := by
  refine ⟨fun _ ↦ (innerSL ℝ (E := E1) : E1 →L[ℝ] E1 →L[ℝ] ℝ), ?_, fun x v w ↦ rfl⟩
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  refine ContinuousAt.congr (continuousAt_const (y := (innerSL ℝ (E := E1)))) ?_
  have hnb : (chartAt (EuclideanHalfSpace 1) x).source ∈ nhds x :=
    (chartAt (EuclideanHalfSpace 1) x).open_source.mem_nhds (mem_chart_source _ x)
  filter_upwards [hnb] with b hb
  rw [hom_trivializationAt_apply]
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  have hbase2 : b ∈ (trivializationAt (E1 →L[ℝ] ℝ)
      (fun z : MI ↦ TangentSpace (𝓡∂ 1) z →L[ℝ] ℝ) x).baseSet := ⟨hb, Set.mem_univ _⟩
  rw [Trivialization.continuousLinearMapAt_apply,
    Trivialization.coe_linearMapAt_of_mem _ hbase2]
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.coe_comp, Function.comp_apply]
  have hbase3 : b ∈ (trivializationAt ℝ (fun _ : MI ↦ ℝ) x).baseSet := Set.mem_univ _
  rw [Trivialization.continuousLinearMapAt_apply,
    Trivialization.coe_linearMapAt_of_mem _ hbase3]
  have hC : (SteklovLean.chartFrame (𝓡∂ 1) x b : E1 →L[ℝ] TangentSpace (𝓡∂ 1) b)
      = Trivialization.symmL ℝ (trivializationAt E1 (TangentSpace (𝓡∂ 1)) x) b :=
    SteklovLean.chartFrame_eq_symmL (𝓡∂ 1) hb
  rw [← hC]
  rcases chartFrame_pm x b hb with h | h <;> rw [h] <;>
    simp [Bundle.Trivial.trivialization_apply]
  all_goals rfl


/-! ### the density on the whole chart target, and THE MEASURE -/

theorem det_chartFrame_sq (x : MI) {p : MI} (hp : p ∈ (chartAt (EuclideanHalfSpace 1) x).source) :
    LinearMap.det (SteklovLean.chartFrame (𝓡∂ 1) x p).toLinearMap ^ 2 = 1 := by
  rcases chartFrame_pm x p hp with h | h <;> rw [h]
  · simp
  · have : (-ContinuousLinearMap.id ℝ E1).toLinearMap = (-1 : ℝ) • LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num

theorem chartGram_std_det (x : MI) {p : MI} (hp : p ∈ (chartAt (EuclideanHalfSpace 1) x).source) :
    (SteklovLean.chartGram (𝓡∂ 1) b1 x p).det = 1 := by
  rw [SteklovLean.chartGram, SteklovLean.chartMetric, SteklovLean.det_toMatrix_bilin_comp,
    det_chartFrame_sq x hp, one_mul]
  exact gram_std p

/-- The density of the flat metric on `Icc 0 1` is identically `1` on every chart target. -/
theorem dens_std_target (x : MI) {y : E1} (hy : y ∈ (extChartAt (𝓡∂ 1) x).target) :
    dens RBstd x y = 1 := by
  unfold dens
  rw [SteklovLean.riemannianChartDensity_of_mem (𝓡∂ 1) b1 x hy,
    chartGram_std_det x (by
      have := (extChartAt (𝓡∂ 1) x).map_target hy
      rwa [extChartAt_source] at this)]
  simp

/-- **The construction, instantiated on `Icc 0 1`** — a manifold with corners whose atlas
has two genuinely distinct charts. -/
theorem icc_riemannian_measure_unique :
    ∃! ν : Measure MI, ∀ x : MI,
      ν.restrict (chartAt (EuclideanHalfSpace 1) x).source
        = (Measure.map (extChartAt (𝓡∂ 1) x).symm
            (((volume : Measure E1).withDensity (dens RBstd x)).restrict
              (extChartAt (𝓡∂ 1) x).target)).restrict
          (chartAt (EuclideanHalfSpace 1) x).source :=
  SteklovLean.existsUnique_riemannianMeasure (𝓡∂ 1) (volume : Measure E1) b1

/-- **and it is NOT the zero measure.** -/
theorem icc_riemannian_measure_pos :
    ∃ ν : Measure MI,
      (∀ (x : MI) (s : Set MI), MeasurableSet s → s ⊆ (chartAt (EuclideanHalfSpace 1) x).source →
        ν s = ∫⁻ y in extChartAt (𝓡∂ 1) x '' s, dens RBstd x y ∂(volume : Measure E1))
      ∧ 0 < ν univ := by
  obtain ⟨ν, -, happly⟩ :=
    SteklovLean.exists_riemannianMeasure_apply (M := MI) (𝓡∂ 1) (volume : Measure E1) b1
  refine ⟨ν, happly, ?_⟩
  have hL := happly (⊥ : MI) RefIcc.Lsrc RefIcc.isOpen_Lsrc.measurableSet (subset_refl _)
  have himg : extChartAt (𝓡∂ 1) (⊥ : MI) '' RefIcc.Lsrc ⊆ (extChartAt (𝓡∂ 1) (⊥ : MI)).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (extChartAt (𝓡∂ 1) (⊥ : MI)).map_source (by rwa [extChartAt_source])
  have h1 : ν RefIcc.Lsrc = volume (extChartAt (𝓡∂ 1) (⊥ : MI) '' RefIcc.Lsrc) := by
    rw [hL, ← setLIntegral_one]
    exact setLIntegral_congr_fun
      (SteklovLean.measurableSet_extChartAt_image (I := 𝓡∂ 1) (⊥ : MI)
        RefIcc.isOpen_Lsrc.measurableSet (subset_refl _))
      (fun y hy => dens_std_target (⊥ : MI) (himg hy))
  have h2 : 0 < volume (extChartAt (𝓡∂ 1) (⊥ : MI) '' RefIcc.Lsrc) :=
    lt_of_lt_of_le
      (SteklovLean.isOpen_Sopen.measure_pos volume SteklovLean.Sopen_nonempty)
      (measure_mono RefIcc.Sopen_subset_image)
  exact lt_of_lt_of_le (h1 ▸ h2) (measure_mono (subset_univ _))

end REF

section AxiomCheck
/-- info: 'REF.gStd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REF.gStd
/-- info: 'REF.gScal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REF.gScal
/-- info: 'REF.gram_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REF.gram_std
/-- info: 'REF.gram_scal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REF.gram_scal
/-- info: 'REF.dens_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REF.dens_differs
/-- info: 'REF.cocycle_icc_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REF.cocycle_icc_std
/-- info: 'REF.cocycle_icc_scal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REF.cocycle_icc_scal
/-- info: 'REF.chartFrame_pm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REF.chartFrame_pm
/-- info: 'REF.instICRB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REF.instICRB
/-- info: 'REF.dens_std_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REF.dens_std_target
/-- info: 'REF.icc_riemannian_measure_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REF.icc_riemannian_measure_unique
/-- info: 'REF.icc_riemannian_measure_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms REF.icc_riemannian_measure_pos
end AxiomCheck
