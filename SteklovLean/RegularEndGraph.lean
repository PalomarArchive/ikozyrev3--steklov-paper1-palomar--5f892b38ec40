module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Fourier.AddCircle
public import SteklovLean.CircleFourierL2

@[expose] public section

/-!
# The first-order metric of a graphical end

Paper 1 defines a regular end as a graph `X ↦ (X, f X)` outside a compact set.  Before one can
construct its conformal cylinder, the induced metric has the exact first-order formula

`g_X(v,w) = ⟪v,w⟫ + Df(X)(v) Df(X)(w)`.

This file formalizes precisely that elementary graph calculation, using the Euclidean `L²`
product `WithLp 2 (E × ℝ)`.  It does **not** construct a graph end, prove the graph is embedded,
derive the regular-end asymptotics, or produce a conformal coordinate.  In particular it does not
transfer flat harmonicity or identify the paper's Riemannian gradient.
-/

open scoped InnerProductSpace
open scoped Function
open scoped NNReal
open scoped Topology
open scoped Pointwise
open MeasureTheory
open MeasureTheory.Measure Metric
open Filter
open Set

noncomputable section

namespace SteklovLean.RegularEndGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

instance circleFact : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The scalar inverse-cubic radial envelope is integrable outside the unit disk.  This uses
Mathlib's standard improper-integral theorem only; it neither integrates a graph density over
angle nor constructs an induced area measure. -/
theorem integrableOn_rpow_neg_three_Ioi_one :
    IntegrableOn (fun r : ℝ ↦ r ^ (-3 : ℝ)) (Set.Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one

/-- A measurable scalar radial function dominated by the inverse-cubic envelope is integrable
outside the unit disk.  This is a one-dimensional radial lemma only: it supplies neither angular
integration nor a graph pullback/induced-area measure. -/
theorem IntegrableOn.of_norm_le_rpow_neg_three_Ioi_one
    {g : ℝ → ℝ} {K : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi 1)))
    (hbound : ∀ r ∈ Set.Ioi (1 : ℝ), ‖g r‖ ≤ K * r ^ (-3 : ℝ)) :
    IntegrableOn g (Set.Ioi 1) := by
  refine (integrableOn_rpow_neg_three_Ioi_one.const_mul K).mono' hg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact hbound r hr

/-- The inverse-cubic radial envelope is integrable for the genuine two-dimensional product
measure on an exterior polar coordinate strip with a compact angular interval.  This is still a
coordinate-product measure statement only; no graph pullback, area formula, or intrinsic
curvature interpretation is used. -/
theorem integrable_rpow_neg_three_fst_polarStrip
    (θ₀ θ₁ : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ (-3 : ℝ))
      ((volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁))) := by
  have hrad : Integrable (fun r : ℝ ↦ r ^ (-3 : ℝ)) (volume.restrict (Set.Ioi 1)) :=
    integrableOn_rpow_neg_three_Ioi_one
  have hang : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Icc θ₀ θ₁)) := by
    simpa only [IntegrableOn] using
      (integrableOn_const (s := Set.Icc θ₀ θ₁) measure_Icc_lt_top.ne)
  have hprod := hrad.op_fst_snd (op := fun x y : ℝ ↦ x * y) continuous_mul
    ⟨1, by intro x y; simp⟩ hang
  simpa using hprod

/-- A measurable scalar coordinate function dominated by the inverse-cubic envelope is
integrable for the exterior polar-strip product measure.  The measurability and domination of
any graph density remain separate obligations; this theorem does not define such a density. -/
theorem Integrable.of_norm_le_rpow_neg_three_fst_polarStrip
    {g : ℝ × ℝ → ℝ} {K θ₀ θ₁ : ℝ}
    (hg : AEStronglyMeasurable g
      ((volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁))) )
    (hbound : ∀ p : ℝ × ℝ, ‖g p‖ ≤ K * p.1 ^ (-3 : ℝ)) :
    Integrable g ((volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁))) := by
  refine (integrable_rpow_neg_three_fst_polarStrip θ₀ θ₁).const_mul K |>.mono' hg ?_
  filter_upwards with p
  exact hbound p

/-- The open exterior planar base domain `R < |X|` used by a graphical regular end. -/
abbrev exteriorBase (R : ℝ) := {x : WithLp 2 (ℝ × ℝ) // R < ‖x‖}

/-- The graph of a height function genuinely defined only on an exterior base domain. -/
def exteriorGraphMap {R : ℝ} (f : exteriorBase R → ℝ) : exteriorBase R →
    WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  fun x => (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ).symm (x.1, f x)

/-- A graphical exterior-end parametrization is injective, without extending its height function
across the inner boundary. -/
theorem exteriorGraphMap_injective {R : ℝ} (f : exteriorBase R → ℝ) :
    Function.Injective (exteriorGraphMap f) := by
  intro x y hxy
  have hxy' := congrArg (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ) hxy
  apply Subtype.ext
  simpa [exteriorGraphMap] using congrArg Prod.fst hxy'

/-- A continuous exterior height gives a topological embedding of its graph into Euclidean
three-space.  This is an exterior graph statement only, with no ambient surface identification. -/
theorem isEmbedding_exteriorGraphMap {R : ℝ} {f : exteriorBase R → ℝ}
    (hf : Continuous f) : Topology.IsEmbedding (exteriorGraphMap f) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ
  have hgraph : Topology.IsEmbedding (fun x : exteriorBase R ↦ (x, f x)) :=
    isEmbedding_graph hf
  have hbase : Topology.IsEmbedding
      (Prod.map ((↑) : exteriorBase R → WithLp 2 (ℝ × ℝ)) (id : ℝ → ℝ)) :=
    Topology.IsEmbedding.prodMap
      (isUniformEmbedding_subtype_val (p := fun x : WithLp 2 (ℝ × ℝ) ↦ R < ‖x‖)).isEmbedding
      (Homeomorph.refl ℝ).isEmbedding
  have he : Topology.IsEmbedding e.symm := e.symm.toHomeomorph.isEmbedding
  change Topology.IsEmbedding (fun x : exteriorBase R ↦ e.symm (x.1, f x))
  exact he.comp (hbase.comp hgraph)

/-- The Euclidean graph map, with `E × ℝ` equipped with its `L²` product metric. -/
def graphMap (f : E → ℝ) : E → WithLp 2 (E × ℝ) :=
  fun x => (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm (x, f x)

/-- A Euclidean graph parametrization is injective: its ambient base component recovers its
parameter. -/
theorem graphMap_injective (f : E → ℝ) : Function.Injective (graphMap f) := by
  intro x y hxy
  have hxy' := congrArg (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ) hxy
  simpa [graphMap] using congrArg Prod.fst hxy'

/-- A continuous height gives a continuous Euclidean graph parametrization.  This supplies only
the topological regularity of a supplied graph map; it is not an area formula or an identification
of its image with a geometric end. -/
theorem continuous_graphMap {f : E → ℝ} (hf : Continuous f) : Continuous (graphMap f) := by
  change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm ∘ fun x ↦ (id x, f x))
  exact
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
      (continuous_id.prodMk hf)

/-- The actual Euclidean graph parametrization has exactly the differentiability of its supplied
height.  This is a calculus prerequisite for the parametrized normal/second-derivative formulas;
it does not construct an intrinsic graph surface, an area measure, or a curvature integral. -/
theorem contDiff_graphMap {n : ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (graphMap f) := by
  change ContDiff ℝ n
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm ∘ fun x ↦ (id x, f x))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
    (contDiff_id.prodMk hf)

/-- The image of a compact coordinate set under a continuous graph parametrization is compact.
This makes the local graph carrier available to measure-theoretic prerequisites, but does not
relate its Hausdorff measure to the pointwise tangent density. -/
theorem isCompact_graphMap_image {f : E → ℝ} {s : Set E} (hf : Continuous f) (hs : IsCompact s) :
    IsCompact (graphMap f '' s) :=
  hs.image (continuous_graphMap hf)

/-- A continuous graph image of a compact coordinate set is Borel measurable.  This is merely a
carrier measurability fact and does not construct induced surface measure or a pushforward-density
identity. -/
theorem measurableSet_graphMap_image [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {s : Set E} (hf : Continuous f) (hs : IsCompact s) :
    MeasurableSet (graphMap f '' s) :=
  (isCompact_graphMap_image hf hs).measurableSet

/-- The ambient base projection is a left inverse to the graph parametrization. -/
def graphBaseProjection : WithLp 2 (E × ℝ) → E :=
  fun z => ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ) z).1

/-- The ambient base projection as a continuous linear map. -/
def graphBaseProjectionCLM : WithLp 2 (E × ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap

theorem graphBaseProjectionCLM_apply (z : WithLp 2 (E × ℝ)) :
    graphBaseProjectionCLM z = graphBaseProjection z := rfl

/-- The ambient base projection of the graph model is continuous. -/
theorem continuous_graphBaseProjection : Continuous (graphBaseProjection : WithLp 2 (E × ℝ) → E) :=
  graphBaseProjectionCLM.continuous

theorem graphBaseProjection_graphMap (f : E → ℝ) (x : E) :
    graphBaseProjection (graphMap f x) = x := by
  simp [graphBaseProjection, graphMap]

/-- The ambient exterior region determined by the base projection.  This is the appropriate
relative ambient space for an exterior graph: an exterior graph need not be proper into all of
Euclidean space because it can approach its omitted inner boundary. -/
abbrev exteriorAmbientBase (R : ℝ) :=
  {z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) // R < ‖graphBaseProjection z‖}

/-- The base projection of the relative ambient exterior region lands back in the exterior
base domain. -/
def exteriorGraphBaseProjection {R : ℝ} : exteriorAmbientBase R → exteriorBase R :=
  fun z => ⟨graphBaseProjection z, z.2⟩

/-- The actual exterior graph map with codomain restricted to the corresponding ambient exterior
region.  This is only a topological proper-embedding carrier; it has no conformal or curvature
content. -/
def exteriorGraphMapToAmbient {R : ℝ} (f : exteriorBase R → ℝ) :
    exteriorBase R → exteriorAmbientBase R :=
  fun x => ⟨exteriorGraphMap f x, by
    change R < ‖graphBaseProjection (exteriorGraphMap f x)‖
    simpa [exteriorGraphMap, graphBaseProjection] using x.2⟩

/-- The ambient base projection recovers the parameter of an exterior graph. -/
theorem exteriorGraphBaseProjection_exteriorGraphMapToAmbient {R : ℝ}
    (f : exteriorBase R → ℝ) (x : exteriorBase R) :
    exteriorGraphBaseProjection (exteriorGraphMapToAmbient f x) = x := by
  apply Subtype.ext
  simp [exteriorGraphBaseProjection, exteriorGraphMapToAmbient, exteriorGraphMap,
    graphBaseProjection]

/-- A continuous exterior height gives a continuous graph map into its relative ambient exterior
region. -/
theorem continuous_exteriorGraphMapToAmbient {R : ℝ} {f : exteriorBase R → ℝ}
    (hf : Continuous f) : Continuous (exteriorGraphMapToAmbient f) := by
  change Continuous (fun x : exteriorBase R ↦
    (⟨exteriorGraphMap f x, (exteriorGraphMapToAmbient f x).2⟩ : exteriorAmbientBase R))
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ
  have hcont : Continuous (fun x : exteriorBase R ↦ e.symm (x.1, f x)) :=
    e.symm.continuous.comp (continuous_subtype_val.prodMk hf)
  exact hcont.subtype_mk _

/-- The relative ambient base projection is continuous. -/
theorem continuous_exteriorGraphBaseProjection {R : ℝ} :
    Continuous (exteriorGraphBaseProjection (R := R)) := by
  change Continuous (fun z : exteriorAmbientBase R ↦
    (⟨graphBaseProjection z, z.2⟩ : exteriorBase R))
  exact (continuous_graphBaseProjection.comp continuous_subtype_val).subtype_mk _

/-- A continuous exterior graph is a closed embedding in the ambient exterior region.  In
particular this gives its correct relative properness; it does not claim that the omitted-boundary
domain embeds properly into all ambient Euclidean space. -/
theorem isClosedEmbedding_exteriorGraphMapToAmbient {R : ℝ} {f : exteriorBase R → ℝ}
    (hf : Continuous f) : Topology.IsClosedEmbedding (exteriorGraphMapToAmbient f) := by
  refine ⟨?_, ?_⟩
  · refine Function.LeftInverse.isEmbedding
      (exteriorGraphBaseProjection_exteriorGraphMapToAmbient f)
      continuous_exteriorGraphBaseProjection (continuous_exteriorGraphMapToAmbient hf)
  · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ
    have hheight : Continuous (fun z : exteriorAmbientBase R ↦ (e z.1).2) :=
      (continuous_snd.comp e.continuous).comp continuous_subtype_val
    have hvalue : Continuous (fun z : exteriorAmbientBase R ↦
        f (exteriorGraphBaseProjection z)) :=
      hf.comp continuous_exteriorGraphBaseProjection
    have hclosed : IsClosed {z : exteriorAmbientBase R |
        (e z.1).2 = f (exteriorGraphBaseProjection z)} :=
      isClosed_eq hheight hvalue
    rw [show Set.range (exteriorGraphMapToAmbient f) =
        {z : exteriorAmbientBase R | (e z.1).2 = f (exteriorGraphBaseProjection z)} by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        change (e (e.symm (x.1, f x))).2 =
          f (exteriorGraphBaseProjection (exteriorGraphMapToAmbient f x))
        rw [e.apply_symm_apply,
          exteriorGraphBaseProjection_exteriorGraphMapToAmbient]
      · intro hz
        refine ⟨exteriorGraphBaseProjection z, ?_⟩
        apply Subtype.ext
        apply e.injective
        apply Prod.ext
        · rfl
        · change (e (e.symm ((e z.1).1, f (exteriorGraphBaseProjection z)))).2 = (e z.1).2
          rw [e.apply_symm_apply]
          exact hz.symm]
    exact hclosed

/-- The supplied continuous exterior graph is homeomorphic to its actual relative ambient range.
This packages the already proved closed embedding as a named graph-end carrier; it does not equip
that range with an induced metric, identify it with a paper surface, or prove an area formula. -/
noncomputable def exteriorGraphCarrierHomeomorph {R : ℝ} {f : exteriorBase R → ℝ}
    (hf : Continuous f) : exteriorBase R ≃ₜ Set.range (exteriorGraphMapToAmbient f) :=
  (isClosedEmbedding_exteriorGraphMapToAmbient hf).isEmbedding.toHomeomorph

@[simp] theorem exteriorGraphCarrierHomeomorph_apply {R : ℝ} {f : exteriorBase R → ℝ}
    (hf : Continuous f) (x : exteriorBase R) :
    exteriorGraphCarrierHomeomorph hf x =
      ⟨exteriorGraphMapToAmbient f x, ⟨x, rfl⟩⟩ := rfl

/-- The inverse of the named graph carrier homeomorphism is the ambient base projection. -/
@[simp] theorem exteriorGraphCarrierHomeomorph_symm_apply
    {R : ℝ} {f : exteriorBase R → ℝ} (hf : Continuous f)
    (z : Set.range (exteriorGraphMapToAmbient f)) :
    (exteriorGraphCarrierHomeomorph hf).symm z = exteriorGraphBaseProjection z.1 := by
  rcases z with ⟨z, ⟨x, rfl⟩⟩
  simp [exteriorGraphCarrierHomeomorph,
    exteriorGraphBaseProjection_exteriorGraphMapToAmbient]

/-- A continuous exterior graph is proper into its relative ambient exterior region.  This is a
genuine topological end-carrier fact, but does not supply finite total curvature, a conformal
uniformization, or a geometric surface identification. -/
theorem isProperMap_exteriorGraphMapToAmbient {R : ℝ} {f : exteriorBase R → ℝ}
    (hf : Continuous f) : IsProperMap (exteriorGraphMapToAmbient f) :=
  (isClosedEmbedding_exteriorGraphMapToAmbient hf).isProperMap

/-- Properness is exactly the topological hypothesis needed to transport local finiteness of a
measure through a measurable map. This is a reusable reduction seam; it makes no claim that a
particular polar or geometric-end parametrization is proper. -/
theorem isFiniteMeasureOnCompacts_map_of_isProperMap
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [MeasurableSpace β] [BorelSpace β] [T2Space β]
    (F : α → β) (μ : Measure α) [IsFiniteMeasureOnCompacts μ]
    (hF : Measurable F) (hproper : IsProperMap F) :
    IsFiniteMeasureOnCompacts (Measure.map F μ) where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply hF hK.measurableSet]
    exact (hproper.isCompact_preimage hK).measure_lt_top

/-- Any measure already finite on compact subsets of the exterior graph parameter domain remains
finite on compact subsets after transport by the actual proper exterior graph embedding.  This
is a measure-transport prerequisite for a future coordinate or induced graph-area construction;
it does not define such a measure or identify it with Hausdorff area. -/
theorem isFiniteMeasureOnCompacts_map_exteriorGraphMapToAmbient
    {R : ℝ} {f : exteriorBase R → ℝ} (hf : Continuous f)
    (μ : Measure (exteriorBase R)) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (Measure.map (exteriorGraphMapToAmbient f) μ) :=
  isFiniteMeasureOnCompacts_map_of_isProperMap (exteriorGraphMapToAmbient f) μ
    (isClosedEmbedding_exteriorGraphMapToAmbient hf).measurableEmbedding.measurable
    (isProperMap_exteriorGraphMapToAmbient hf)

/-- A continuous graph height makes its graph map a topological embedding, because the ambient
base projection is a continuous left inverse.  This describes only the supplied graph carrier;
it neither identifies a paper end nor relates Hausdorff measure to the tangent density. -/
theorem isEmbedding_graphMap {f : E → ℝ} (hf : Continuous f) : Topology.IsEmbedding (graphMap f) := by
  refine Function.LeftInverse.isEmbedding ?_ continuous_graphBaseProjection (continuous_graphMap hf)
  exact graphBaseProjection_graphMap f

/-- The range of a continuous Euclidean graph is closed in the ambient `L²` product.  This is a
topological carrier fact obtained from the closed equality locus of its height coordinate; it
does not identify any induced area measure. -/
theorem isClosed_range_graphMap {f : E → ℝ} (hf : Continuous f) : IsClosed (Set.range (graphMap f)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  have hheight : Continuous (fun z : WithLp 2 (E × ℝ) ↦ (e z).2) :=
    continuous_snd.comp e.continuous
  have hvalue : Continuous (fun z : WithLp 2 (E × ℝ) ↦ f (graphBaseProjection z)) :=
    hf.comp continuous_graphBaseProjection
  have hclosed : IsClosed {z : WithLp 2 (E × ℝ) | (e z).2 = f (graphBaseProjection z)} :=
    isClosed_eq hheight hvalue
  rw [show Set.range (graphMap f) = {z : WithLp 2 (E × ℝ) | (e z).2 = f (graphBaseProjection z)} by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      simp [e, graphMap, graphBaseProjection]
    · intro hz
      refine ⟨(e z).1, ?_⟩
      apply e.injective
      apply Prod.ext
      · rfl
      · simpa [e, graphMap, graphBaseProjection] using hz.symm]
  exact hclosed

/-- A continuous Euclidean graph is a closed embedding.  The result supplies a clean ambient
carrier for measure-theoretic work, but it is not a nonlinear area formula or a geometric-end
identification. -/
theorem isClosedEmbedding_graphMap {f : E → ℝ} (hf : Continuous f) :
    Topology.IsClosedEmbedding (graphMap f) :=
  ⟨isEmbedding_graphMap hf, isClosed_range_graphMap hf⟩

/-- A continuous Euclidean graph map is measurably embedded in its ambient product.  This permits
ordinary pushforward-measure syntax, while leaving the required `sqrt(det g)` identification
entirely open. -/
theorem measurableEmbedding_graphMap [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) : MeasurableEmbedding (graphMap f) :=
  (isClosedEmbedding_graphMap hf).measurableEmbedding

/-- The ambient base projection does not increase the Euclidean `L²` norm.  This is the metric
half of the graph's global noncollapse; it does not compare graph area with a coordinate measure.
-/
theorem norm_graphBaseProjection_le (z : WithLp 2 (E × ℝ)) :
    ‖graphBaseProjection z‖ ≤ ‖z‖ :=
  WithLp.norm_fst_le E z

/-- Every Euclidean graph parametrization is globally 1-antilipschitz because the ambient base
projection is a norm-nonincreasing left inverse.  It yields only a one-sided metric/Hausdorff
noncollapse statement, not the nonlinear area formula needed for the regular-end bridge. -/
theorem antilipschitzWith_graphMap (f : E → ℝ) : AntilipschitzWith 1 (graphMap f) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have h := norm_graphBaseProjection_le (graphMap f x - graphMap f y)
  rw [← graphBaseProjectionCLM_apply, map_sub, graphBaseProjectionCLM_apply,
    graphBaseProjectionCLM_apply, graphBaseProjection_graphMap,
    graphBaseProjection_graphMap] at h
  exact h

/-- A `K`-Lipschitz height has a globally Lipschitz graph parametrization.  The displayed
constant is the standard product-to-`L²` transport constant times `max(1,K)`.  Together with
the graph's 1-antilipschitz property this gives only metric bi-Lipschitz control under the stated
hypothesis; it does not supply the Jacobian-density equality of a nonlinear area formula. -/
theorem lipschitzWith_graphMap {K : NNReal} {f : E → ℝ} (hf : LipschitzWith K f) :
    LipschitzWith ((2 : NNReal) ^ ((1 / (2 : ENNReal)).toReal) * (1 ⊔ K)) (graphMap f) := by
  change LipschitzWith _ ((WithLp.toLp 2) ∘ fun x ↦ (x, f x))
  simpa [Function.comp_def] using
    (WithLp.prod_lipschitzWith_toLp 2 E ℝ).comp (LipschitzWith.id.prodMk hf)

/-- A uniform bound on the actual Fréchet derivative over a convex coordinate set makes the
graph parametrization Lipschitz there.  This is the mean-value-theorem reduction needed to turn
a concrete derivative bound on a compact graph shell into the coarse Hausdorff estimate below;
it still does not identify the sharp tangent density. -/
theorem lipschitzOnWith_graphMap_of_nnnorm_fderiv_le
    {f : E → ℝ} {s : Set E} {C : NNReal}
    (hderiv : ∀ x ∈ s, DifferentiableAt ℝ f x)
  (hbound : ∀ x ∈ s, ‖fderiv ℝ f x‖₊ ≤ C) (hs : Convex ℝ s) :
    LipschitzOnWith ((2 : NNReal) ^ ((1 / (2 : ENNReal)).toReal) * (1 ⊔ C))
      (graphMap f) s := by
  have hheight : LipschitzOnWith C f s :=
    hs.lipschitzOnWith_of_nnnorm_fderiv_le hderiv hbound
  change LipschitzOnWith _ ((WithLp.toLp 2) ∘ fun x ↦ (x, f x)) s
  simpa [Function.comp_def] using
    (WithLp.prod_lipschitzWith_toLp 2 E ℝ).comp_lipschitzOnWith
      (LipschitzWith.id.lipschitzOnWith.prodMk hheight)

/-- A globally `C¹` graph height is Lipschitz on every supplied convex compact coordinate set.
This removes the preceding derivative-bound premise by Mathlib's compact mean-value theorem, but
only on that chosen compact set.  It does not construct a noncompact exterior graph, identify a
geometric shell, or establish any density-weighted area formula. -/
theorem exists_lipschitzOnWith_graphMap_of_contDiff
    {f : E → ℝ} {s : Set E} (hf : ContDiff ℝ 1 f)
    (hsconvex : Convex ℝ s) (hscompact : IsCompact s) :
    ∃ K : NNReal, LipschitzOnWith K (graphMap f) s := by
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num) hsconvex hscompact
  refine ⟨(2 : NNReal) ^ ((1 / (2 : ENNReal)).toReal) * (1 ⊔ K), ?_⟩
  change LipschitzOnWith _ ((WithLp.toLp 2) ∘ fun x ↦ (x, f x)) s
  simpa [Function.comp_def] using
    (WithLp.prod_lipschitzWith_toLp 2 E ℝ).comp_lipschitzOnWith
      (LipschitzWith.id.lipschitzOnWith.prodMk hK)

/-- A graph parametrization cannot decrease Hausdorff measure, by the ambient base projection.
This is only the one-sided noncollapse consequence of a 1-antilipschitz map; it is not the
weighted nonlinear area formula, and gives no reverse bound or density equality. -/
theorem hausdorffMeasure_le_graphMap_image [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) {d : ℝ} (hd : 0 ≤ d) (s : Set E) :
    μH[d] s ≤ μH[d] (graphMap f '' s) := by
  simpa using (antilipschitzWith_graphMap f).le_hausdorffMeasure_image hd s

/-- Under an explicit global Lipschitz bound on the height, the graph image has the standard
upper Hausdorff-measure bound from its Lipschitz constant.  Alongside the preceding lower bound,
this gives only two-sided coarse metric control; it neither identifies the sharp pointwise
`normDet` density nor proves a pushforward-measure equality. -/
theorem hausdorffMeasure_graphMap_image_le [MeasurableSpace E] [BorelSpace E]
    {K : NNReal} {f : E → ℝ} (hf : LipschitzWith K f) {d : ℝ} (hd : 0 ≤ d) (s : Set E) :
    μH[d] (graphMap f '' s) ≤
      (((((2 : NNReal) ^ ((1 / (2 : ENNReal)).toReal) * (1 ⊔ K)) : NNReal) : ENNReal) ^ d) *
        μH[d] s :=
  (lipschitzWith_graphMap hf).hausdorffMeasure_image_le hd s

/-- The mean-value derivative premise gives the corresponding coarse upper Hausdorff bound for
the graph on a convex coordinate set.  It does not upgrade this inequality to the nonlinear
area formula with the pointwise `normDet` weight. -/
theorem hausdorffMeasure_graphMap_image_le_of_nnnorm_fderiv_le [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {s : Set E} {C : NNReal}
    (hderiv : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hbound : ∀ x ∈ s, ‖fderiv ℝ f x‖₊ ≤ C) (hs : Convex ℝ s)
    {d : ℝ} (hd : 0 ≤ d) :
    μH[d] (graphMap f '' s) ≤
      (((((2 : NNReal) ^ ((1 / (2 : ENNReal)).toReal) * (1 ⊔ C)) : NNReal) : ENNReal) ^ d) *
        μH[d] s :=
  (lipschitzOnWith_graphMap_of_nnnorm_fderiv_le hderiv hbound hs).hausdorffMeasure_image_le hd

/- A compact coordinate patch of a Lipschitz graph has finite two-dimensional Hausdorff measure.
This is a carrier/measure prerequisite for the missing nonlinear graph area formula: it does not
identify that measure with the pointwise `sqrt(det g)` density. -/
theorem measure_graphMap_image_lt_top_of_lipschitzWith
    [MeasurableSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (μH[2] : Measure E)]
    {f : E → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    {s : Set E} (hs : IsCompact s) :
    μH[2] (graphMap f '' s) < ⊤ := by
  have hsource : μH[2] s < ⊤ := by
    exact IsFiniteMeasureOnCompacts.lt_top_of_isCompact hs
  have hupper := hausdorffMeasure_graphMap_image_le hf (d := (2 : ℝ)) (by norm_num) s
  exact lt_of_le_of_lt hupper (ENNReal.mul_lt_top (by finiteness) hsource)

/-- On a supplied convex compact coordinate set, a globally `C¹` graph height has some coarse
Hausdorff upper bound.  This packages the compact mean-value reduction as a consumer, but does
not choose an exterior graph domain, identify a geometric end, or prove the nonlinear
`sqrt(det g)` area formula. -/
theorem exists_hausdorffMeasure_graphMap_image_le_of_contDiff [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {s : Set E} (hf : ContDiff ℝ 1 f)
    (hsconvex : Convex ℝ s) (hscompact : IsCompact s) {d : ℝ} (hd : 0 ≤ d) :
    ∃ K : NNReal, μH[d] (graphMap f '' s) ≤ (K : ENNReal) ^ d * μH[d] s := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_graphMap_of_contDiff hf hsconvex hscompact
  exact ⟨K, hK.hausdorffMeasure_image_le hd⟩

/-- The differential of `graphMap`, expressed through a supplied derivative of `f`. -/
def graphDifferential (f' : E →L[ℝ] ℝ) : E →L[ℝ] WithLp 2 (E × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ E).prod f')

/-- The explicit, generally unnormalized normal candidate for a Euclidean graph.  Its second
component is one, while the base component is the negative adjoint of the height differential.
This is a pointwise Hilbert-space calculation only: it does not yet identify a normal bundle,
construct a second fundamental form, or estimate curvature. -/
def graphNormalCandidate [CompleteSpace E] (f' : E →L[ℝ] ℝ) : WithLp 2 (E × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm (-(ContinuousLinearMap.adjoint f') 1, 1)

/-- The displayed normal candidate is orthogonal to every vector in the actual graph tangent
map.  This makes the first normal-direction reduction from the graph parametrization without
assuming a codimension-one normal bundle or a curvature model. -/
theorem inner_graphNormalCandidate_graphDifferential [CompleteSpace E]
    (f' : E →L[ℝ] ℝ) (v : E) :
    ⟪graphNormalCandidate f', graphDifferential f' v⟫_ℝ = 0 := by
  change ⟪(WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
      (-(ContinuousLinearMap.adjoint f') 1, 1),
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm (v, f' v)⟫_ℝ = 0
  simp only [WithLp.prod_inner_apply, WithLp.prodContinuousLinearEquiv_symm_apply,
    inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-- The graph normal candidate cannot vanish, because its vertical component is one. -/
theorem graphNormalCandidate_ne_zero [CompleteSpace E] (f' : E →L[ℝ] ℝ) :
    graphNormalCandidate f' ≠ 0 := by
  intro hzero
  have hpair := congrArg (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ) hzero
  simpa [graphNormalCandidate] using congrArg Prod.snd hpair

/-- The squared length of the explicit graph normal is exactly the squared adjoint-gradient
length plus one.  This is the normalization denominator for a future unit normal, not a
second-fundamental-form or curvature estimate. -/
theorem norm_sq_graphNormalCandidate [CompleteSpace E] (f' : E →L[ℝ] ℝ) :
    ‖graphNormalCandidate f'‖ ^ 2 = ‖(ContinuousLinearMap.adjoint f') 1‖ ^ 2 + 1 := by
  rw [graphNormalCandidate, WithLp.prod_norm_sq_eq_of_L2]
  simp [WithLp.prodContinuousLinearEquiv_symm_apply]

/-- The normalizing length of a graph normal is at least one. -/
theorem one_le_norm_graphNormalCandidate [CompleteSpace E] (f' : E →L[ℝ] ℝ) :
    1 ≤ ‖graphNormalCandidate f'‖ := by
  have hsquare : 1 ^ 2 ≤ ‖graphNormalCandidate f'‖ ^ 2 := by
    rw [norm_sq_graphNormalCandidate]
    nlinarith [sq_nonneg ‖(ContinuousLinearMap.adjoint f') 1‖]
  nlinarith [hsquare,
    norm_nonneg (graphNormalCandidate f')]

/-- The graph normal's normalization denominator is strictly positive. -/
theorem norm_pos_graphNormalCandidate [CompleteSpace E] (f' : E →L[ℝ] ℝ) :
    0 < ‖graphNormalCandidate f'‖ := norm_pos_iff.mpr (graphNormalCandidate_ne_zero f')

/-- The canonically normalized pointwise normal direction of a Euclidean graph. -/
def graphUnitNormal [CompleteSpace E] (f' : E →L[ℝ] ℝ) : WithLp 2 (E × ℝ) :=
  ‖graphNormalCandidate f'‖⁻¹ • graphNormalCandidate f'

/-- The explicit graph normal candidate varies continuously with the supplied height
differential.  This is a pointwise Hilbert-space continuity fact, not a normal-bundle section. -/
theorem continuous_graphNormalCandidate [CompleteSpace E] :
    Continuous (fun f' : E →L[ℝ] ℝ ↦ graphNormalCandidate f') := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  have hadj : Continuous (fun f' : E →L[ℝ] ℝ ↦ ContinuousLinearMap.adjoint f') :=
    (ContinuousLinearMap.adjoint : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (ℝ →L[ℝ] E)).continuous
  change Continuous (fun f' : E →L[ℝ] ℝ ↦ e.symm
    (-(ContinuousLinearMap.adjoint f') 1, 1))
  exact e.symm.continuous.comp ((hadj.clm_apply continuous_const).neg.prodMk continuous_const)

/-- The normalized graph normal varies continuously with the height differential.  Positivity
of its explicit normalizing length supplies the needed continuity of inversion. -/
theorem continuous_graphUnitNormal [CompleteSpace E] :
    Continuous (fun f' : E →L[ℝ] ℝ ↦ graphUnitNormal f') := by
  have hnormal := continuous_graphNormalCandidate (E := E)
  have hnorm : Continuous (fun f' : E →L[ℝ] ℝ ↦ ‖graphNormalCandidate f'‖) :=
    continuous_norm.comp hnormal
  have hinv : Continuous (fun f' : E →L[ℝ] ℝ ↦ ‖graphNormalCandidate f'‖⁻¹) :=
    hnorm.inv₀ fun f' ↦ ne_of_gt (norm_pos_graphNormalCandidate f')
  exact hinv.smul hnormal

/-- The graph unit normal really has unit length. -/
theorem norm_graphUnitNormal [CompleteSpace E] (f' : E →L[ℝ] ℝ) : ‖graphUnitNormal f'‖ = 1 := by
  have hpos := norm_pos_graphNormalCandidate f'
  have hne : ‖graphNormalCandidate f'‖ ≠ 0 := ne_of_gt hpos
  rw [graphUnitNormal, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ hne

/-- The explicit orthogonal projection of an ambient vector onto the pointwise unit normal line
of a Euclidean graph.  This is a pointwise Hilbert-space construction, not a global normal
bundle. -/
def graphNormalComponent [CompleteSpace E] (f' : E →L[ℝ] ℝ)
    (z : WithLp 2 (E × ℝ)) : WithLp 2 (E × ℝ) :=
  ⟪graphUnitNormal f', z⟫_ℝ • graphUnitNormal f'

/-- The normal-component projection has norm exactly the absolute normal coefficient. -/
theorem norm_graphNormalComponent [CompleteSpace E] (f' : E →L[ℝ] ℝ)
    (z : WithLp 2 (E × ℝ)) :
    ‖graphNormalComponent f' z‖ = |⟪graphUnitNormal f', z⟫_ℝ| := by
  rw [graphNormalComponent, norm_smul, norm_graphUnitNormal, mul_one, Real.norm_eq_abs]

/-- Normalizing the explicit graph normal preserves orthogonality to the actual tangent map. -/
theorem inner_graphUnitNormal_graphDifferential [CompleteSpace E]
    (f' : E →L[ℝ] ℝ) (v : E) :
    ⟪graphUnitNormal f', graphDifferential f' v⟫_ℝ = 0 := by
  rw [graphUnitNormal, real_inner_smul_left,
    inner_graphNormalCandidate_graphDifferential]
  ring

/-- The base projection is a left inverse to the actual graph tangent map.  Thus the graph
differential is injective before any appeal to a surface-level immersion API. -/
theorem graphBaseProjection_graphDifferential (f' : E →L[ℝ] ℝ) (v : E) :
    graphBaseProjection (graphDifferential f' v) = v := by
  simp [graphBaseProjection, graphDifferential]

/-- The supplied tangent map of a graph has no kernel.  This is the pointwise immersion part of
the graph geometry; it does not supply an induced manifold, a normal bundle, or curvature. -/
theorem graphDifferential_injective (f' : E →L[ℝ] ℝ) : Function.Injective (graphDifferential f') := by
  intro v w hvw
  simpa only [graphBaseProjection_graphDifferential] using
    congrArg graphBaseProjection hvw

/-- The graph tangent map has a continuous linear left inverse, supplied by the base projection. -/
theorem graphDifferential_hasLeftInverse (f' : E →L[ℝ] ℝ) :
    (graphDifferential f').HasLeftInverse := by
  refine ⟨graphBaseProjectionCLM, fun v ↦ ?_⟩
  exact graphBaseProjection_graphDifferential f' v

/-- The actual tangent range of a graph is closed.  This licenses the standard Hilbert-space
orthogonal-projection API in a future normal-projection step; it is not yet such a projection or
an induced tangent bundle. -/
theorem isClosed_range_graphDifferential (f' : E →L[ℝ] ℝ) :
    IsClosed ((graphDifferential f').range : Set (WithLp 2 (E × ℝ))) :=
  (graphDifferential_hasLeftInverse f').isClosed_range

/-- The closed pointwise tangent subspace of a Euclidean graph.  It is a subspace of the ambient
Euclidean vector space at one graph point, not a global tangent bundle on a surface. -/
def graphTangentClosedSubmodule [CompleteSpace E] (f' : E →L[ℝ] ℝ) :
    ClosedSubmodule ℝ (WithLp 2 (E × ℝ)) :=
  ⟨(graphDifferential f').range, isClosed_range_graphDifferential f'⟩

/-- Normalizing the graph normal preserves membership in the orthogonal complement of the tangent
range. -/
theorem graphUnitNormal_mem_range_orthogonal [CompleteSpace E] (f' : E →L[ℝ] ℝ) :
    graphUnitNormal f' ∈ (graphDifferential f').rangeᗮ := by
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨v, rfl⟩
  rw [graphUnitNormal, real_inner_smul_left]
  have hinner : ⟪graphNormalCandidate f', ((↑(graphDifferential f') : E →ₗ[ℝ] _) v)⟫_ℝ = 0 := by
    change ⟪graphNormalCandidate f', graphDifferential f' v⟫_ℝ = 0
    exact inner_graphNormalCandidate_graphDifferential f' v
  rw [hinner]
  ring

/-- The explicit normal-component projection lies in the orthogonal complement of the actual
pointwise graph tangent range.  This remains a statement at one parametrized graph point. -/
theorem graphNormalComponent_mem_range_orthogonal [CompleteSpace E] (f' : E →L[ℝ] ℝ)
    (z : WithLp 2 (E × ℝ)) :
    graphNormalComponent f' z ∈ (graphDifferential f').rangeᗮ := by
  rw [Submodule.mem_orthogonal']
  intro v hv
  calc
    ⟪graphNormalComponent f' z, v⟫_ℝ =
        ⟪graphUnitNormal f', z⟫_ℝ * ⟪graphUnitNormal f', v⟫_ℝ := by
      rw [graphNormalComponent, real_inner_smul_left]
    _ = ⟪graphUnitNormal f', z⟫_ℝ * ⟪v, graphUnitNormal f'⟫_ℝ := by
      rw [real_inner_comm (graphUnitNormal f') v]
    _ = 0 := by rw [graphUnitNormal_mem_range_orthogonal f' v hv, mul_zero]

/-- The Hilbert-space projection onto the closed pointwise graph tangent subspace annihilates the
unit normal.  This selects a projection at one tangent space only; it does not construct a global
normal bundle, an induced connection, or II. -/
theorem graphTangentProjection_unitNormal_eq_zero [CompleteSpace E] (f' : E →L[ℝ] ℝ) :
    (graphTangentClosedSubmodule f').toSubmodule.orthogonalProjectionOnto (graphUnitNormal f') = 0 := by
  exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
    (graphUnitNormal_mem_range_orthogonal f')

/-- The explicit graph normal candidate belongs to the orthogonal complement of the range of the
actual tangent map.  This packages the pointwise calculation in Mathlib's submodule language for
a future normal-projection construction, but it still does not identify that complement with a
line or define II. -/
theorem graphNormalCandidate_mem_range_orthogonal [CompleteSpace E] (f' : E →L[ℝ] ℝ) :
    graphNormalCandidate f' ∈ (graphDifferential f').rangeᗮ := by
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨v, rfl⟩
  exact inner_graphNormalCandidate_graphDifferential f' v

/-- The differential of the graph map is exactly the product of the identity and `Df`. -/
theorem hasFDerivAt_graphMap {f : E → ℝ} {x : E} {f' : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (graphMap f) (graphDifferential f') x := by
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk hf)

/-- A scalar linear approximation of the height is exactly the same approximation of the actual
graph parametrization.  The horizontal component cancels, and the `L²` norm of the remaining
vertical component is its scalar norm.  This is a genuine preparatory input for a future
codimension-one area proof; it does not identify any graph image measure with Hausdorff area. -/
theorem approximatesLinearOn_graphMap_of_approximatesLinearOn
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f f' s c) :
    ApproximatesLinearOn (graphMap f) (graphDifferential f') s c := by
  intro x hx y hy
  have hxy := hf x hx y hy
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  have hdiff : graphMap f x - graphMap f y - graphDifferential f' (x - y) =
      e.symm (0, f x - f y - f' (x - y)) := by
    apply e.injective
    simp [graphMap, graphDifferential, e]
  rw [hdiff]
  simpa [e] using hxy

/-- On a set where the height is `c`-close to its linearization, the graph map distorts the
linear tangent-image distance by at most the explicit factor `1 + c`.  The reverse comparison
comes from the base projection, which is a norm-nonincreasing left inverse of the graph
differential.  This is a quantitative local distortion estimate for the future area proof; it is
not a Hausdorff-measure identity. -/
theorem dist_graphMap_le_one_add_approximation_mul_dist_graphDifferential
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f f' s c) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    dist (graphMap f x) (graphMap f y) ≤
      (c + 1 : ℝ) * dist (graphDifferential f' x) (graphDifferential f' y) := by
  have happrox := approximatesLinearOn_graphMap_of_approximatesLinearOn hf x hx y hy
  have hbase : ‖x - y‖ ≤ ‖graphDifferential f' x - graphDifferential f' y‖ := by
    have h := norm_graphBaseProjection_le
      (graphDifferential f' x - graphDifferential f' y)
    rw [← graphBaseProjectionCLM_apply, map_sub, graphBaseProjectionCLM_apply,
      graphBaseProjectionCLM_apply, graphBaseProjection_graphDifferential,
      graphBaseProjection_graphDifferential] at h
    exact h
  have hbase' : ‖x - y‖ ≤ ‖graphDifferential f' (x - y)‖ := by
    simpa only [map_sub] using hbase
  rw [dist_eq_norm, dist_eq_norm]
  have hsplit : graphMap f x - graphMap f y =
      (graphMap f x - graphMap f y - graphDifferential f' (x - y)) +
        graphDifferential f' (x - y) := by abel
  rw [hsplit]
  calc
    ‖graphMap f x - graphMap f y - graphDifferential f' (x - y) +
        graphDifferential f' (x - y)‖ ≤
        ‖graphMap f x - graphMap f y - graphDifferential f' (x - y)‖ +
          ‖graphDifferential f' (x - y)‖ := norm_add_le _ _
    _ ≤ (c : ℝ) * ‖x - y‖ + ‖graphDifferential f' (x - y)‖ :=
      add_le_add_left happrox _
    _ ≤ (c : ℝ) * ‖graphDifferential f' (x - y)‖ +
        ‖graphDifferential f' (x - y)‖ := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left hbase' c.2) _
    _ = (c + 1 : ℝ) * ‖graphDifferential f' (x - y)‖ := by ring
    _ = (c + 1 : ℝ) * ‖graphDifferential f' x - graphDifferential f' y‖ := by
      rw [map_sub]

/- The preceding estimate has a converse with the same explicit distortion factor.  It uses only
the base projection of the graph map and the scalar approximation remainder, so it is a genuine
local bi-Lipschitz comparison with the frozen tangent image; it still does not identify either
side with a Hausdorff area measure. -/
theorem dist_graphDifferential_le_one_add_approximation_mul_dist_graphMap
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f f' s c) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    dist (graphDifferential f' x) (graphDifferential f' y) ≤
      (c + 1 : ℝ) * dist (graphMap f x) (graphMap f y) := by
  have happrox := approximatesLinearOn_graphMap_of_approximatesLinearOn hf x hx y hy
  have hbase : ‖x - y‖ ≤ ‖graphMap f x - graphMap f y‖ := by
    have h := norm_graphBaseProjection_le (graphMap f x - graphMap f y)
    rw [← graphBaseProjectionCLM_apply, map_sub, graphBaseProjectionCLM_apply,
      graphBaseProjectionCLM_apply, graphBaseProjection_graphMap,
      graphBaseProjection_graphMap] at h
    exact h
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  have hsplit : graphDifferential f' (x - y) =
      (graphMap f x - graphMap f y) -
        (graphMap f x - graphMap f y - graphDifferential f' (x - y)) := by
    abel
  rw [hsplit]
  calc
    ‖graphMap f x - graphMap f y -
        (graphMap f x - graphMap f y - graphDifferential f' (x - y))‖ ≤
        ‖graphMap f x - graphMap f y‖ +
          ‖graphMap f x - graphMap f y - graphDifferential f' (x - y)‖ :=
      norm_sub_le _ _
    _ ≤ ‖graphMap f x - graphMap f y‖ + (c : ℝ) * ‖x - y‖ := by
      gcongr
    _ ≤ ‖graphMap f x - graphMap f y‖ + (c : ℝ) *
        ‖graphMap f x - graphMap f y‖ := by
      gcongr
    _ = (c + 1 : ℝ) * ‖graphMap f x - graphMap f y‖ := by ring

/-- The graph map factors through the base projection on the frozen tangent image.  The preceding
distortion estimate makes this factor `(1+c)`-Lipschitz there; this is the map-level form needed
to turn the local metric comparison into a Hausdorff-measure bound. -/
theorem lipschitzOnWith_graphMap_of_approximatesLinearOn_on_graphDifferential_image
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f f' s c) :
    LipschitzOnWith (c + 1)
      (fun z ↦ graphMap f (graphBaseProjection z)) (graphDifferential f' '' s) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  simpa [graphBaseProjection_graphDifferential, NNReal.coe_add] using
    dist_graphMap_le_one_add_approximation_mul_dist_graphDifferential hf hx hy

/-- On the frozen tangent image, the projected graph map has exactly the expected image. -/
theorem image_graphMap_baseProjection_graphDifferential
    (f : E → ℝ) (f' : E →L[ℝ] ℝ) (s : Set E) :
    (fun z ↦ graphMap f (graphBaseProjection z)) '' (graphDifferential f' '' s) =
      graphMap f '' s := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    change graphMap f x = graphMap f (graphBaseProjection (graphDifferential f' x))
    rw [graphBaseProjection_graphDifferential]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨graphDifferential f' x, ⟨x, hx, rfl⟩, ?_⟩
    change graphMap f (graphBaseProjection (graphDifferential f' x)) = graphMap f x
    rw [graphBaseProjection_graphDifferential]

/-- The local upper distortion estimate yields the corresponding Hausdorff-measure comparison on
every set carrying the scalar tangent approximation.  This remains a coarse comparison: the
sharp nonlinear density and the equality with graph area are still not asserted. -/
theorem hausdorffMeasure_graphMap_image_le_of_approximatesLinearOn
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E} {c : ℝ≥0} {d : ℝ}
    (hf : ApproximatesLinearOn f f' s c) (hd : 0 ≤ d) :
    μH[d] (graphMap f '' s) ≤
      (↑(c + 1) : ENNReal) ^ d * μH[d] (graphDifferential f' '' s) := by
  rw [← image_graphMap_baseProjection_graphDifferential f f' s]
  exact (lipschitzOnWith_graphMap_of_approximatesLinearOn_on_graphDifferential_image hf).hausdorffMeasure_image_le hd

/- The preceding coarse comparison can consume the exact Hausdorff measure of the frozen tangent
   image.  This exposes the pointwise `normDet` factor on an approximation patch, but is still an
   inequality and not the nonlinear codimension-one area formula. -/
theorem hausdorffMeasure_graphMap_image_le_of_approximatesLinearOn_normDet
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f f' s c) :
    μH[(Module.finrank ℝ E : ℝ)] (graphMap f '' s) ≤
      (↑(c + 1) : ENNReal) ^ (Module.finrank ℝ E : ℝ) *
          ENNReal.ofReal (graphDifferential f').normDet *
            μH[(Module.finrank ℝ E : ℝ)] s := by
  have himage : graphDifferential f' '' s =
      ((graphDifferential f').toLinearMap : E → _) '' s := by
    ext y
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, rfl⟩
  calc
    μH[(Module.finrank ℝ E : ℝ)] (graphMap f '' s) ≤
        (↑(c + 1) : ENNReal) ^ (Module.finrank ℝ E : ℝ) *
          μH[(Module.finrank ℝ E : ℝ)] (graphDifferential f' '' s) := by
      exact hausdorffMeasure_graphMap_image_le_of_approximatesLinearOn hf
        (Nat.cast_nonneg _)
    _ = (↑(c + 1) : ENNReal) ^ (Module.finrank ℝ E : ℝ) *
          (ENNReal.ofReal (graphDifferential f').normDet *
            μH[(Module.finrank ℝ E : ℝ)] s) := by
      rw [himage, (graphDifferential f').toLinearMap.hausdorffMeasure_image]
    _ = (↑(c + 1) : ENNReal) ^ (Module.finrank ℝ E : ℝ) *
          ENNReal.ofReal (graphDifferential f').normDet *
            μH[(Module.finrank ℝ E : ℝ)] s := by ring

/-- The frozen tangent map factors through the base projection on the nonlinear graph image.  The
converse distortion estimate makes this factor `(1+c)`-Lipschitz there. -/
theorem lipschitzOnWith_graphDifferential_of_approximatesLinearOn_on_graphMap_image
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f f' s c) :
    LipschitzOnWith (c + 1)
      (fun z ↦ graphDifferential f' (graphBaseProjection z)) (graphMap f '' s) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  simpa [graphBaseProjection_graphMap, NNReal.coe_add] using
    dist_graphDifferential_le_one_add_approximation_mul_dist_graphMap hf hx hy

/-- On the nonlinear graph image, the projected frozen tangent map has exactly the tangent image
as its image. -/
theorem image_graphDifferential_baseProjection_graphMap
    (f : E → ℝ) (f' : E →L[ℝ] ℝ) (s : Set E) :
    (fun z ↦ graphDifferential f' (graphBaseProjection z)) '' (graphMap f '' s) =
      graphDifferential f' '' s := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    change graphDifferential f' (graphBaseProjection (graphMap f x)) = graphDifferential f' x
    rw [graphBaseProjection_graphMap]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨graphMap f x, ⟨x, hx, rfl⟩, ?_⟩
    change graphDifferential f' (graphBaseProjection (graphMap f x)) = graphDifferential f' x
    rw [graphBaseProjection_graphMap]

/-- The converse local distortion estimate yields the reverse Hausdorff-measure comparison.  Along
with the preceding upper bound this is a genuine two-sided coarse comparison of the nonlinear
graph image with its frozen tangent image; it is not the sharp nonlinear area formula. -/
theorem hausdorffMeasure_graphDifferential_image_le_of_approximatesLinearOn
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E} {c : ℝ≥0} {d : ℝ}
    (hf : ApproximatesLinearOn f f' s c) (hd : 0 ≤ d) :
    μH[d] (graphDifferential f' '' s) ≤
      (↑(c + 1) : ENNReal) ^ d * μH[d] (graphMap f '' s) := by
  rw [← image_graphDifferential_baseProjection_graphMap f f' s]
  exact (lipschitzOnWith_graphDifferential_of_approximatesLinearOn_on_graphMap_image hf).hausdorffMeasure_image_le hd

/- The reverse comparison likewise exposes the exact frozen tangent `normDet` factor.  It is a
   lower coarse bound for the nonlinear graph image, not the variable-density area formula. -/
theorem hausdorffMeasure_graphDifferential_image_le_of_approximatesLinearOn_normDet
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f f' s c) :
    ENNReal.ofReal (graphDifferential f').normDet *
        μH[(Module.finrank ℝ E : ℝ)] s ≤
      (↑(c + 1) : ENNReal) ^ (Module.finrank ℝ E : ℝ) *
        μH[(Module.finrank ℝ E : ℝ)] (graphMap f '' s) := by
  have himage : graphDifferential f' '' s =
      ((graphDifferential f').toLinearMap : E → _) '' s := by
    ext y
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, rfl⟩
  calc
    ENNReal.ofReal (graphDifferential f').normDet *
          μH[(Module.finrank ℝ E : ℝ)] s =
        μH[(Module.finrank ℝ E : ℝ)] (graphDifferential f' '' s) := by
      rw [himage, (graphDifferential f').toLinearMap.hausdorffMeasure_image]
    _ ≤ (↑(c + 1) : ENNReal) ^ (Module.finrank ℝ E : ℝ) *
          μH[(Module.finrank ℝ E : ℝ)] (graphMap f '' s) := by
      exact hausdorffMeasure_graphDifferential_image_le_of_approximatesLinearOn hf
        (Nat.cast_nonneg _)

/-- The two local Hausdorff comparisons can be consumed together as a two-sided frozen-density
squeeze.  The exact factor is the norm determinant of the supplied linearization, while the
distortion is `(1 + c)^d`; this is still only a coarse approximation statement and not the
nonlinear graph area formula. -/
theorem hausdorffMeasure_graphMap_image_between_of_approximatesLinearOn_normDet
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f f' s c) :
    ENNReal.ofReal (graphDifferential f').normDet *
        μH[(Module.finrank ℝ E : ℝ)] s ≤
      (↑(c + 1) : ENNReal) ^ (Module.finrank ℝ E : ℝ) *
        μH[(Module.finrank ℝ E : ℝ)] (graphMap f '' s) ∧
      μH[(Module.finrank ℝ E : ℝ)] (graphMap f '' s) ≤
        (↑(c + 1) : ENNReal) ^ (Module.finrank ℝ E : ℝ) *
          ENNReal.ofReal (graphDifferential f').normDet *
            μH[(Module.finrank ℝ E : ℝ)] s := by
  exact ⟨hausdorffMeasure_graphDifferential_image_le_of_approximatesLinearOn_normDet hf,
    hausdorffMeasure_graphMap_image_le_of_approximatesLinearOn_normDet hf⟩

/-- With zero linearization error, the two coarse Hausdorff bounds collapse to an exact equality.
This is the measure-level affine-limit endpoint of the local comparison; it is still a statement
about a supplied tangent approximation on a set and is not the general nonlinear area formula. -/
theorem hausdorffMeasure_graphMap_image_eq_of_approximatesLinearOn_zero
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E}
    (hf : ApproximatesLinearOn f f' s 0) {d : ℝ} (hd : 0 ≤ d) :
    μH[d] (graphMap f '' s) = μH[d] (graphDifferential f' '' s) := by
  apply le_antisymm
  · simpa using hausdorffMeasure_graphMap_image_le_of_approximatesLinearOn hf hd
  · simpa using hausdorffMeasure_graphDifferential_image_le_of_approximatesLinearOn hf hd

/- An order-closed squeeze engine for the countable tangent-partition route.  It isolates exactly
the two convergence premises still needed for a nonlinear area formula: the frozen tangent-density
sums must converge to a source integral, and the common distortion factors must converge to one. -/
theorem ennreal_eq_of_tendsto_mul_bounds
    {S c : ℕ → ENNReal} {M I : ENNReal}
    (hS : Tendsto S atTop (𝓝 I)) (hc : Tendsto c atTop (𝓝 1))
    (hupper : ∀ n, M ≤ c n * S n)
    (hlower : ∀ n, S n ≤ c n * M) :
    M = I := by
  have hprod : Tendsto (fun n ↦ c n * S n) atTop (𝓝 I) := by
    simpa using ENNReal.Tendsto.mul hc (Or.inl one_ne_zero) hS (Or.inr ENNReal.one_ne_top)
  have hM : M ≤ I := by
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hprod
      (Eventually.of_forall hupper)
  have hprodM : Tendsto (fun n ↦ c n * M) atTop (𝓝 M) := by
    simpa using ENNReal.Tendsto.mul hc (Or.inl one_ne_zero)
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ M) atTop (𝓝 M))
      (Or.inr ENNReal.one_ne_top)
  have hI : I ≤ M := by
    exact le_of_tendsto_of_tendsto hS hprodM (Eventually.of_forall hlower)
  exact le_antisymm hM hI

/-- Mathlib's differentiability partition theorem supplies the countable measurable pieces on
which an actual graph map is approximated by its genuine tangent maps.  This is the covering
input to a future codimension-one area proof; it is not that area formula itself and does not
identify the resulting image measure with Hausdorff or induced graph area. -/
theorem exists_partition_approximatesLinearOn_graphMap_of_differentiable
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (WithLp 2 (ℝ × ℝ))} (hf : Differentiable ℝ f)
    {r : (WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) → ℝ≥0}
    (hr : ∀ A, r A ≠ 0) :
    ∃ (t : ℕ → Set (WithLp 2 (ℝ × ℝ)))
      (A : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)),
      Pairwise (Disjoint on t) ∧
        (∀ n, MeasurableSet (t n)) ∧
          (s ⊆ ⋃ n, t n) ∧
            (∀ n, ApproximatesLinearOn (graphMap f) (A n) (s ∩ t n) (r (A n))) ∧
              (s.Nonempty → ∀ n, ∃ y ∈ s, A n = graphDifferential (fderiv ℝ f y)) := by
  apply exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
    (f := graphMap f) (s := s)
    (f' := fun x ↦ graphDifferential (fderiv ℝ f x)) (r := r)
  · intro x hx
    exact (hasFDerivAt_graphMap (hf x).hasFDerivAt).hasFDerivWithinAt
  · exact hr

/- A uniform-precision specialization is the form consumed by an eventual tangent-limit
   argument: every measurable piece has the same prescribed positive error.  It is still only
   the covering input; no Hausdorff-area limit is inferred from it. -/
theorem exists_partition_approximatesLinearOn_graphMap_of_differentiable_uniform
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (WithLp 2 (ℝ × ℝ))} (hf : Differentiable ℝ f)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (t : ℕ → Set (WithLp 2 (ℝ × ℝ)))
      (A : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)),
      Pairwise (Disjoint on t) ∧
        (∀ n, MeasurableSet (t n)) ∧
          (s ⊆ ⋃ n, t n) ∧
            (∀ n, ApproximatesLinearOn (graphMap f) (A n) (s ∩ t n) ε) ∧
              (s.Nonempty → ∀ n, ∃ y ∈ s, A n = graphDifferential (fderiv ℝ f y)) := by
  simpa only [Function.const_apply] using
      (exists_partition_approximatesLinearOn_graphMap_of_differentiable
      (f := f) (s := s) (r := fun _ ↦ ε) hf (fun _ ↦ hε.ne'))

/-- The same uniform measurable partition theorem applied to the scalar height itself.  The
   resulting genuine `fderiv` maps are the scalar inputs consumed by the countable Hausdorff
   bounds below; no graph-area identity is included in this covering statement. -/
theorem exists_partition_approximatesLinearOn_scalar_of_differentiable_uniform
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (WithLp 2 (ℝ × ℝ))}
    {ε : ℝ≥0} (hf : Differentiable ℝ f) (hε : 0 < ε) :
    ∃ (t : ℕ → Set (WithLp 2 (ℝ × ℝ)))
      (f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ),
      Pairwise (Disjoint on t) ∧
        (∀ n, MeasurableSet (t n)) ∧
          (s ⊆ ⋃ n, t n) ∧
            (∀ n, ApproximatesLinearOn f (f' n) (s ∩ t n) ε) ∧
              (s.Nonempty → ∀ n, ∃ y ∈ s, f' n = fderiv ℝ f y) := by
  apply exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
    (f := f) (s := s) (f' := fun x ↦ fderiv ℝ f x) (r := fun _ ↦ ε)
  · intro x hx
    exact (hf x).hasFDerivAt.hasFDerivWithinAt
  · intro A
    exact hε.ne'

/- A countable approximation cover can now be consumed at the level of an honest upper measure
   estimate.  This is deliberately one-sided: it does not sum tangent densities as a lower bound,
   and it does not identify graph Hausdorff measure with induced area. -/
theorem hausdorffMeasure_graphMap_image_le_of_countable_approximatesLinearOn_normDet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (WithLp 2 (ℝ × ℝ))}
    {t : ℕ → Set (WithLp 2 (ℝ × ℝ))}
    {f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ} {c : ℝ≥0}
    (hcover : s ⊆ ⋃ n, t n)
    (happrox : ∀ n, ApproximatesLinearOn f (f' n) (s ∩ t n) c) :
    μH[2] (graphMap f '' s) ≤
      ∑' n, (↑(c + 1) : ENNReal) ^ (2 : ℝ) *
        ENNReal.ofReal (graphDifferential (f' n)).normDet *
          μH[2] (s ∩ t n) := by
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    calc
      Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = Module.finrank ℝ (ℝ × ℝ) :=
        (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq
      _ = 2 := by
        rw [Module.finrank_prod]
        norm_num
  have himage_subset : graphMap f '' s ⊆ ⋃ n, graphMap f '' (s ∩ t n) := by
    rintro z ⟨x, hxs, rfl⟩
    rcases Set.mem_iUnion.mp (hcover hxs) with ⟨n, hxn⟩
    exact Set.mem_iUnion.mpr ⟨n, ⟨x, ⟨hxs, hxn⟩, rfl⟩⟩
  calc
    μH[2] (graphMap f '' s) ≤ μH[2] (⋃ n, graphMap f '' (s ∩ t n)) :=
      measure_mono himage_subset
    _ ≤ ∑' n, μH[2] (graphMap f '' (s ∩ t n)) := measure_iUnion_le _
    _ ≤ ∑' n, (↑(c + 1) : ENNReal) ^ (2 : ℝ) *
        ENNReal.ofReal (graphDifferential (f' n)).normDet * μH[2] (s ∩ t n) := by
      refine ENNReal.tsum_le_tsum ?_
      intro n
      simpa [hdim] using
        (hausdorffMeasure_graphMap_image_le_of_approximatesLinearOn_normDet
            (E := WithLp 2 (ℝ × ℝ)) (f := f) (f' := f' n) (s := s ∩ t n) (c := c)
            (happrox n))

/- Under an explicitly measurable disjoint cover, the reverse local comparisons can also be
   summed.  The varying tangent densities stay inside the source-side `tsum`; this is not an
   integral formula and the common distortion factor is not silently cancelled. -/
theorem tsum_normDet_mul_hausdorffMeasure_le_of_countable_approximatesLinearOn_normDet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (WithLp 2 (ℝ × ℝ))}
    {t : ℕ → Set (WithLp 2 (ℝ × ℝ))}
    {f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ} {c : ℝ≥0}
    (hf : Continuous f) (hs : MeasurableSet s)
    (hcover : s ⊆ ⋃ n, t n)
    (hdisj : Pairwise (Disjoint on t))
    (hmeas : ∀ n, MeasurableSet (t n))
    (happrox : ∀ n, ApproximatesLinearOn f (f' n) (s ∩ t n) c) :
    ∑' n, ENNReal.ofReal (graphDifferential (f' n)).normDet * μH[2] (s ∩ t n) ≤
      (↑(c + 1) : ENNReal) ^ (2 : ℝ) * μH[2] (graphMap f '' s) := by
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    calc
      Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = Module.finrank ℝ (ℝ × ℝ) :=
        (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq
      _ = 2 := by
        rw [Module.finrank_prod]
        norm_num
  have hsource_union : (⋃ n, s ∩ t n) = s := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
      exact hxn.1
    · intro x hxs
      rcases Set.mem_iUnion.mp (hcover hxs) with ⟨n, hxn⟩
      exact Set.mem_iUnion.mpr ⟨n, ⟨hxs, hxn⟩⟩
  have himage_union : graphMap f '' s = ⋃ n, graphMap f '' (s ∩ t n) := by
    calc
      graphMap f '' s = graphMap f '' (⋃ n, s ∩ t n) := congrArg (fun u ↦ graphMap f '' u) hsource_union.symm
      _ = ⋃ n, graphMap f '' (s ∩ t n) := Set.image_iUnion
  have hdisj_image : Pairwise (Disjoint on fun n ↦ graphMap f '' (s ∩ t n)) := by
    intro i j hij
    change Disjoint (graphMap f '' (s ∩ t i)) (graphMap f '' (s ∩ t j))
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hzi with ⟨x, hxi, rfl⟩
    rcases hzj with ⟨y, hyj, hxy⟩
    have hyx : y = x := graphMap_injective f hxy
    exact (Set.disjoint_left.1 (hdisj hij)) hxi.2 (hyx ▸ hyj.2)
  have hmeas_image : ∀ n, MeasurableSet (graphMap f '' (s ∩ t n)) := fun n ↦
    (measurableEmbedding_graphMap hf).measurableSet_image' (hs.inter (hmeas n))
  have hlocal (n : ℕ) :
      ENNReal.ofReal (graphDifferential (f' n)).normDet * μH[2] (s ∩ t n) ≤
        (↑(c + 1) : ENNReal) ^ (2 : ℝ) *
          μH[2] (graphMap f '' (s ∩ t n)) := by
    simpa [hdim] using
      (hausdorffMeasure_graphDifferential_image_le_of_approximatesLinearOn_normDet
        (E := WithLp 2 (ℝ × ℝ)) (f := f) (f' := f' n) (s := s ∩ t n) (c := c)
          (happrox n))
  calc
    ∑' n, ENNReal.ofReal (graphDifferential (f' n)).normDet * μH[2] (s ∩ t n) ≤
        ∑' n, (↑(c + 1) : ENNReal) ^ (2 : ℝ) *
          μH[2] (graphMap f '' (s ∩ t n)) :=
      ENNReal.tsum_le_tsum (fun n ↦ hlocal n)
    _ = (↑(c + 1) : ENNReal) ^ (2 : ℝ) *
        ∑' n, μH[2] (graphMap f '' (s ∩ t n)) := by
      rw [ENNReal.tsum_mul_left]
    _ = (↑(c + 1) : ENNReal) ^ (2 : ℝ) *
        μH[2] (⋃ n, graphMap f '' (s ∩ t n)) := by
      rw [measure_iUnion hdisj_image hmeas_image]
    _ = (↑(c + 1) : ENNReal) ^ (2 : ℝ) * μH[2] (graphMap f '' s) := by
      rw [himage_union]

/-- A genuine differentiable scalar graph supplies the uniform scalar partition consumed by both
   countable coarse bounds.  This is the strongest current aggregate result: it remains a pair of
   distortion inequalities and deliberately does not infer a nonlinear area formula. -/
theorem exists_countable_graphMap_coarse_density_bounds_of_differentiable
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (WithLp 2 (ℝ × ℝ))}
    {ε : ℝ≥0} (hf : Differentiable ℝ f) (hs : MeasurableSet s) (hε : 0 < ε) :
    ∃ (t : ℕ → Set (WithLp 2 (ℝ × ℝ)))
      (f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ),
      Pairwise (Disjoint on t) ∧
        (∀ n, MeasurableSet (t n)) ∧
          (s ⊆ ⋃ n, t n) ∧
            (∀ n, ApproximatesLinearOn f (f' n) (s ∩ t n) ε) ∧
              μH[2] (graphMap f '' s) ≤
                ∑' n, (↑(ε + 1) : ENNReal) ^ (2 : ℝ) *
                  ENNReal.ofReal (graphDifferential (f' n)).normDet *
                    μH[2] (s ∩ t n) ∧
              (∑' n, ENNReal.ofReal (graphDifferential (f' n)).normDet *
                  μH[2] (s ∩ t n)) ≤
                (↑(ε + 1) : ENNReal) ^ (2 : ℝ) * μH[2] (graphMap f '' s) := by
  rcases exists_partition_approximatesLinearOn_scalar_of_differentiable_uniform
      (f := f) (s := s) hf hε with ⟨t, f', hdisj, hmeas, hcover, happrox, _⟩
  refine ⟨t, f', hdisj, hmeas, hcover, happrox, ?_, ?_⟩
  · exact hausdorffMeasure_graphMap_image_le_of_countable_approximatesLinearOn_normDet hcover happrox
  · exact tsum_normDet_mul_hausdorffMeasure_le_of_countable_approximatesLinearOn_normDet
      hf.continuous hs hcover hdisj hmeas happrox

/-- The pointwise normal-coordinate linearization of a Euclidean graph.  It sends a tangent
vector and a transverse scalar to their graph-tangent and unit-normal components.  This is the
linear map which a future tubular normal-offset parametrization must realize at its zero section;
it does not itself assert that such a parametrization is locally invertible or measure-preserving. -/
def graphTangentNormalLinearMap [CompleteSpace E] (f' : E →L[ℝ] ℝ) : E × ℝ →L[ℝ]
    WithLp 2 (E × ℝ) :=
  (graphDifferential f').comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight (graphUnitNormal f')

/-- The pointwise normal-coordinate linearization has the expected explicit formula. -/
theorem graphTangentNormalLinearMap_apply [CompleteSpace E] (f' : E →L[ℝ] ℝ) (v : E × ℝ) :
    graphTangentNormalLinearMap f' v =
      graphDifferential f' v.1 + v.2 • graphUnitNormal f' := by
  simp [graphTangentNormalLinearMap]

/-- Tangent and unit-normal coordinates are independent at every Euclidean graph point.  This
is the exact pointwise full-rank prerequisite for a future inverse-function/tubular argument;
it neither supplies that argument nor a nonlinear graph area formula. -/
theorem graphTangentNormalLinearMap_injective [CompleteSpace E] (f' : E →L[ℝ] ℝ) :
    Function.Injective (graphTangentNormalLinearMap f') := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hnormal : v.2 = 0 := by
    have hinner := congrArg (fun z ↦ ⟪graphUnitNormal f', z⟫_ℝ) hv
    rw [graphTangentNormalLinearMap_apply, inner_add_right,
      inner_graphUnitNormal_graphDifferential, real_inner_smul_right] at hinner
    have hunit : ⟪graphUnitNormal f', graphUnitNormal f'⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_graphUnitNormal]
      norm_num
    rw [hunit] at hinner
    simpa using hinner
  have htangent : graphDifferential f' v.1 = 0 := by
    simpa [graphTangentNormalLinearMap_apply, hnormal] using hv
  have hbase : v.1 = 0 := by
    apply graphDifferential_injective f'
    simpa using htangent
  exact Prod.ext hbase hnormal

/-- In finite dimension, the full-rank tangent-plus-normal linearization is also onto the whole
ambient Euclidean space.  This is still strictly pointwise linear algebra: it is not an
inverse-function theorem for a nonlinear normal offset and has no area-formula consequence. -/
theorem graphTangentNormalLinearMap_surjective [CompleteSpace E] [FiniteDimensional ℝ E]
    (f' : E →L[ℝ] ℝ) : Function.Surjective (graphTangentNormalLinearMap f') := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (graphTangentNormalLinearMap_injective f')
  exact (WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq.symm

/-- The explicit coordinate extractor for the tangent-plus-normal linearization.  It removes the
unit-normal component and applies the graph base projection to the remaining tangent component.
This is a pointwise inverse formula for the linearization only, not a tubular coordinate map. -/
def graphTangentNormalLinearMapLeftInverse [CompleteSpace E] (f' : E →L[ℝ] ℝ) :
    WithLp 2 (E × ℝ) → E × ℝ :=
  fun z ↦ (graphBaseProjection
    (z - ⟪graphUnitNormal f', z⟫_ℝ • graphUnitNormal f'),
    ⟪graphUnitNormal f', z⟫_ℝ)

/-- The explicit tangent-plus-normal coordinate extractor is a left inverse to the graph
linearization.  This is the pointwise inverse identity needed before any nonlinear
inverse-function argument; it makes no local-chart or area-formula claim. -/
theorem graphTangentNormalLinearMapLeftInverse_leftInverse [CompleteSpace E]
    (f' : E →L[ℝ] ℝ) : Function.LeftInverse (graphTangentNormalLinearMapLeftInverse f')
      (graphTangentNormalLinearMap f') := by
  intro v
  have hunit : ⟪graphUnitNormal f', graphUnitNormal f'⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_graphUnitNormal]
    norm_num
  have hcoeff : ⟪graphUnitNormal f', graphTangentNormalLinearMap f' v⟫_ℝ = v.2 := by
    rw [graphTangentNormalLinearMap_apply, inner_add_right,
      inner_graphUnitNormal_graphDifferential, real_inner_smul_right, hunit]
    ring
  apply Prod.ext
  · change graphBaseProjection
      (graphTangentNormalLinearMap f' v -
        ⟪graphUnitNormal f', graphTangentNormalLinearMap f' v⟫_ℝ • graphUnitNormal f') = v.1
    rw [hcoeff, graphTangentNormalLinearMap_apply, add_sub_cancel_right]
    exact graphBaseProjection_graphDifferential f' v.1
  · exact hcoeff

/-- A graph of a linear height is exactly its constant graph differential as a map. -/
theorem graphMap_linear_eq_graphDifferential (f' : E →L[ℝ] ℝ) :
    graphMap (fun x ↦ f' x) = graphDifferential f' := by
  ext x
  rfl

/-- The affine graph parametrization with a constant vertical offset.  The offset is kept
explicit so the following calibration applies to an affine graph, not only to a linear graph
through the origin. -/
def graphMapAffine (f' : E →L[ℝ] ℝ) (b : ℝ) : E → WithLp 2 (E × ℝ) :=
  fun x => (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm (x, f' x + b)

/-- The ambient translation vector corresponding to the constant affine offset. -/
def graphAffineTranslation (b : ℝ) : WithLp 2 (E × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm (0, b)

/-- An affine graph is the translate of its linear tangent graph by its constant vertical offset. -/
theorem graphMapAffine_eq_translation_add_graphDifferential
    (f' : E →L[ℝ] ℝ) (b : ℝ) :
    graphMapAffine f' b =
      fun x ↦ graphAffineTranslation b + graphDifferential f' x := by
  ext x
  change (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm (x, f' x + b) =
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm (0, b) +
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm (x, f' x)
  rw [← (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.map_add]
  congr 1
  ext <;> simp [add_comm]

/-- The affine graph calibration for arbitrary constant offsets.  Translation preserves the
Euclidean Hausdorff measure, so Mathlib's fixed-linear `normDet` theorem extends exactly to an
affine graph.  This is still only an affine calibration and is not the nonlinear C¹ area formula
needed by the regular-end argument. -/
theorem euclideanHausdorffMeasure_graphMapAffine_image_eq_normDet_mul_volume
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f' : E →L[ℝ] ℝ) (b : ℝ) (s : Set E) :
    μHE[Module.finrank ℝ E] (graphMapAffine f' b '' s) =
      ENNReal.ofReal (graphDifferential f').normDet * volume s := by
  rw [graphMapAffine_eq_translation_add_graphDifferential]
  rw [← Set.image_image]
  calc
    μHE[Module.finrank ℝ E]
        ((fun z ↦ graphAffineTranslation b + z) '' (graphDifferential f' '' s)) =
        μHE[Module.finrank ℝ E] (graphDifferential f' '' s) := by
          have hd : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
          have htrans :=
            (isometry_vadd (M := WithLp 2 (E × ℝ)) (WithLp 2 (E × ℝ))
              (graphAffineTranslation b)).hausdorffMeasure_image
              (Or.inl hd) (graphDifferential f' '' s)
          rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.smul_apply]
          simpa only [NNReal.smul_def, ENNReal.smul_def, smul_eq_mul, vadd_eq_add] using congrArg
            (fun z : ENNReal ↦
              MeasureTheory.Measure.addHaarScalarFactor
                (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
                μH[Module.finrank ℝ E] * z) htrans
    _ = ENNReal.ofReal (graphDifferential f').normDet * volume s :=
      (graphDifferential f').euclideanHausdorffMeasure_image_eq_normDet_mul_volume s

/-- A finite compact piecewise-affine graph has the expected exact area sum.  This is the
finite-additivity test for the tangent-partition route: each piece is handled by the affine
calibration and graph injectivity makes the ambient images disjoint.  It is not an area formula
for a general C¹ graph, since no limiting argument from tangent approximations is asserted. -/
theorem euclideanHausdorffMeasure_graphMap_image_eq_sum_affine_piece_normDet_mul_volume
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {f : E → ℝ} (hf : Continuous f) (s : Set E)
    (t : Fin n → Set E) (f' : Fin n → E →L[ℝ] ℝ) (b : Fin n → ℝ)
    (ht : ∀ i, IsCompact (t i))
    (hdisj : Pairwise (Disjoint on t)) (hpartition : (⋃ i, t i) = s)
    (haffine : ∀ i x, x ∈ t i → f x = f' i x + b i) :
    μHE[Module.finrank ℝ E] (graphMap f '' s) =
      ∑ i, ENNReal.ofReal (graphDifferential (f' i)).normDet * volume (t i) := by
  have himage (i : Fin n) :
      graphMap f '' t i = graphMapAffine (f' i) (b i) '' t i := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      simp only [graphMap, graphMapAffine]
      rw [haffine i x hx]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      simp only [graphMap, graphMapAffine]
      rw [haffine i x hx]
  have hcompact : ∀ i, IsCompact (graphMap f '' t i) := fun i ↦
    (ht i).image (continuous_graphMap hf)
  have hmeas : ∀ i, MeasurableSet (graphMap f '' t i) := fun i ↦
    (hcompact i).measurableSet
  have hdisj_image : Pairwise (Disjoint on fun i ↦ graphMap f '' t i) := by
    intro i j hij
    change Disjoint (graphMap f '' t i) (graphMap f '' t j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hzi with ⟨x, hx, rfl⟩
    rcases hzj with ⟨y, hy, hxy⟩
    have hyx : y = x := graphMap_injective f hxy
    exact (Set.disjoint_left.1 (hdisj hij)) hx (hyx ▸ hy)
  calc
    μHE[Module.finrank ℝ E] (graphMap f '' s) =
        μHE[Module.finrank ℝ E] (⋃ i, graphMap f '' t i) := by
      rw [← hpartition, Set.image_iUnion]
    _ = ∑' i, μHE[Module.finrank ℝ E] (graphMap f '' t i) :=
      measure_iUnion hdisj_image hmeas
    _ = ∑ i, ENNReal.ofReal (graphDifferential (f' i)).normDet * volume (t i) := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro i hi
      rw [himage i]
      exact euclideanHausdorffMeasure_graphMapAffine_image_eq_normDet_mul_volume
        (f' i) (b i) (t i)

/-- A countable compact piecewise-affine graph has the corresponding exact Hausdorff-area sum.
This is the countable-additivity extension of the finite decomposition test above.  It remains a
piecewise-affine theorem: no limiting argument from tangent approximations and no area formula for
a general C¹ graph are asserted. -/
theorem euclideanHausdorffMeasure_graphMap_image_eq_tsum_affine_piece_normDet_mul_volume
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (s : Set E)
    (t : ℕ → Set E) (f' : ℕ → E →L[ℝ] ℝ) (b : ℕ → ℝ)
    (ht : ∀ i, IsCompact (t i))
    (hdisj : Pairwise (Disjoint on t)) (hpartition : (⋃ i, t i) = s)
    (haffine : ∀ i x, x ∈ t i → f x = f' i x + b i) :
    μHE[Module.finrank ℝ E] (graphMap f '' s) =
      ∑' i, ENNReal.ofReal (graphDifferential (f' i)).normDet * volume (t i) := by
  have himage (i : ℕ) :
      graphMap f '' t i = graphMapAffine (f' i) (b i) '' t i := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      simp only [graphMap, graphMapAffine]
      rw [haffine i x hx]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      simp only [graphMap, graphMapAffine]
      rw [haffine i x hx]
  have hcompact : ∀ i, IsCompact (graphMap f '' t i) := fun i ↦
    (ht i).image (continuous_graphMap hf)
  have hmeas : ∀ i, MeasurableSet (graphMap f '' t i) := fun i ↦
    (hcompact i).measurableSet
  have hdisj_image : Pairwise (Disjoint on fun i ↦ graphMap f '' t i) := by
    intro i j hij
    change Disjoint (graphMap f '' t i) (graphMap f '' t j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hzi with ⟨x, hx, rfl⟩
    rcases hzj with ⟨y, hy, hxy⟩
    have hyx : y = x := graphMap_injective f hxy
    exact (Set.disjoint_left.1 (hdisj hij)) hx (hyx ▸ hy)
  calc
    μHE[Module.finrank ℝ E] (graphMap f '' s) =
        μHE[Module.finrank ℝ E] (⋃ i, graphMap f '' t i) := by
      rw [← hpartition, Set.image_iUnion]
    _ = ∑' i, μHE[Module.finrank ℝ E] (graphMap f '' t i) :=
      measure_iUnion hdisj_image hmeas
    _ = ∑' i, ENNReal.ofReal (graphDifferential (f' i)).normDet * volume (t i) := by
      apply tsum_congr
      intro i
      rw [himage i]
      exact euclideanHausdorffMeasure_graphMapAffine_image_eq_normDet_mul_volume
        (f' i) (b i) (t i)

/-- The same countable piecewise-affine identity needs only measurability of the source pieces.
The closed graph embedding makes their ambient images measurable; compactness is therefore not a
mathematical requirement for this measure-level decomposition.  The result remains piecewise
affine and does not assert the nonlinear C¹ area formula. -/
theorem euclideanHausdorffMeasure_graphMap_image_eq_tsum_affine_piece_normDet_mul_volume_of_measurable
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (s : Set E)
    (t : ℕ → Set E) (f' : ℕ → E →L[ℝ] ℝ) (b : ℕ → ℝ)
    (hmeas : ∀ i, MeasurableSet (t i))
    (hdisj : Pairwise (Disjoint on t)) (hpartition : (⋃ i, t i) = s)
    (haffine : ∀ i x, x ∈ t i → f x = f' i x + b i) :
    μHE[Module.finrank ℝ E] (graphMap f '' s) =
      ∑' i, ENNReal.ofReal (graphDifferential (f' i)).normDet * volume (t i) := by
  have himage (i : ℕ) :
      graphMap f '' t i = graphMapAffine (f' i) (b i) '' t i := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      simp only [graphMap, graphMapAffine]
      rw [haffine i x hx]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      simp only [graphMap, graphMapAffine]
      rw [haffine i x hx]
  have hmeas_image : ∀ i, MeasurableSet (graphMap f '' t i) := fun i ↦
    (measurableEmbedding_graphMap hf).measurableSet_image' (hmeas i)
  have hdisj_image : Pairwise (Disjoint on fun i ↦ graphMap f '' t i) := by
    intro i j hij
    change Disjoint (graphMap f '' t i) (graphMap f '' t j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hzi with ⟨x, hx, rfl⟩
    rcases hzj with ⟨y, hy, hxy⟩
    have hyx : y = x := graphMap_injective f hxy
    exact (Set.disjoint_left.1 (hdisj hij)) hx (hyx ▸ hy)
  calc
    μHE[Module.finrank ℝ E] (graphMap f '' s) =
        μHE[Module.finrank ℝ E] (⋃ i, graphMap f '' t i) := by
      rw [← hpartition, Set.image_iUnion]
    _ = ∑' i, μHE[Module.finrank ℝ E] (graphMap f '' t i) :=
      measure_iUnion hdisj_image hmeas_image
    _ = ∑' i, ENNReal.ofReal (graphDifferential (f' i)).normDet * volume (t i) := by
      apply tsum_congr
      intro i
      rw [himage i]
      exact euclideanHausdorffMeasure_graphMapAffine_image_eq_normDet_mul_volume
        (f' i) (b i) (t i)

/-- On one measurable affine piece, the actual graph parametrization has the exact measure-level
calibration inherited from the affine image.  The ambient restriction is included explicitly so
this can later be summed over tangent pieces; no limiting argument or nonlinear C¹ area formula
is used here. -/
theorem map_graphMap_normDet_smul_volume_restrict_eq_euclideanHausdorffMeasure_restrict_image_of_affine
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) {t : Set E} (f' : E →L[ℝ] ℝ) (b : ℝ)
    (haffine : ∀ x, x ∈ t → f x = f' x + b) :
    Measure.map (graphMap f)
        (ENNReal.ofReal (graphDifferential f').normDet • volume.restrict t) =
      μHE[Module.finrank ℝ E].restrict (graphMap f '' t) := by
  ext u hu
  have hpreimage : MeasurableSet ((graphMap f) ⁻¹' u) :=
    hu.preimage (continuous_graphMap hf).measurable
  have himage : graphMap f '' ((graphMap f ⁻¹' u) ∩ t) =
      graphMapAffine f' b '' ((graphMap f ⁻¹' u) ∩ t) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
      refine ⟨x, ⟨hx, hxt⟩, ?_⟩
      simp only [graphMap, graphMapAffine]
      rw [haffine x hxt]
    · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
      refine ⟨x, ⟨hx, hxt⟩, ?_⟩
      simp only [graphMap, graphMapAffine]
      rw [haffine x hxt]
  have hset : u ∩ graphMap f '' t =
      graphMap f '' ((graphMap f ⁻¹' u) ∩ t) :=
    (Set.image_preimage_inter (graphMap f) t u).symm
  rw [Measure.map_apply (continuous_graphMap hf).measurable hu,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hpreimage,
    Measure.restrict_apply hu, hset, himage]
  exact (euclideanHausdorffMeasure_graphMapAffine_image_eq_normDet_mul_volume
    f' b ((graphMap f ⁻¹' u) ∩ t)).symm

/-- Countable additivity lifts the preceding piece calibration to a measure identity.  The
family need not yet be a partition here; partition and disjointness are separate hypotheses in
the set-level area decomposition above.  Thus this is an exact piecewise-affine measure identity,
not the nonlinear C¹ area formula. -/
theorem map_graphMap_tsum_normDet_smul_volume_restrict_eq_tsum_euclideanHausdorffMeasure_restrict_image_of_affine
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f)
    (t : ℕ → Set E) (f' : ℕ → E →L[ℝ] ℝ) (b : ℕ → ℝ)
    (haffine : ∀ i x, x ∈ t i → f x = f' i x + b i) :
    Measure.map (graphMap f)
        (Measure.sum (fun i ↦
          ENNReal.ofReal (graphDifferential (f' i)).normDet • volume.restrict (t i))) =
      Measure.sum (fun i ↦ μHE[Module.finrank ℝ E].restrict (graphMap f '' t i)) := by
  rw [Measure.map_sum (continuous_graphMap hf).measurable.aemeasurable]
  apply Measure.sum_congr
  intro i
  simpa only [Measure.map_smul] using
    (map_graphMap_normDet_smul_volume_restrict_eq_euclideanHausdorffMeasure_restrict_image_of_affine
      hf (f' i) (b i) (haffine i))

/-- For a measurable disjoint affine partition, the preceding measure identity has the expected
whole-image form: the weighted source sum pushes forward to Hausdorff measure restricted to the
graph image of the union.  This is the exact piecewise-affine boundary case and still makes no
claim about a nonlinear C¹ area formula. -/
theorem map_graphMap_tsum_normDet_smul_volume_restrict_eq_euclideanHausdorffMeasure_restrict_image_of_affine_partition
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (s : Set E)
    (t : ℕ → Set E) (f' : ℕ → E →L[ℝ] ℝ) (b : ℕ → ℝ)
    (hmeas : ∀ i, MeasurableSet (t i))
    (hdisj : Pairwise (Disjoint on t)) (hpartition : (⋃ i, t i) = s)
    (haffine : ∀ i x, x ∈ t i → f x = f' i x + b i) :
    Measure.map (graphMap f)
        (Measure.sum (fun i ↦
          ENNReal.ofReal (graphDifferential (f' i)).normDet • volume.restrict (t i))) =
      μHE[Module.finrank ℝ E].restrict (graphMap f '' s) := by
  have hmeas_image : ∀ i, MeasurableSet (graphMap f '' t i) := fun i ↦
    (measurableEmbedding_graphMap hf).measurableSet_image' (hmeas i)
  have hdisj_image : Pairwise (Disjoint on fun i ↦ graphMap f '' t i) := by
    intro i j hij
    change Disjoint (graphMap f '' t i) (graphMap f '' t j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hzi with ⟨x, hx, rfl⟩
    rcases hzj with ⟨y, hy, hxy⟩
    have hyx : y = x := graphMap_injective f hxy
    exact (Set.disjoint_left.1 (hdisj hij)) hx (hyx ▸ hy)
  calc
    Measure.map (graphMap f)
        (Measure.sum (fun i ↦
          ENNReal.ofReal (graphDifferential (f' i)).normDet • volume.restrict (t i))) =
        Measure.sum (fun i ↦ μHE[Module.finrank ℝ E].restrict (graphMap f '' t i)) :=
      map_graphMap_tsum_normDet_smul_volume_restrict_eq_tsum_euclideanHausdorffMeasure_restrict_image_of_affine
        hf t f' b haffine
    _ = μHE[Module.finrank ℝ E].restrict (⋃ i, graphMap f '' t i) :=
      (Measure.restrict_iUnion hdisj_image hmeas_image).symm
    _ = μHE[Module.finrank ℝ E].restrict (graphMap f '' s) := by
      rw [← hpartition, Set.image_iUnion]

/-- The codimension-one graph area formula is available in the genuinely affine case: the
Euclidean Hausdorff measure of a linear graph image is its source Lebesgue measure multiplied by
the exact tangent `normDet`.  This consumes Mathlib's linear theorem only; it is not a nonlinear
`C¹` graph area formula and does not identify any regular end's induced measure. -/
theorem euclideanHausdorffMeasure_graphMap_linear_image_eq_normDet_mul_volume
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f' : E →L[ℝ] ℝ) (s : Set E) :
    μHE[Module.finrank ℝ E] (graphMap (fun x ↦ f' x) '' s) =
      ENNReal.ofReal (graphDifferential f').normDet * volume s := by
  rw [graphMap_linear_eq_graphDifferential]
  exact
    (graphDifferential f').euclideanHausdorffMeasure_image_eq_normDet_mul_volume s

/-- In the affine graph case, the exact area formula is an equality of measures: pushing forward
source volume scaled by the constant tangent `normDet` gives Euclidean Hausdorff measure restricted
to the linear graph range.  This is the measure-level calibration for the missing nonlinear
formula; it applies only to the fixed linear differential and says nothing about a `C¹` graph. -/
theorem map_normDet_smul_volume_graphDifferential_eq_euclideanHausdorffMeasure_restrict_range
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f' : E →L[ℝ] ℝ) :
    Measure.map (graphDifferential f')
        (ENNReal.ofReal (graphDifferential f').normDet • volume) =
      μHE[Module.finrank ℝ E].restrict (Set.range (graphDifferential f')) := by
  ext s hs
  rw [Measure.map_apply (graphDifferential f').measurable hs, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hs,
    ← (graphDifferential f').euclideanHausdorffMeasure_image_eq_normDet_mul_volume
      ((graphDifferential f') ⁻¹' s)]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, ⟨y, rfl⟩⟩
  · rintro ⟨hx, y, hy⟩
    refine ⟨y, ?_, hy⟩
    change (graphDifferential f') y ∈ s
    rwa [hy]

/-- Every iterated Fréchet derivative of the actual graph parametrization is obtained by applying
the ambient product linear equivalence to the corresponding derivative of `(id,f)`.  This is the
first exact C²-geometry reduction: it introduces no curvature or second-fundamental-form model
and makes no regularity assertion about `f`. -/
theorem iteratedFDeriv_graphMap (f : E → ℝ) (x : E) (i : ℕ) :
    iteratedFDeriv ℝ i (graphMap f) x =
      ContinuousLinearMap.compContinuousMultilinearMap
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap)
        (iteratedFDeriv ℝ i (fun y : E ↦ (y, f y)) x) := by
  change iteratedFDeriv ℝ i
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm ∘ (fun y : E ↦ (y, f y))) x = _
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.iteratedFDeriv_comp_left
    (f := fun y : E ↦ (y, f y)) (x := x) (i := i)

/-- The second iterated derivative of the identity map vanishes. -/
theorem iteratedFDeriv_two_id_zero (x : E) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ y) x = 0 := by
  ext m
  rw [iteratedFDeriv_two_apply]
  change ((fderiv ℝ (fderiv ℝ id) x) (m 0)) (m 1) = 0
  have hfd : fderiv ℝ id = fun _ : E ↦ ContinuousLinearMap.id ℝ E :=
    fderiv_eq fun y ↦ hasFDerivAt_id y
  rw [hfd]
  simp

/-- The Euclidean squared norm has its exact bilinear second Fréchet derivative.  This is the
elementary Cartesian input for deriving the missing `D² log |X|` estimate without treating the
nondifferentiable norm at the origin as part of an exterior-end argument. -/
theorem iteratedFDeriv_two_norm_sq_apply (x : E) (m : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ 2) x m = 2 * ⟪m 0, m 1⟫_ℝ := by
  rw [iteratedFDeriv_two_apply, fderiv_norm_sq]
  let L : E →L[ℝ] E →L[ℝ] ℝ := innerSLFlip ℝ (E := E)
  have hL : ⇑(innerSL ℝ (E := E)) = (L : E → E →L[ℝ] ℝ) := by
    funext y
    ext z
    change ⟪y, z⟫_ℝ = ⟪z, y⟫_ℝ
    rw [real_inner_comm]
  rw [two_nsmul]
  rw [hL, fderiv_add L.differentiableAt L.differentiableAt,
    ContinuousLinearMap.fderiv]
  change ⟪m 1, m 0⟫_ℝ + ⟪m 1, m 0⟫_ℝ = 2 * ⟪m 0, m 1⟫_ℝ
  rw [real_inner_comm]
  ring

/-- The logarithm of the squared norm has its exact first Cartesian derivative away from the
origin.  This is written with `|X|²`, rather than differentiating `|X|`, so the next derivative
can use the proved bilinear norm-square formula. -/
theorem fderiv_log_norm_sq_apply {x v : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ Real.log (‖y‖ ^ 2)) x v =
      (2 * ⟪x, v⟫_ℝ) / ‖x‖ ^ 2 := by
  have hdiff : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [fderiv.log hdiff (pow_ne_zero 2 hnorm_ne), fderiv_norm_sq_apply]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply]
  simp only [smul_eq_mul]
  field_simp [hnorm_ne]
  rw [two_nsmul]
  ring

/-- Away from the origin, the squared-norm logarithm is genuinely `C²`. -/
theorem contDiffAt_log_norm_sq {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : E ↦ Real.log (‖y‖ ^ 2)) x := by
  have hnorm : ContDiffAt ℝ 2 (norm : E → ℝ) x := contDiffAt_norm ℝ hx
  exact (hnorm.pow 2).log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

/-- Pairing with a fixed vector is a linear Cartesian coordinate functional. -/
theorem fderiv_inner_right_apply (x v w : E) :
    fderiv ℝ (fun y : E ↦ ⟪y, v⟫_ℝ) x w = ⟪w, v⟫_ℝ := by
  change fderiv ℝ (innerSLFlip ℝ v) x w = ⟪w, v⟫_ℝ
  rw [ContinuousLinearMap.fderiv]
  exact innerSLFlip_apply_apply (𝕜 := ℝ) v w

/-- The reciprocal squared norm has its exact exterior derivative. -/
theorem fderiv_inv_norm_sq_apply {x w : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x w =
      -(2 * ⟪x, w⟫_ℝ) / ‖x‖ ^ 4 := by
  have hdiff : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  change fderiv ℝ ((fun r : ℝ ↦ r⁻¹) ∘ fun y : E ↦ ‖y‖ ^ 2) x w = _
  have hcomp := fderiv_comp (x := x)
    (differentiableAt_inv (pow_ne_zero 2 hnorm_ne)) hdiff
  rw [hcomp, fderiv_inv, fderiv_norm_sq_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hnorm_ne]
  rw [two_nsmul]
  ring

/-- Differentiating the directional logarithmic-gradient formula gives its exact bilinear
Cartesian expression.  This is still a calculus identity, not a geometric Hessian claim. -/
theorem fderiv_two_inner_div_norm_sq_apply {x v w : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ ((2 : ℝ) * ⟪y, v⟫_ℝ) / ‖y‖ ^ 2) x w =
      ((2 : ℝ) * ⟪w, v⟫_ℝ) / ‖x‖ ^ 2 -
        ((4 : ℝ) * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) / ‖x‖ ^ 4 := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdiff_norm : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hinv : DifferentiableAt ℝ (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x :=
    hdiff_norm.inv (pow_ne_zero 2 hnorm_ne)
  have hinner : DifferentiableAt ℝ (fun y : E ↦ ⟪y, v⟫_ℝ) x :=
    (innerSLFlip ℝ v).differentiableAt
  have hnum : DifferentiableAt ℝ (fun y : E ↦ (2 : ℝ) • ⟪y, v⟫_ℝ) x :=
    hinner.const_smul (2 : ℝ)
  have hnum_mul_fderiv :
      fderiv ℝ (fun y : E ↦ (2 : ℝ) * ⟪y, v⟫_ℝ) x w =
        (2 : ℝ) * ⟪w, v⟫_ℝ := by
    rw [fderiv_const_mul hinner 2]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [fderiv_inner_right_apply]
  have hrewrite :
      (fun y : E ↦ ((2 : ℝ) * ⟪y, v⟫_ℝ) / ‖y‖ ^ 2) =
        fun y : E ↦ (‖y‖ ^ 2)⁻¹ • ((2 : ℝ) • ⟪y, v⟫_ℝ) := by
    funext y
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hrewrite]
  rw [fderiv_fun_smul hinv hnum]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [hnum_mul_fderiv, fderiv_inv_norm_sq_apply hx]
  field_simp [hnorm_ne]
  ring

/-- A Euclidean dipole `⟪X,C⟫ |X|⁻²` has its exact exterior first derivative.  This is the
coordinate-free Cartesian precursor to the literal two-dimensional paper dipole. -/
theorem fderiv_inner_div_norm_sq_apply {x C v : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ ⟪y, C⟫_ℝ / ‖y‖ ^ 2) x v =
      ⟪v, C⟫_ℝ / ‖x‖ ^ 2 - (2 * ⟪x, C⟫_ℝ * ⟪x, v⟫_ℝ) / ‖x‖ ^ 4 := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdiff_norm : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hinv : DifferentiableAt ℝ (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x :=
    hdiff_norm.inv (pow_ne_zero 2 hnorm_ne)
  have hinner : DifferentiableAt ℝ (fun y : E ↦ ⟪y, C⟫_ℝ) x :=
    (innerSLFlip ℝ C).differentiableAt
  have hrewrite : (fun y : E ↦ ⟪y, C⟫_ℝ / ‖y‖ ^ 2) =
      fun y : E ↦ (‖y‖ ^ 2)⁻¹ • ⟪y, C⟫_ℝ := by
    funext y
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hrewrite, fderiv_fun_smul hinv hinner]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [fderiv_inner_right_apply, fderiv_inv_norm_sq_apply hx]
  field_simp [hnorm_ne]
  ring

/-- The fourth reciprocal power has its exact exterior derivative. -/
theorem fderiv_inv_norm_four_apply {x w : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ (‖y‖ ^ 2)⁻¹ ^ 2) x w =
      -(4 * ⟪x, w⟫_ℝ) / ‖x‖ ^ 6 := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdiff_norm : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hinv : DifferentiableAt ℝ (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x :=
    hdiff_norm.inv (pow_ne_zero 2 hnorm_ne)
  have hpow : (fun y : E ↦ (‖y‖ ^ 2)⁻¹ ^ 2) =
      (fun y : E ↦ (‖y‖ ^ 2)⁻¹ * (‖y‖ ^ 2)⁻¹) := by
    funext y
    ring
  rw [hpow]
  rw [fderiv_fun_mul hinv hinv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_inv_norm_sq_apply hx]
  field_simp [hnorm_ne]
  ring

/-- Differentiating the `-2⟪X,v⟫|X|⁻⁴` part of a Cartesian dipole gradient gives its
exact exterior formula.  This remains an elementary coordinate-free calculation; no graph
geometry is used here. -/
theorem fderiv_neg_two_inner_div_norm_four_apply {x v w : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ -(2 * ⟪y, v⟫_ℝ) / ‖y‖ ^ 4) x w =
      -(2 * ⟪w, v⟫_ℝ) / ‖x‖ ^ 4 +
        (8 * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) / ‖x‖ ^ 6 := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdiff_norm : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hinv : DifferentiableAt ℝ (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x :=
    hdiff_norm.inv (pow_ne_zero 2 hnorm_ne)
  have hinner : DifferentiableAt ℝ (fun y : E ↦ ⟪y, v⟫_ℝ) x :=
    (innerSLFlip ℝ v).differentiableAt
  have hnum : DifferentiableAt ℝ (fun y : E ↦ (-2 : ℝ) * ⟪y, v⟫_ℝ) x :=
    hinner.const_mul (-2 : ℝ)
  have hinner_prod : DifferentiableAt ℝ
      (fun y : E ↦ (‖y‖ ^ 2)⁻¹ * ((-2 : ℝ) * ⟪y, v⟫_ℝ)) x :=
    hinv.mul hnum
  have hnum_fderiv :
      fderiv ℝ (fun y : E ↦ (-2 : ℝ) * ⟪y, v⟫_ℝ) x w =
        (-2 : ℝ) * ⟪w, v⟫_ℝ := by
    rw [fderiv_const_mul hinner (-2 : ℝ)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [fderiv_inner_right_apply]
  have hrewrite : (fun y : E ↦ -(2 * ⟪y, v⟫_ℝ) / ‖y‖ ^ 4) =
      fun y : E ↦ (‖y‖ ^ 2)⁻¹ *
        ((‖y‖ ^ 2)⁻¹ * ((-2 : ℝ) * ⟪y, v⟫_ℝ)) := by
    funext y
    simp only [div_eq_mul_inv]
    ring
  rw [hrewrite, fderiv_fun_mul hinv hinner_prod]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  rw [fderiv_inv_norm_sq_apply hx, fderiv_fun_mul hinv hnum]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  rw [fderiv_inv_norm_sq_apply hx, hnum_fderiv]
  field_simp [hnorm_ne]
  ring

/-- The Cartesian dipole is genuinely `C²` at every exterior point. -/
theorem contDiffAt_inner_div_norm_sq {x C : E} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : E ↦ ⟪y, C⟫_ℝ / ‖y‖ ^ 2) x := by
  exact ((innerSLFlip ℝ C).contDiff (n := 2)).contDiffAt.div ((contDiffAt_norm ℝ hx).pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

/-- For any genuinely `C²` scalar function, differentiating a fixed directional derivative
recovers the second Fréchet derivative with the direction slots reversed. -/
theorem fderiv_fderiv_apply_flip {f : E → ℝ} {x v w : E}
    (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fun y : E ↦ fderiv ℝ f y v) x w =
      fderiv ℝ (fderiv ℝ f) x w v := by
  have hc : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu : DifferentiableAt ℝ (fun _ : E ↦ v) x := differentiableAt_const _
  have happly := fderiv_clm_apply (c := fderiv ℝ f)
    (u := fun _ : E ↦ v) hc hu
  have happly_w := congrArg (fun L ↦ L w) happly
  calc
    fderiv ℝ (fun y : E ↦ fderiv ℝ f y v) x w =
        (fderiv ℝ f x ∘SL fderiv ℝ (fun _ : E ↦ v) x +
          (fderiv ℝ (fderiv ℝ f) x).flip v) w := happly_w
    _ = fderiv ℝ (fderiv ℝ f) x w v := by
      rw [ContinuousLinearMap.add_apply, fderiv_const_apply,
        ContinuousLinearMap.comp_zero, zero_apply, zero_add,
        ContinuousLinearMap.flip_apply]

/-- The `⟪v,C⟫|X|⁻²` contribution to a dipole gradient has its exact exterior derivative. -/
theorem fderiv_fixed_inner_div_norm_sq_apply {x C v w : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ ⟪v, C⟫_ℝ / ‖y‖ ^ 2) x w =
      -(2 * ⟪v, C⟫_ℝ * ⟪x, w⟫_ℝ) / ‖x‖ ^ 4 := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdiff_norm : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hinv : DifferentiableAt ℝ (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x :=
    hdiff_norm.inv (pow_ne_zero 2 hnorm_ne)
  have hrewrite : (fun y : E ↦ ⟪v, C⟫_ℝ / ‖y‖ ^ 2) =
      fun y : E ↦ ⟪v, C⟫_ℝ * (‖y‖ ^ 2)⁻¹ := by
    funext y
    rw [div_eq_mul_inv]
  rw [hrewrite, fderiv_const_mul hinv ⟪v, C⟫_ℝ]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_inv_norm_sq_apply hx]
  ring

/-- The product part of a Cartesian dipole gradient has its exact exterior derivative. -/
theorem fderiv_neg_two_inner_mul_inner_div_norm_four_apply {x C v w : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ ⟪y, C⟫_ℝ * (-(2 * ⟪y, v⟫_ℝ) / ‖y‖ ^ 4)) x w =
      -(2 * ⟪w, C⟫_ℝ * ⟪x, v⟫_ℝ) / ‖x‖ ^ 4 -
        (2 * ⟪x, C⟫_ℝ * ⟪w, v⟫_ℝ) / ‖x‖ ^ 4 +
          (8 * ⟪x, C⟫_ℝ * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) / ‖x‖ ^ 6 := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdiff_norm : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hinv : DifferentiableAt ℝ (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x :=
    hdiff_norm.inv (pow_ne_zero 2 hnorm_ne)
  have hinnerC : DifferentiableAt ℝ (fun y : E ↦ ⟪y, C⟫_ℝ) x :=
    (innerSLFlip ℝ C).differentiableAt
  have hinnerv : DifferentiableAt ℝ (fun y : E ↦ ⟪y, v⟫_ℝ) x :=
    (innerSLFlip ℝ v).differentiableAt
  have hnum : DifferentiableAt ℝ (fun y : E ↦ (-2 : ℝ) * ⟪y, v⟫_ℝ) x :=
    hinnerv.const_mul (-2 : ℝ)
  have hcore : DifferentiableAt ℝ
      (fun y : E ↦ (‖y‖ ^ 2)⁻¹ *
        ((‖y‖ ^ 2)⁻¹ * ((-2 : ℝ) * ⟪y, v⟫_ℝ))) x :=
    hinv.mul (hinv.mul hnum)
  have hright : DifferentiableAt ℝ (fun y : E ↦ -(2 * ⟪y, v⟫_ℝ) / ‖y‖ ^ 4) x := by
    convert hcore using 1
    funext y
    simp only [div_eq_mul_inv]
    ring
  rw [fderiv_fun_mul hinnerC hright]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_inner_right_apply, fderiv_neg_two_inner_div_norm_four_apply hx]
  field_simp [hnorm_ne]
  ring

/-- Differentiating the first derivative of a Cartesian dipole gives the exact bilinear
formula, still entirely in the exterior Euclidean base. -/
theorem fderiv_fderiv_inner_div_norm_sq_apply {x C v w : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦
      fderiv ℝ (fun z : E ↦ ⟪z, C⟫_ℝ / ‖z‖ ^ 2) y v) x w =
      -(2 * ⟪v, C⟫_ℝ * ⟪x, w⟫_ℝ) / ‖x‖ ^ 4 -
        (2 * ⟪w, C⟫_ℝ * ⟪x, v⟫_ℝ) / ‖x‖ ^ 4 -
          (2 * ⟪x, C⟫_ℝ * ⟪w, v⟫_ℝ) / ‖x‖ ^ 4 +
            (8 * ⟪x, C⟫_ℝ * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) / ‖x‖ ^ 6 := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdiff_norm : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hinv : DifferentiableAt ℝ (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x :=
    hdiff_norm.inv (pow_ne_zero 2 hnorm_ne)
  have hfixed : DifferentiableAt ℝ (fun y : E ↦ ⟪v, C⟫_ℝ / ‖y‖ ^ 2) x := by
    change DifferentiableAt ℝ (fun y : E ↦ ⟪v, C⟫_ℝ * (‖y‖ ^ 2)⁻¹) x
    exact (differentiableAt_const (c := ⟪v, C⟫_ℝ)).mul hinv
  have hinnerv : DifferentiableAt ℝ (fun y : E ↦ ⟪y, v⟫_ℝ) x :=
    (innerSLFlip ℝ v).differentiableAt
  have hnum : DifferentiableAt ℝ (fun y : E ↦ (-2 : ℝ) * ⟪y, v⟫_ℝ) x :=
    hinnerv.const_mul (-2 : ℝ)
  have hcore : DifferentiableAt ℝ
      (fun y : E ↦ (‖y‖ ^ 2)⁻¹ *
        ((‖y‖ ^ 2)⁻¹ * ((-2 : ℝ) * ⟪y, v⟫_ℝ))) x :=
    hinv.mul (hinv.mul hnum)
  have hright : DifferentiableAt ℝ (fun y : E ↦ -(2 * ⟪y, v⟫_ℝ) / ‖y‖ ^ 4) x := by
    convert hcore using 1
    funext y
    simp only [div_eq_mul_inv]
    ring
  have hproduct : DifferentiableAt ℝ
      (fun y : E ↦ ⟪y, C⟫_ℝ * (-(2 * ⟪y, v⟫_ℝ) / ‖y‖ ^ 4)) x :=
    (innerSLFlip ℝ C).differentiableAt.mul hright
  let g : E → ℝ := fun y ↦
    fderiv ℝ (fun z : E ↦ ⟪z, C⟫_ℝ / ‖z‖ ^ 2) y v
  let h : E → ℝ := fun y ↦
    ⟪v, C⟫_ℝ / ‖y‖ ^ 2 + ⟪y, C⟫_ℝ * (-(2 * ⟪y, v⟫_ℝ) / ‖y‖ ^ 4)
  have hne : g =ᶠ[nhds x] h := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    change fderiv ℝ (fun z : E ↦ ⟪z, C⟫_ℝ / ‖z‖ ^ 2) y v = _
    rw [fderiv_inner_div_norm_sq_apply hy]
    ring
  have hdiff_h : DifferentiableAt ℝ h x := hfixed.add hproduct
  have hfderiv_eq : fderiv ℝ g x = fderiv ℝ h x :=
    (hne.hasFDerivAt_iff.mpr hdiff_h.hasFDerivAt).fderiv
  change fderiv ℝ g x w = _
  rw [hfderiv_eq, fderiv_fun_add hfixed hproduct]
  simp only [ContinuousLinearMap.add_apply]
  rw [fderiv_fixed_inner_div_norm_sq_apply hx,
    fderiv_neg_two_inner_mul_inner_div_norm_four_apply hx]
  ring

/-- A Euclidean dipole `⟪X,C⟫|X|⁻²` has its exact exterior bilinear second Fréchet derivative. -/
theorem iteratedFDeriv_two_inner_div_norm_sq_apply {x C : E} (m : Fin 2 → E) (hx : x ≠ 0) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ ⟪y, C⟫_ℝ / ‖y‖ ^ 2) x m =
      -(2 * ⟪m 1, C⟫_ℝ * ⟪x, m 0⟫_ℝ) / ‖x‖ ^ 4 -
        (2 * ⟪m 0, C⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4 -
          (2 * ⟪x, C⟫_ℝ * ⟪m 0, m 1⟫_ℝ) / ‖x‖ ^ 4 +
            (8 * ⟪x, C⟫_ℝ * ⟪x, m 1⟫_ℝ * ⟪x, m 0⟫_ℝ) / ‖x‖ ^ 6 := by
  rw [iteratedFDeriv_two_apply]
  rw [← fderiv_fderiv_apply_flip (contDiffAt_inner_div_norm_sq hx)]
  exact fderiv_fderiv_inner_div_norm_sq_apply hx

/-- The exact dipole Hessian has the exterior operator-type estimate obtained by Cauchy--Schwarz.
The bound retains both direction norms, so it is directly usable for the graph second-derivative
consumer without silently selecting unit directions. -/
theorem abs_iteratedFDeriv_two_inner_div_norm_sq_apply_le {x C : E} (m : Fin 2 → E)
    (hx : x ≠ 0) :
    |iteratedFDeriv ℝ 2 (fun y : E ↦ ⟪y, C⟫_ℝ / ‖y‖ ^ 2) x m| ≤
      (14 : ℝ) * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_ne : ‖x‖ ≠ 0 := ne_of_gt hnorm_pos
  have h10 : |⟪m 1, C⟫_ℝ| ≤ ‖m 1‖ * ‖C‖ := abs_real_inner_le_norm _ _
  have hx0 : |⟪x, m 0⟫_ℝ| ≤ ‖x‖ * ‖m 0‖ := abs_real_inner_le_norm _ _
  have h00 : |⟪m 0, C⟫_ℝ| ≤ ‖m 0‖ * ‖C‖ := abs_real_inner_le_norm _ _
  have hx1 : |⟪x, m 1⟫_ℝ| ≤ ‖x‖ * ‖m 1‖ := abs_real_inner_le_norm _ _
  have h01 : |⟪m 0, m 1⟫_ℝ| ≤ ‖m 0‖ * ‖m 1‖ := abs_real_inner_le_norm _ _
  have hxC : |⟪x, C⟫_ℝ| ≤ ‖x‖ * ‖C‖ := abs_real_inner_le_norm _ _
  have hA :
      |-(2 * ⟪m 1, C⟫_ℝ * ⟪x, m 0⟫_ℝ) / ‖x‖ ^ 4| ≤
        2 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := by
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 4)]
    have hprod : |⟪m 1, C⟫_ℝ| * |⟪x, m 0⟫_ℝ| ≤
        (‖m 1‖ * ‖C‖) * (‖x‖ * ‖m 0‖) :=
      mul_le_mul h10 hx0 (abs_nonneg _) (by positivity)
    have hnum : 2 * (|⟪m 1, C⟫_ℝ| * |⟪x, m 0⟫_ℝ|) ≤
        2 * ((‖m 1‖ * ‖C‖) * (‖x‖ * ‖m 0‖)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    calc
      2 * |⟪m 1, C⟫_ℝ| * |⟪x, m 0⟫_ℝ| / ‖x‖ ^ 4 =
          2 * (|⟪m 1, C⟫_ℝ| * |⟪x, m 0⟫_ℝ|) / ‖x‖ ^ 4 := by ring
      _ ≤ 2 * ((‖m 1‖ * ‖C‖) * (‖x‖ * ‖m 0‖)) / ‖x‖ ^ 4 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := by
        field_simp [hnorm_ne]
  have hB :
      |-(2 * ⟪m 0, C⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4| ≤
        2 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := by
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 4)]
    have hprod : |⟪m 0, C⟫_ℝ| * |⟪x, m 1⟫_ℝ| ≤
        (‖m 0‖ * ‖C‖) * (‖x‖ * ‖m 1‖) :=
      mul_le_mul h00 hx1 (abs_nonneg _) (by positivity)
    have hnum : 2 * (|⟪m 0, C⟫_ℝ| * |⟪x, m 1⟫_ℝ|) ≤
        2 * ((‖m 0‖ * ‖C‖) * (‖x‖ * ‖m 1‖)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    calc
      2 * |⟪m 0, C⟫_ℝ| * |⟪x, m 1⟫_ℝ| / ‖x‖ ^ 4 =
          2 * (|⟪m 0, C⟫_ℝ| * |⟪x, m 1⟫_ℝ|) / ‖x‖ ^ 4 := by ring
      _ ≤ 2 * ((‖m 0‖ * ‖C‖) * (‖x‖ * ‖m 1‖)) / ‖x‖ ^ 4 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := by
        field_simp [hnorm_ne]
  have hD :
      |-(2 * ⟪x, C⟫_ℝ * ⟪m 0, m 1⟫_ℝ) / ‖x‖ ^ 4| ≤
        2 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := by
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 4)]
    have hprod : |⟪x, C⟫_ℝ| * |⟪m 0, m 1⟫_ℝ| ≤
        (‖x‖ * ‖C‖) * (‖m 0‖ * ‖m 1‖) :=
      mul_le_mul hxC h01 (abs_nonneg _) (by positivity)
    have hnum : 2 * (|⟪x, C⟫_ℝ| * |⟪m 0, m 1⟫_ℝ|) ≤
        2 * ((‖x‖ * ‖C‖) * (‖m 0‖ * ‖m 1‖)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    calc
      2 * |⟪x, C⟫_ℝ| * |⟪m 0, m 1⟫_ℝ| / ‖x‖ ^ 4 =
          2 * (|⟪x, C⟫_ℝ| * |⟪m 0, m 1⟫_ℝ|) / ‖x‖ ^ 4 := by ring
      _ ≤ 2 * ((‖x‖ * ‖C‖) * (‖m 0‖ * ‖m 1‖)) / ‖x‖ ^ 4 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := by
        field_simp [hnorm_ne]
  have hE :
      |(8 * ⟪x, C⟫_ℝ * ⟪x, m 1⟫_ℝ * ⟪x, m 0⟫_ℝ) / ‖x‖ ^ 6| ≤
        8 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 6)]
    have hprod : (|⟪x, C⟫_ℝ| * |⟪x, m 1⟫_ℝ|) * |⟪x, m 0⟫_ℝ| ≤
        ((‖x‖ * ‖C‖) * (‖x‖ * ‖m 1‖)) * (‖x‖ * ‖m 0‖) := by
      apply mul_le_mul
      · exact mul_le_mul hxC hx1 (abs_nonneg _) (by positivity)
      · exact hx0
      · exact abs_nonneg _
      · positivity
    have hnum : 8 * ((|⟪x, C⟫_ℝ| * |⟪x, m 1⟫_ℝ|) * |⟪x, m 0⟫_ℝ|) ≤
        8 * (((‖x‖ * ‖C‖) * (‖x‖ * ‖m 1‖)) * (‖x‖ * ‖m 0‖)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    calc
      8 * |⟪x, C⟫_ℝ| * |⟪x, m 1⟫_ℝ| * |⟪x, m 0⟫_ℝ| / ‖x‖ ^ 6 =
          8 * ((|⟪x, C⟫_ℝ| * |⟪x, m 1⟫_ℝ|) * |⟪x, m 0⟫_ℝ|) / ‖x‖ ^ 6 := by ring
      _ ≤ 8 * (((‖x‖ * ‖C‖) * (‖x‖ * ‖m 1‖)) * (‖x‖ * ‖m 0‖)) / ‖x‖ ^ 6 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = 8 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := by
        field_simp [hnorm_ne]
  let A : ℝ := -(2 * ⟪m 1, C⟫_ℝ * ⟪x, m 0⟫_ℝ) / ‖x‖ ^ 4
  let B : ℝ := -(2 * ⟪m 0, C⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4
  let D : ℝ := -(2 * ⟪x, C⟫_ℝ * ⟪m 0, m 1⟫_ℝ) / ‖x‖ ^ 4
  let Q : ℝ := (8 * ⟪x, C⟫_ℝ * ⟪x, m 1⟫_ℝ * ⟪x, m 0⟫_ℝ) / ‖x‖ ^ 6
  have htriangle : |A + B + D + Q| ≤ |A| + |B| + |D| + |Q| := by
    calc
      |A + B + D + Q| ≤ |A + B + D| + |Q| := abs_add_le _ _
      _ ≤ (|A + B| + |D|) + |Q| := by gcongr; exact abs_add_le _ _
      _ ≤ ((|A| + |B|) + |D|) + |Q| := by gcongr; exact abs_add_le _ _
      _ = |A| + |B| + |D| + |Q| := by ring
  rw [iteratedFDeriv_two_inner_div_norm_sq_apply m hx]
  calc
    |-(2 * ⟪m 1, C⟫_ℝ * ⟪x, m 0⟫_ℝ) / ‖x‖ ^ 4 -
        (2 * ⟪m 0, C⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4 -
          (2 * ⟪x, C⟫_ℝ * ⟪m 0, m 1⟫_ℝ) / ‖x‖ ^ 4 +
            (8 * ⟪x, C⟫_ℝ * ⟪x, m 1⟫_ℝ * ⟪x, m 0⟫_ℝ) / ‖x‖ ^ 6| =
        |A + B + D + Q| := by
      simp only [A, B, D, Q]
      congr 1
      ring
    _ ≤ |A| + |B| + |D| + |Q| := htriangle
    _ ≤ 14 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := by
      change |-(2 * ⟪m 1, C⟫_ℝ * ⟪x, m 0⟫_ℝ) / ‖x‖ ^ 4| +
          |-(2 * ⟪m 0, C⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4| +
            |-(2 * ⟪x, C⟫_ℝ * ⟪m 0, m 1⟫_ℝ) / ‖x‖ ^ 4| +
              |(8 * ⟪x, C⟫_ℝ * ⟪x, m 1⟫_ℝ * ⟪x, m 0⟫_ℝ) / ‖x‖ ^ 6| ≤ _
      calc
        _ ≤ (2 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3) +
              (2 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3) +
                (2 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3) +
                  (8 * ‖C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3) := by
          gcongr
        _ = _ := by ring

/-- For the exterior logarithmic squared norm, differentiating a fixed directional derivative
recovers the second derivative with its two direction slots reversed. -/
theorem fderiv_fderiv_log_norm_sq_apply_flip {x v w : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ fderiv ℝ (fun z : E ↦ Real.log (‖z‖ ^ 2)) y v) x w =
      fderiv ℝ (fderiv ℝ (fun z : E ↦ Real.log (‖z‖ ^ 2))) x w v := by
  have hc : DifferentiableAt ℝ
      (fderiv ℝ (fun z : E ↦ Real.log (‖z‖ ^ 2))) x :=
    (contDiffAt_log_norm_sq hx).fderiv_right (m := 1) (by norm_num) |>.differentiableAt one_ne_zero
  have hu : DifferentiableAt ℝ (fun _ : E ↦ v) x := differentiableAt_const _
  have happly := fderiv_clm_apply (c := fderiv ℝ (fun z : E ↦ Real.log (‖z‖ ^ 2)))
    (u := fun _ : E ↦ v) hc hu
  have happly_w := congrArg (fun L ↦ L w) happly
  calc
    fderiv ℝ (fun y : E ↦ fderiv ℝ (fun z : E ↦ Real.log (‖z‖ ^ 2)) y v) x w =
        (fderiv ℝ (fun z : E ↦ Real.log (‖z‖ ^ 2)) x ∘SL
          fderiv ℝ (fun _ : E ↦ v) x +
          (fderiv ℝ (fderiv ℝ (fun z : E ↦ Real.log (‖z‖ ^ 2))) x).flip v) w := happly_w
    _ = fderiv ℝ (fderiv ℝ (fun z : E ↦ Real.log (‖z‖ ^ 2))) x w v := by
      rw [ContinuousLinearMap.add_apply, fderiv_const_apply,
        ContinuousLinearMap.comp_zero, zero_apply, zero_add,
        ContinuousLinearMap.flip_apply]

/-- The logarithm of the squared norm has the exact bilinear second Fréchet derivative outside
the origin.  This is the closed Euclidean Hessian calculation needed before estimating the
logarithmic graph-leading term. -/
theorem iteratedFDeriv_two_log_norm_sq_apply {x : E} (m : Fin 2 → E) (hx : x ≠ 0) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ Real.log (‖y‖ ^ 2)) x m =
      (2 * ⟪m 0, m 1⟫_ℝ) / ‖x‖ ^ 2 -
        (4 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4 := by
  rw [iteratedFDeriv_two_apply]
  rw [← fderiv_fderiv_log_norm_sq_apply_flip (v := m 1) (w := m 0) hx]
  let g : E → ℝ := fun y ↦ fderiv ℝ (fun z : E ↦ Real.log (‖z‖ ^ 2)) y (m 1)
  let h : E → ℝ := fun y ↦ (2 * ⟪y, m 1⟫_ℝ) / ‖y‖ ^ 2
  have hne : g =ᶠ[nhds x] h := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact fderiv_log_norm_sq_apply hy
  have hdiff_norm : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hnum : DifferentiableAt ℝ (fun y : E ↦ (2 : ℝ) * ⟪y, m 1⟫_ℝ) x :=
    (innerSLFlip ℝ (m 1)).differentiableAt.const_mul 2
  have hden_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hinv : DifferentiableAt ℝ (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x :=
    hdiff_norm.inv hden_ne
  have hdiff_prod : DifferentiableAt ℝ
      (fun y : E ↦ (‖y‖ ^ 2)⁻¹ * ((2 : ℝ) * ⟪y, m 1⟫_ℝ)) x :=
    hinv.mul hnum
  have hdiff_h : DifferentiableAt ℝ h x := by
    convert hdiff_prod using 1
    funext y
    simp only [h, div_eq_mul_inv]
    ring
  have hfderiv_eq : fderiv ℝ g x = fderiv ℝ h x :=
    (hne.hasFDerivAt_iff.mpr hdiff_h.hasFDerivAt).fderiv
  change fderiv ℝ g x (m 0) = _
  rw [hfderiv_eq, fderiv_two_inner_div_norm_sq_apply hx]
  ring

omit [InnerProductSpace ℝ E] in
/-- The literal logarithm of the norm is one half of the squared-norm logarithm. -/
theorem log_norm_eq_half_log_norm_sq (x : E) :
    Real.log ‖x‖ = (1 / 2 : ℝ) * Real.log (‖x‖ ^ 2) := by
  rw [Real.log_pow]
  ring

/-- The literal logarithmic leading summand has its exact exterior bilinear Hessian. -/
theorem iteratedFDeriv_two_log_norm_apply {x : E} (m : Fin 2 → E) (hx : x ≠ 0) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ Real.log ‖y‖) x m =
      ⟪m 0, m 1⟫_ℝ / ‖x‖ ^ 2 -
        (2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4 := by
  have hfun : (fun y : E ↦ Real.log ‖y‖) =
      (1 / 2 : ℝ) • fun y : E ↦ Real.log (‖y‖ ^ 2) := by
    funext y
    change Real.log ‖y‖ = (1 / 2 : ℝ) * Real.log (‖y‖ ^ 2)
    exact log_norm_eq_half_log_norm_sq y
  rw [hfun, iteratedFDeriv_const_smul_apply (contDiffAt_log_norm_sq hx)]
  change (1 / 2 : ℝ) *
      iteratedFDeriv ℝ 2 (fun y : E ↦ Real.log (‖y‖ ^ 2)) x m = _
  rw [iteratedFDeriv_two_log_norm_sq_apply m hx]
  ring

/-- The literal logarithmic leading summand has the exterior Hessian estimate obtained directly
from its exact Cartesian formula. -/
theorem abs_iteratedFDeriv_two_log_norm_apply_le {x : E} (m : Fin 2 → E) (hx : x ≠ 0) :
    |iteratedFDeriv ℝ 2 (fun y : E ↦ Real.log ‖y‖) x m| ≤
      3 * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2 := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_ne : ‖x‖ ≠ 0 := ne_of_gt hnorm_pos
  have h01 : |⟪m 0, m 1⟫_ℝ| ≤ ‖m 0‖ * ‖m 1‖ := abs_real_inner_le_norm _ _
  have hx0 : |⟪x, m 0⟫_ℝ| ≤ ‖x‖ * ‖m 0‖ := abs_real_inner_le_norm _ _
  have hx1 : |⟪x, m 1⟫_ℝ| ≤ ‖x‖ * ‖m 1‖ := abs_real_inner_le_norm _ _
  have hA : |⟪m 0, m 1⟫_ℝ / ‖x‖ ^ 2| ≤ ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2 := by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 2)]
    exact div_le_div_of_nonneg_right h01 (by positivity)
  have hB : |(2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4| ≤
      2 * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 4)]
    have hprod : |⟪x, m 0⟫_ℝ| * |⟪x, m 1⟫_ℝ| ≤
        (‖x‖ * ‖m 0‖) * (‖x‖ * ‖m 1‖) :=
      mul_le_mul hx0 hx1 (abs_nonneg _) (by positivity)
    have hnum : 2 * (|⟪x, m 0⟫_ℝ| * |⟪x, m 1⟫_ℝ|) ≤
        2 * ((‖x‖ * ‖m 0‖) * (‖x‖ * ‖m 1‖)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    calc
      2 * |⟪x, m 0⟫_ℝ| * |⟪x, m 1⟫_ℝ| / ‖x‖ ^ 4 =
          2 * (|⟪x, m 0⟫_ℝ| * |⟪x, m 1⟫_ℝ|) / ‖x‖ ^ 4 := by ring
      _ ≤ 2 * ((‖x‖ * ‖m 0‖) * (‖x‖ * ‖m 1‖)) / ‖x‖ ^ 4 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2 := by
        field_simp [hnorm_ne]
  rw [iteratedFDeriv_two_log_norm_apply m hx]
  calc
    |⟪m 0, m 1⟫_ℝ / ‖x‖ ^ 2 - (2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4| =
        |⟪m 0, m 1⟫_ℝ / ‖x‖ ^ 2 +
          (-(2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4)| := by ring
    _ ≤ |⟪m 0, m 1⟫_ℝ / ‖x‖ ^ 2| +
          |-(2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4| := abs_add_le _ _
    _ = |⟪m 0, m 1⟫_ℝ / ‖x‖ ^ 2| +
          |(2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4| := by
      congr 1
      rw [show -(2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4 =
        -((2 * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) / ‖x‖ ^ 4) by ring, abs_neg]
    _ ≤ (‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2) +
          (2 * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2) := by gcongr
    _ = 3 * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2 := by ring

/-- At order two, the pair `(id,f)` has no base component.  This is the literal verticality
statement needed before defining a second fundamental form; it assumes exactly the displayed C²
regularity of the height and contains no curvature estimate. -/
theorem iteratedFDeriv_two_graphPair_vertical {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ (y, f y)) x =
      (0 : E [×2]→L[ℝ] E).prod (iteratedFDeriv ℝ 2 f x) := by
  have hprod := iteratedFDeriv_prodMk (f := fun y : E ↦ y) (g := f)
    (contDiffAt_id) hf (show 2 ≤ 2 by rfl)
  simpa [iteratedFDeriv_two_id_zero] using hprod

/-- The second iterated derivative of the actual graph map is the ambient transport of a purely
vertical height second derivative.  This is still not a normal projection or an II tensor. -/
theorem iteratedFDeriv_two_graphMap_vertical {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedFDeriv ℝ 2 (graphMap f) x =
      ContinuousLinearMap.compContinuousMultilinearMap
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap)
        ((0 : E [×2]→L[ℝ] E).prod (iteratedFDeriv ℝ 2 f x)) := by
  rw [iteratedFDeriv_graphMap, iteratedFDeriv_two_graphPair_vertical hf]

/-- Pairing the actual graph second derivative with the explicit unnormalized normal candidate
recovers exactly the height's second derivative.  This is the raw normal numerator from which a
future graph second fundamental form can be constructed; no normalization, induced connection,
or curvature estimate is asserted here. -/
theorem inner_graphNormalCandidate_iteratedFDeriv_two_graphMap [CompleteSpace E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (m : Fin 2 → E) :
    ⟪graphNormalCandidate (fderiv ℝ f x), iteratedFDeriv ℝ 2 (graphMap f) x m⟫_ℝ =
      iteratedFDeriv ℝ 2 f x m := by
  rw [iteratedFDeriv_two_graphMap_vertical hf]
  change ⟪(WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
      (-(ContinuousLinearMap.adjoint (fderiv ℝ f x)) 1, 1),
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
        ((0 : E [×2]→L[ℝ] E) m, iteratedFDeriv ℝ 2 f x m)⟫_ℝ = _
  simp [WithLp.prod_inner_apply, WithLp.prodContinuousLinearEquiv_symm_apply]

/-- The normal component of the actual graph second derivative against the unit graph normal is
the height second derivative divided by the explicit normal length.  This is a pointwise
Euclidean parametrization formula, deliberately not a declaration of an intrinsic II tensor or
of its Hilbert--Schmidt norm. -/
theorem inner_graphUnitNormal_iteratedFDeriv_two_graphMap [CompleteSpace E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (m : Fin 2 → E) :
    ⟪graphUnitNormal (fderiv ℝ f x), iteratedFDeriv ℝ 2 (graphMap f) x m⟫_ℝ =
      ‖graphNormalCandidate (fderiv ℝ f x)‖⁻¹ * iteratedFDeriv ℝ 2 f x m := by
  rw [graphUnitNormal, real_inner_smul_left,
    inner_graphNormalCandidate_iteratedFDeriv_two_graphMap hf]

/-- The continuous bilinear normal coefficient of the actual second derivative of a `C²`
Euclidean graph.  This is the parametrized graph second fundamental form at one point; it is not
an intrinsic/global bundle section, a Levi--Civita construction, or a curvature tensor. -/
def graphParametricSecondFundamentalForm [CompleteSpace E] (f : E → ℝ) (x : E)
    (_hf : ContDiffAt ℝ 2 f x) : E [×2]→L[ℝ] ℝ :=
  (innerSL ℝ (graphUnitNormal (fderiv ℝ f x))).compContinuousMultilinearMap
    (iteratedFDeriv ℝ 2 (graphMap f) x)

/-- The parametrized graph second fundamental form evaluates to the actual unit-normal
coefficient of the graph's second derivative. -/
theorem graphParametricSecondFundamentalForm_apply [CompleteSpace E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (m : Fin 2 → E) :
    graphParametricSecondFundamentalForm f x hf m =
      ⟪graphUnitNormal (fderiv ℝ f x), iteratedFDeriv ℝ 2 (graphMap f) x m⟫_ℝ := by
  simp [graphParametricSecondFundamentalForm]

/-- The pointwise normal part of the actual second derivative of a `C²` Euclidean graph.
It is the parametrized second-normal vector used by the classical graph formula; no global
normal bundle, induced connection, or intrinsic curvature object is asserted here. -/
def graphParametricSecondNormalComponent [CompleteSpace E] (f : E → ℝ) (x : E)
    (_hf : ContDiffAt ℝ 2 f x) (m : Fin 2 → E) : WithLp 2 (E × ℝ) :=
  graphNormalComponent (fderiv ℝ f x) (iteratedFDeriv ℝ 2 (graphMap f) x m)

/-- The parametrized second-normal vector is genuinely normal to the pointwise graph tangent
range. -/
theorem graphParametricSecondNormalComponent_mem_range_orthogonal [CompleteSpace E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (m : Fin 2 → E) :
    graphParametricSecondNormalComponent f x hf m ∈
      (graphDifferential (fderiv ℝ f x)).rangeᗮ := by
  exact graphNormalComponent_mem_range_orthogonal _ _

/-- The norm of the pointwise second-normal vector is exactly the absolute normal coefficient
of the actual graph second derivative. -/
theorem norm_graphParametricSecondNormalComponent [CompleteSpace E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (m : Fin 2 → E) :
    ‖graphParametricSecondNormalComponent f x hf m‖ =
      |⟪graphUnitNormal (fderiv ℝ f x), iteratedFDeriv ℝ 2 (graphMap f) x m⟫_ℝ| :=
  norm_graphNormalComponent _ _

/-- Normalizing cannot enlarge the absolute normal component of the graph second derivative.
This is the quantitative pointwise bridge from a height `D²` estimate to the corresponding
unit-normal coefficient; it is not yet a bound for the full II tensor. -/
theorem abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le [CompleteSpace E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (m : Fin 2 → E) :
    |⟪graphUnitNormal (fderiv ℝ f x), iteratedFDeriv ℝ 2 (graphMap f) x m⟫_ℝ| ≤
      |iteratedFDeriv ℝ 2 f x m| := by
  rw [inner_graphUnitNormal_iteratedFDeriv_two_graphMap hf, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  calc
    ‖graphNormalCandidate (fderiv ℝ f x)‖⁻¹ * |iteratedFDeriv ℝ 2 f x m| ≤
        1 * |iteratedFDeriv ℝ 2 f x m| :=
      mul_le_mul_of_nonneg_right
        (inv_le_one_of_one_le₀ (one_le_norm_graphNormalCandidate (fderiv ℝ f x)))
        (abs_nonneg _)
    _ = |iteratedFDeriv ℝ 2 f x m| := one_mul _

/-- The pointwise second-normal vector is controlled by the height Hessian.  This is the
extrinsic estimate required before a true graph `II` norm or curvature measure can be built. -/
theorem norm_graphParametricSecondNormalComponent_le [CompleteSpace E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (m : Fin 2 → E) :
    ‖graphParametricSecondNormalComponent f x hf m‖ ≤ |iteratedFDeriv ℝ 2 f x m| := by
  rw [norm_graphParametricSecondNormalComponent]
  exact abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le hf m

/-- The pointwise second-normal vector is precisely the value of the parametrized graph second
fundamental form times the unit normal. -/
theorem graphParametricSecondNormalComponent_eq_secondFundamentalForm_smul [CompleteSpace E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (m : Fin 2 → E) :
    graphParametricSecondNormalComponent f x hf m =
      graphParametricSecondFundamentalForm f x hf m • graphUnitNormal (fderiv ℝ f x) := by
  rw [graphParametricSecondNormalComponent, graphNormalComponent,
    graphParametricSecondFundamentalForm_apply]

/-- The parametrized graph second fundamental form has the normal-coefficient bound obtained
from the actual graph Hessian.  No Hilbert--Schmidt norm, curvature identity, or integration is
inferred from this pointwise estimate. -/
theorem abs_graphParametricSecondFundamentalForm_apply_le [CompleteSpace E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (m : Fin 2 → E) :
    |graphParametricSecondFundamentalForm f x hf m| ≤ |iteratedFDeriv ℝ 2 f x m| := by
  rw [graphParametricSecondFundamentalForm_apply]
  exact abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le hf m

/-- The full operator norm of the pointwise parametrized graph second fundamental form is
controlled by the operator norm of the height Hessian.  This is the first genuine tensor-norm
estimate after the scalar normal-coefficient bound; it still does not construct intrinsic
curvature or a global induced-area integral. -/
theorem norm_graphParametricSecondFundamentalForm_le [CompleteSpace E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ‖graphParametricSecondFundamentalForm f x hf‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  calc
    ‖graphParametricSecondFundamentalForm f x hf m‖ =
        |graphParametricSecondFundamentalForm f x hf m| := Real.norm_eq_abs _
    _ ≤ |iteratedFDeriv ℝ 2 f x m| :=
      abs_graphParametricSecondFundamentalForm_apply_le hf m
    _ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ∏ i, ‖m i‖ :=
      (iteratedFDeriv ℝ 2 f x).le_opNorm m

/-- The continuous bilinear parametrized graph second fundamental form is symmetric at a `C²`
graph point.  This is the pointwise coordinate symmetry only; it does not construct an intrinsic
connection or a Gauss-curvature tensor. -/
theorem graphParametricSecondFundamentalForm_apply_swap [CompleteSpace E]
    {f : E → ℝ} {x v w : E} (hf : ContDiffAt ℝ 2 f x) :
    graphParametricSecondFundamentalForm f x hf ![v, w] =
      graphParametricSecondFundamentalForm f x hf ![w, v] := by
  have hpair : ContDiffAt ℝ 2 (fun y : E ↦ (y, f y)) x := by fun_prop
  have hgraph : ContDiffAt ℝ 2 (graphMap f) x :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.contDiffAt.comp x hpair
  rw [graphParametricSecondFundamentalForm_apply,
    graphParametricSecondFundamentalForm_apply]
  congr 1
  exact (hgraph.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons

/-- Any supplied pointwise height-second-derivative bound transfers directly to the unit-normal
coefficient of the actual graph second derivative.  The premise is intentionally explicit: this
does not manufacture the paper's residual `O` estimate. -/
theorem abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le_of_abs_le [CompleteSpace E]
    {f : E → ℝ} {x : E} {B : ℝ} (hf : ContDiffAt ℝ 2 f x) (m : Fin 2 → E)
    (hB : |iteratedFDeriv ℝ 2 f x m| ≤ B) :
    |⟪graphUnitNormal (fderiv ℝ f x), iteratedFDeriv ℝ 2 (graphMap f) x m⟫_ℝ| ≤ B :=
  (abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le hf m).trans hB

/-- A literal `C²` residual estimate transfers to the normal coefficient of the graph after
adding the separately controlled leading term.  This is the exact algebraic reduction needed
for the paper's `f = leading + R_f` expansion: both derivative estimates remain explicit
premises, so the theorem neither derives the regular-end expansion nor calls its conclusion a
second fundamental form or curvature bound. -/
theorem abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le_of_residual_and_leading
    [CompleteSpace E] {f ℓ : E → ℝ} {x : E} {B L : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hℓ : ContDiffAt ℝ 2 ℓ x) (m : Fin 2 → E)
    (hresidual : |iteratedFDeriv ℝ 2 (f - ℓ) x m| ≤ B)
    (hleading : |iteratedFDeriv ℝ 2 ℓ x m| ≤ L) :
    |⟪graphUnitNormal (fderiv ℝ f x), iteratedFDeriv ℝ 2 (graphMap f) x m⟫_ℝ| ≤ B + L := by
  apply (abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le hf m).trans
  have hsub : iteratedFDeriv ℝ 2 (f - ℓ) x m =
      iteratedFDeriv ℝ 2 f x m - iteratedFDeriv ℝ 2 ℓ x m := by
    rw [iteratedFDeriv_sub_apply hf hℓ]
    rfl
  calc
    |iteratedFDeriv ℝ 2 f x m| =
        |iteratedFDeriv ℝ 2 (f - ℓ) x m + iteratedFDeriv ℝ 2 ℓ x m| := by
      rw [hsub]
      ring
    _ ≤ |iteratedFDeriv ℝ 2 (f - ℓ) x m| + |iteratedFDeriv ℝ 2 ℓ x m| := abs_add_le _ _
    _ ≤ B + L := add_le_add hresidual hleading

/-- The actual local graph parametrization in polar coordinates.  This is defined on all polar
coordinate pairs as a map; it does not assert that a chosen exterior region is an embedded end. -/
def polarGraphMap (f : WithLp 2 (ℝ × ℝ) → ℝ) : ℝ × ℝ → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  fun p ↦ graphMap f ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p))

/-- The standard two-dimensional polar change of variables specializes to the actual local
graph parametrization.  It transports only base Lebesgue measure through `polarCoord.symm`;
the right-hand side is deliberately not Hausdorff or induced measure on the graph, so this does
not supply the missing codimension-one nonlinear area formula. -/
theorem lintegral_comp_polarGraphMap
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (g : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ENNReal) :
    ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * g (polarGraphMap f p) =
      ∫⁻ x : ℝ × ℝ,
        g (graphMap f ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm x)) := by
  simpa only [polarGraphMap, smul_eq_mul] using
    (lintegral_comp_polarCoord_symm (fun x : ℝ × ℝ ↦
      g (graphMap f ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm x))))

/- The global polar change-of-variables theorem also has the compact-patch form needed by an
   actual exhaustion argument.  This is an exact Euclidean Jacobian statement on the named polar
   target; it does not identify the patch with a regular end or with an induced surface measure. -/
theorem lintegral_polarCoord_symm_image_eq_of_isCompact
    {s : Set (ℝ × ℝ)} (hs : IsCompact s) (htarget : s ⊆ polarCoord.target)
    (g : ℝ × ℝ → ENNReal) :
    ∫⁻ x in polarCoord.symm '' s, g x =
      ∫⁻ p in s, ENNReal.ofReal p.1 * g (polarCoord.symm p) := by
  have hs_measurable : MeasurableSet s := hs.measurableSet
  have hinj : Set.InjOn polarCoord.symm s := by
    intro p hp q hq hpq
    exact polarCoord.symm.injOn (htarget hp) (htarget hq) hpq
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs_measurable
    (fun p hp ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) hinj g]
  apply setLIntegral_congr_fun hs_measurable
  intro p hp
  change ENNReal.ofReal |(fderivPolarCoordSymm p).det| * g (polarCoord.symm p) =
    ENNReal.ofReal p.1 * g (polarCoord.symm p)
  rw [det_fderivPolarCoordSymm, abs_of_pos (htarget hp).1]

/- Combining the preceding polar Jacobian with the volume-preserving `WithLp` product
   equivalence gives the exact restricted change of variables for the graph parametrization.  The
   target is the Cartesian base image of the patch; no surface-area or end identification is used. -/
theorem lintegral_polarGraphMap_restrict_eq_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (ℝ × ℝ)} (hs : IsCompact s)
    (htarget : s ⊆ polarCoord.target)
    (g : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ENNReal) :
    ∫⁻ p in s, ENNReal.ofReal p.1 * g (polarGraphMap f p) =
      ∫⁻ x in (fun p : ℝ × ℝ ↦
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p)) '' s,
        g (graphMap f x) := by
  let e : WithLp 2 (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have hem : MeasurableEmbedding (e.symm : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) :=
    e.symm.continuous.measurableEmbedding e.symm.injective
  have hpolar := lintegral_polarCoord_symm_image_eq_of_isCompact hs htarget
    (fun x : ℝ × ℝ ↦ g (graphMap f (e.symm x)))
  have hcart := (WithLp.volume_preserving_toLp ℝ ℝ).setLIntegral_comp_emb hem
    (fun x : WithLp 2 (ℝ × ℝ) ↦ g (graphMap f x))
    (polarCoord.symm '' s)
  calc
    ∫⁻ p in s, ENNReal.ofReal p.1 * g (polarGraphMap f p) =
        ∫⁻ x in polarCoord.symm '' s, g (graphMap f (e.symm x)) := by
      simpa [polarGraphMap, e] using hpolar.symm
    _ = ∫⁻ x in e.symm '' (polarCoord.symm '' s), g (graphMap f x) := hcart
    _ = ∫⁻ x in (fun p : ℝ × ℝ ↦ e.symm (polarCoord.symm p)) '' s,
        g (graphMap f x) := by
      rw [Set.image_image]

/-- The unit radial coordinate vector in the Euclidean plane. -/
def polarRadial (θ : ℝ) : WithLp 2 (ℝ × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (Real.cos θ, Real.sin θ)

/-- The angular coordinate vector at radius `r` in the Euclidean plane. -/
def polarAngular (r θ : ℝ) : WithLp 2 (ℝ × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (-r * Real.sin θ, r * Real.cos θ)

/-- The height of a graphical end in the displayed polar parameter.  This is a local coordinate
reading of a supplied graph height; it does not assert that an exterior graph domain is an end. -/
def polarBase (r θ : ℝ) : WithLp 2 (ℝ × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))

/-- The polar base point is continuous jointly in radius and angle.  This is only coordinate
regularity, but is needed before C² graph coefficients can be made measurable on a polar strip. -/
theorem continuous_uncurried_polarBase : Continuous (fun p : ℝ × ℝ ↦ polarBase p.1 p.2) := by
  simp only [polarBase]
  fun_prop

/- The base image of a measurable polar patch is measurable once the source is restricted to the
   genuine open polar target.  This is a carrier-level measurable-embedding fact, not an area
   formula or a statement about a geometric end. -/
theorem measurableSet_polarBase_image_of_measurableSet
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ polarCoord.target) :
    MeasurableSet ((fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s) := by
  let e := polarCoord.target.domRestrict
    (fun p : ℝ × ℝ ↦ polarBase p.1 p.2)
  let u : Set polarCoord.target := (fun p : polarCoord.target ↦ (p : ℝ × ℝ)) ⁻¹' s
  have hu : MeasurableSet u := measurable_subtype_coe hs
  have he : MeasurableEmbedding e :=
    continuous_uncurried_polarBase.continuousOn.measurableEmbedding
      polarCoord.open_target.measurableSet (by
    intro p hp q hq hpq
    apply polarCoord.symm.injOn hp hq
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.injective
    change (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm q)
    exact hpq)
  have he_image : MeasurableSet (e '' u) := he.measurableSet_image' hu
  have himage : e '' u = (fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hsub hp⟩, hp, rfl⟩
  rw [← himage]
  exact he_image

/-- A continuous graph height makes the literal polar graph parametrization continuous.  This
is the measurable-map prerequisite for pushing an explicitly defined *coordinate* measure to
its ambient graph carrier; it is not a nonlinear area formula and does not identify that
pushforward with Hausdorff or induced area. -/
theorem continuous_polarGraphMap {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : Continuous f) : Continuous (polarGraphMap f) := by
  change Continuous (fun p : ℝ × ℝ ↦ graphMap f (polarBase p.1 p.2))
  exact (continuous_graphMap hf).comp continuous_uncurried_polarBase

/-- The radial polar direction is continuous jointly in the polar pair (it ignores the radius). -/
theorem continuous_uncurried_polarRadial : Continuous (fun p : ℝ × ℝ ↦ polarRadial p.2) := by
  simp only [polarRadial]
  fun_prop

/-- The angular polar direction is continuous jointly in radius and angle. -/
theorem continuous_uncurried_polarAngular :
    Continuous (fun p : ℝ × ℝ ↦ polarAngular p.1 p.2) := by
  simp only [polarAngular]
  fun_prop

/-- Global `C²` regularity of a height makes its Hessian coefficient continuous after any two
continuous polar-direction substitutions.  This is a coordinate regularity lemma only, but it
is the direct analytic prerequisite for measurability of the graph density candidate. -/
theorem continuous_polar_iteratedFDeriv_two_apply
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {v w : ℝ × ℝ → WithLp 2 (ℝ × ℝ)}
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun p : ℝ × ℝ ↦
      iteratedFDeriv ℝ 2 f (polarBase p.1 p.2) ![v p, w p]) := by
  have hsecond : Continuous (fun x ↦ iteratedFDeriv ℝ 2 f x) :=
    hf.continuous_iteratedFDeriv'
  let curry₂ := continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin 2 ↦ WithLp 2 (ℝ × ℝ)) ℝ
  have hfirst : Continuous (fun p : ℝ × ℝ ↦ curry₂
      (iteratedFDeriv ℝ 2 f (polarBase p.1 p.2))) :=
    curry₂.continuous.comp (hsecond.comp continuous_uncurried_polarBase)
  have hone : Continuous (fun p : ℝ × ℝ ↦ (curry₂
      (iteratedFDeriv ℝ 2 f (polarBase p.1 p.2))) (v p)) := hfirst.clm_apply hv
  let curry₁ := continuousMultilinearCurryFin1 ℝ (WithLp 2 (ℝ × ℝ)) ℝ
  have hlinear : Continuous (fun p : ℝ × ℝ ↦ curry₁ ((curry₂
      (iteratedFDeriv ℝ 2 f (polarBase p.1 p.2))) (v p))) :=
    curry₁.continuous.comp hone
  have hfinal := hlinear.clm_apply hw
  simpa [curry₁, curry₂, continuousMultilinearCurryLeftEquiv_apply,
    continuousMultilinearCurryFin1_apply] using hfinal

/-- For a globally `C²` height, every substituted polar coefficient of the actual parametrized
graph second-fundamental form is continuous.  This remains an extrinsic coordinate coefficient,
not an intrinsic `II` tensor or curvature function. -/
theorem continuous_polar_graphParametricSecondFundamentalForm_apply
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {v w : ℝ × ℝ → WithLp 2 (ℝ × ℝ)}
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun p : ℝ × ℝ ↦
      graphParametricSecondFundamentalForm f (polarBase p.1 p.2) (hf.contDiffAt)
        ![v p, w p]) := by
  have hderiv : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ f (polarBase p.1 p.2)) :=
    (hf.continuous_fderiv (by norm_num)).comp continuous_uncurried_polarBase
  have hnormal : Continuous (fun p : ℝ × ℝ ↦
      graphNormalCandidate (fderiv ℝ f (polarBase p.1 p.2))) :=
    (continuous_graphNormalCandidate (E := WithLp 2 (ℝ × ℝ))).comp hderiv
  have hinv : Continuous (fun p : ℝ × ℝ ↦
      ‖graphNormalCandidate (fderiv ℝ f (polarBase p.1 p.2))‖⁻¹) :=
    (continuous_norm.comp hnormal).inv₀ fun p ↦
      ne_of_gt (norm_pos_graphNormalCandidate (fderiv ℝ f (polarBase p.1 p.2)))
  have hsecond := continuous_polar_iteratedFDeriv_two_apply hf hv hw
  refine (hinv.mul hsecond).congr ?_
  intro p
  simp only [Pi.mul_apply]
  rw [graphParametricSecondFundamentalForm_apply (hf.contDiffAt),
    inner_graphUnitNormal_iteratedFDeriv_two_graphMap (hf.contDiffAt)]

/-- The supplied polar base point has the exact `2π` angular periodicity required before a
graph height can be read on the actual additive circle.  This is only a coordinate identity: it
does not itself construct that circle field, a conformal end chart, or a harmonic transfer. -/
theorem polarBase_add_two_pi (r θ : ℝ) :
    polarBase r (θ + 2 * Real.pi) = polarBase r θ := by
  simp [polarBase, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The actual radial coordinate direction is periodic with the polar base. -/
theorem polarRadial_add_two_pi (θ : ℝ) :
    polarRadial (θ + 2 * Real.pi) = polarRadial θ := by
  simp [polarRadial, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The actual angular coordinate direction is periodic with the polar base. -/
theorem polarAngular_add_two_pi (r θ : ℝ) :
    polarAngular r (θ + 2 * Real.pi) = polarAngular r θ := by
  simp [polarAngular, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- At fixed positive or negative radius alike, the literal polar base parametrization is
continuous in its angular coordinate. -/
theorem continuous_polarBase (r : ℝ) : Continuous (fun θ ↦ polarBase r θ) := by
  simp only [polarBase]
  fun_prop

/-- The height of a graphical end in the displayed polar parameter.  This is a local coordinate
reading of a supplied graph height; it does not assert that an exterior graph domain is an end. -/
def polarHeight (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ) : ℝ :=
  f ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ)))

/-- Every supplied graph height is `2π`-periodic in the literal polar angular coordinate.
This is the coordinate periodicity needed for a future actual-circle slice, not a regular-end or
harmonicity theorem. -/
theorem polarHeight_add_two_pi (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ) :
    polarHeight f r (θ + 2 * Real.pi) = polarHeight f r θ := by
  exact congrArg f (polarBase_add_two_pi r θ)

/-- The literal residual after removing the logarithmic leading part from a polar graph height.
This is the source-shaped regular-end residual; no asymptotic bound is built into the definition. -/
def polarLogResidual (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b r θ : ℝ) : ℝ :=
  polarHeight f r θ - a * Real.log r - b

/-- The polar expression of the dipole term `⟪C,X⟫ |X|⁻²` in the regular-end expansion. -/
def polarDipole (C : ℝ × ℝ) (r θ : ℝ) : ℝ :=
  (C.1 * Real.cos θ + C.2 * Real.sin θ) / r

/-- The literal polar remainder after removing both leading terms of the paper's graph expansion. -/
def polarRegularResidual (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b : ℝ) (C : ℝ × ℝ) (r θ : ℝ) : ℝ :=
  polarLogResidual f a b r θ - polarDipole C r θ

/-- The literal leading term in the Cartesian regular-end expansion. -/
def cartesianRegularLeading (a b : ℝ) (C : ℝ × ℝ) (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  a * Real.log ‖x‖ + b +
    (C.1 * (WithLp.ofLp x).1 + C.2 * (WithLp.ofLp x).2) / ‖x‖ ^ 2

/-- The literal pair of Cartesian dipole coefficients, viewed in the Hilbert base used by the
coordinate-free dipole calculus. -/
def cartesianDipoleCoefficient (C : ℝ × ℝ) : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 C

/-- The displayed coordinate numerator is the Hilbert inner product with the literal coefficient
vector. -/
theorem inner_cartesianDipoleCoefficient (C : ℝ × ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    ⟪x, cartesianDipoleCoefficient C⟫_ℝ =
      C.1 * (WithLp.ofLp x).1 + C.2 * (WithLp.ofLp x).2 := by
  simp [cartesianDipoleCoefficient, WithLp.prod_inner_apply]

/-- The literal Cartesian leading term is exactly the sum of its logarithmic, constant, and
coordinate-free dipole components. -/
theorem cartesianRegularLeading_eq_log_add_const_add_dipole (a b : ℝ) (C : ℝ × ℝ) :
    cartesianRegularLeading a b C =
      (fun x : WithLp 2 (ℝ × ℝ) ↦ a * Real.log ‖x‖ + b) +
        fun x ↦ ⟪x, cartesianDipoleCoefficient C⟫_ℝ / ‖x‖ ^ 2 := by
  funext x
  simp only [cartesianRegularLeading, Pi.add_apply]
  rw [inner_cartesianDipoleCoefficient]

/-- The second derivative of the literal leading term decomposes exactly into the logarithmic
and dipole second derivatives. -/
theorem iteratedFDeriv_two_cartesianRegularLeading_decompose {a b : ℝ} {C : ℝ × ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (m : Fin 2 → WithLp 2 (ℝ × ℝ)) (hx : x ≠ 0) :
    iteratedFDeriv ℝ 2 (cartesianRegularLeading a b C) x m =
      a * iteratedFDeriv ℝ 2 (fun y : WithLp 2 (ℝ × ℝ) ↦ Real.log ‖y‖) x m +
        iteratedFDeriv ℝ 2
          (fun y : WithLp 2 (ℝ × ℝ) ↦ ⟪y, cartesianDipoleCoefficient C⟫_ℝ / ‖y‖ ^ 2) x m := by
  rw [cartesianRegularLeading_eq_log_add_const_add_dipole]
  have hlog : ContDiffAt ℝ 2 (fun y : WithLp 2 (ℝ × ℝ) ↦ Real.log ‖y‖) x :=
    (contDiffAt_norm ℝ hx).log (norm_ne_zero_iff.mpr hx)
  have hscale_eq : (fun y : WithLp 2 (ℝ × ℝ) ↦ a * Real.log ‖y‖) =
      (a : ℝ) • fun y : WithLp 2 (ℝ × ℝ) ↦ Real.log ‖y‖ := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
  have hscaled : ContDiffAt ℝ 2
      (fun y : WithLp 2 (ℝ × ℝ) ↦ a * Real.log ‖y‖) x := by
    rw [hscale_eq]
    exact ContDiffAt.const_smul a hlog
  have hconst : ContDiffAt ℝ 2 (fun _ : WithLp 2 (ℝ × ℝ) ↦ b) x := contDiffAt_const
  have hdip : ContDiffAt ℝ 2
      (fun y : WithLp 2 (ℝ × ℝ) ↦ ⟪y, cartesianDipoleCoefficient C⟫_ℝ / ‖y‖ ^ 2) x :=
    contDiffAt_inner_div_norm_sq hx
  change iteratedFDeriv ℝ 2
      ((fun y : WithLp 2 (ℝ × ℝ) ↦ a * Real.log ‖y‖) +
        (fun _ : WithLp 2 (ℝ × ℝ) ↦ b) +
        fun y : WithLp 2 (ℝ × ℝ) ↦ ⟪y, cartesianDipoleCoefficient C⟫_ℝ / ‖y‖ ^ 2) x m = _
  have houter := congrArg (fun T ↦ T m)
    (iteratedFDeriv_add_apply (hscaled.add hconst) hdip)
  have hsum : (fun y : WithLp 2 (ℝ × ℝ) ↦ a * Real.log ‖y‖ + b) =
      (fun y : WithLp 2 (ℝ × ℝ) ↦ a * Real.log ‖y‖) +
        (fun _ : WithLp 2 (ℝ × ℝ) ↦ b) := by
    funext y
    rfl
  rw [hsum] at houter
  have hinner := congrArg (fun T ↦ T m) (iteratedFDeriv_add_apply hscaled hconst)
  have hsmul : iteratedFDeriv ℝ 2
      (fun y : WithLp 2 (ℝ × ℝ) ↦ a * Real.log ‖y‖) x m =
      a * iteratedFDeriv ℝ 2 (fun y : WithLp 2 (ℝ × ℝ) ↦ Real.log ‖y‖) x m := by
    rw [hscale_eq, iteratedFDeriv_const_smul_apply hlog]
    simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul]
  have houter' : iteratedFDeriv ℝ 2
      ((fun y : WithLp 2 (ℝ × ℝ) ↦ a * Real.log ‖y‖) +
        (fun _ : WithLp 2 (ℝ × ℝ) ↦ b) +
        fun y : WithLp 2 (ℝ × ℝ) ↦ ⟪y, cartesianDipoleCoefficient C⟫_ℝ / ‖y‖ ^ 2) x m =
      iteratedFDeriv ℝ 2 (fun y : WithLp 2 (ℝ × ℝ) ↦ a * Real.log ‖y‖) x m +
        iteratedFDeriv ℝ 2 (fun _ : WithLp 2 (ℝ × ℝ) ↦ b) x m +
          iteratedFDeriv ℝ 2
            (fun y : WithLp 2 (ℝ × ℝ) ↦ ⟪y, cartesianDipoleCoefficient C⟫_ℝ / ‖y‖ ^ 2) x m := by
    calc
      _ = (iteratedFDeriv ℝ 2
          ((fun y : WithLp 2 (ℝ × ℝ) ↦ a * Real.log ‖y‖) +
            (fun _ : WithLp 2 (ℝ × ℝ) ↦ b)) x +
          iteratedFDeriv ℝ 2
            (fun y : WithLp 2 (ℝ × ℝ) ↦ ⟪y, cartesianDipoleCoefficient C⟫_ℝ / ‖y‖ ^ 2) x) m := by
        simpa only [Pi.add_apply] using houter
      _ = _ := by
        simp only [ContinuousLinearMap.add_apply]
        rw [hinner]
        simp only [ContinuousLinearMap.add_apply]
  rw [houter', hsmul, iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
  simp

/-- The complete literal log-plus-dipole leading term has a compiled exterior Hessian bound.
This combines only the exact Cartesian component estimates; it does not bound the paper residual
or identify an induced second fundamental form. -/
theorem abs_iteratedFDeriv_two_cartesianRegularLeading_le {a b : ℝ} {C : ℝ × ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (m : Fin 2 → WithLp 2 (ℝ × ℝ)) (hx : x ≠ 0) :
    |iteratedFDeriv ℝ 2 (cartesianRegularLeading a b C) x m| ≤
      |a| * (3 * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2) +
        14 * ‖cartesianDipoleCoefficient C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := by
  rw [iteratedFDeriv_two_cartesianRegularLeading_decompose m hx]
  calc
    |a * iteratedFDeriv ℝ 2 (fun y : WithLp 2 (ℝ × ℝ) ↦ Real.log ‖y‖) x m +
        iteratedFDeriv ℝ 2
          (fun y : WithLp 2 (ℝ × ℝ) ↦ ⟪y, cartesianDipoleCoefficient C⟫_ℝ / ‖y‖ ^ 2) x m| ≤
        |a * iteratedFDeriv ℝ 2 (fun y : WithLp 2 (ℝ × ℝ) ↦ Real.log ‖y‖) x m| +
          |iteratedFDeriv ℝ 2
            (fun y : WithLp 2 (ℝ × ℝ) ↦ ⟪y, cartesianDipoleCoefficient C⟫_ℝ / ‖y‖ ^ 2) x m| :=
      abs_add_le _ _
    _ = |a| * |iteratedFDeriv ℝ 2
        (fun y : WithLp 2 (ℝ × ℝ) ↦ Real.log ‖y‖) x m| +
          |iteratedFDeriv ℝ 2
            (fun y : WithLp 2 (ℝ × ℝ) ↦ ⟪y, cartesianDipoleCoefficient C⟫_ℝ / ‖y‖ ^ 2) x m| := by
      rw [abs_mul]
    _ ≤ |a| * (3 * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2) +
          14 * ‖cartesianDipoleCoefficient C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := by
      gcongr
      · exact abs_iteratedFDeriv_two_log_norm_apply_le m hx
      · exact abs_iteratedFDeriv_two_inner_div_norm_sq_apply_le m hx

/-- Away from the origin, the literal log-plus-dipole leading term is `C²`.  This discharges
only its regularity side condition in the residual-to-normal reduction; it supplies no decay
bound for its second derivative. -/
theorem contDiffAt_cartesianRegularLeading {a b : ℝ} {C : ℝ × ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (cartesianRegularLeading a b C) x := by
  have hnorm : ContDiffAt ℝ 2 (norm : WithLp 2 (ℝ × ℝ) → ℝ) x :=
    contDiffAt_norm ℝ hx
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hlog : ContDiffAt ℝ 2 (fun y : WithLp 2 (ℝ × ℝ) ↦ Real.log ‖y‖) x :=
    hnorm.log hnorm_ne
  have hofLp : ContDiffAt ℝ 2 (WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) x :=
    WithLp.contDiff_ofLp.contDiffAt
  have hfst : ContDiffAt ℝ 2 (fun y : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp y).1) x :=
    contDiffAt_fst.comp x hofLp
  have hsnd : ContDiffAt ℝ 2 (fun y : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp y).2) x :=
    contDiffAt_snd.comp x hofLp
  have hnum : ContDiffAt ℝ 2
      (fun y : WithLp 2 (ℝ × ℝ) ↦ C.1 * (WithLp.ofLp y).1 + C.2 * (WithLp.ofLp y).2) x :=
    (contDiffAt_const.mul hfst).add (contDiffAt_const.mul hsnd)
  have hden : ContDiffAt ℝ 2 (fun y : WithLp 2 (ℝ × ℝ) ↦ ‖y‖ ^ 2) x :=
    hnorm.pow 2
  change ContDiffAt ℝ 2
    (fun y : WithLp 2 (ℝ × ℝ) ↦
      a * Real.log ‖y‖ + b +
        (C.1 * (WithLp.ofLp y).1 + C.2 * (WithLp.ofLp y).2) / ‖y‖ ^ 2) x
  exact ((contDiffAt_const.mul hlog).add contDiffAt_const).add
    (hnum.div hden (pow_ne_zero 2 hnorm_ne))

/-- The literal Cartesian residual `R_f` in the regular-end expansion. -/
def cartesianRegularResidual (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b : ℝ) (C : ℝ × ℝ)
    (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  f x - a * Real.log ‖x‖ - b -
    (C.1 * (WithLp.ofLp x).1 + C.2 * (WithLp.ofLp x).2) / ‖x‖ ^ 2

/-- The displayed residual is exactly `f - leading`; the source's left-associated writing is
not a separate function. -/
theorem sub_cartesianRegularLeading_eq_cartesianRegularResidual
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b : ℝ) (C : ℝ × ℝ) :
    f - cartesianRegularLeading a b C = cartesianRegularResidual f a b C := by
  funext x
  simp only [Pi.sub_apply, cartesianRegularLeading, cartesianRegularResidual]
  ring

/-- The literal Cartesian residual is `C²` wherever the graph height is `C²` and the base
point is nonzero.  This supplies regularity only; the source's quantitative `O(|X|⁻⁴)` bound
for its second derivative is not inferred. -/
theorem contDiffAt_cartesianRegularResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b : ℝ} {C : ℝ × ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (cartesianRegularResidual f a b C) x := by
  rw [← sub_cartesianRegularLeading_eq_cartesianRegularResidual]
  exact hf.sub (contDiffAt_cartesianRegularLeading hx)

/-- The generic C² residual reduction applies directly to the literal Cartesian residual used
in the paper's regular-end expansion.  The C² regularity and numerical derivative bounds for
both the actual leading term and residual are still explicit inputs; no asymptotic estimate is
proved here. -/
theorem abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le_of_cartesianRegularResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b B L : ℝ} {C : ℝ × ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (hf : ContDiffAt ℝ 2 f x)
    (hleadingContDiff : ContDiffAt ℝ 2 (cartesianRegularLeading a b C) x) (m : Fin 2 → _)
    (hresidual : |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) x m| ≤ B)
    (hleading : |iteratedFDeriv ℝ 2 (cartesianRegularLeading a b C) x m| ≤ L) :
    |⟪graphUnitNormal (fderiv ℝ f x), iteratedFDeriv ℝ 2 (graphMap f) x m⟫_ℝ| ≤ B + L := by
  rw [← sub_cartesianRegularLeading_eq_cartesianRegularResidual] at hresidual
  exact abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le_of_residual_and_leading
    hf hleadingContDiff m hresidual hleading

/-- On the exterior base, the literal leading term's `C²` side condition is automatic.  Thus
the source-shaped residual consumer needs only the height's C² regularity and the two displayed
second-derivative bounds; it still proves neither of those bounds. -/
theorem abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le_of_cartesianRegularResidual_of_ne_zero
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b B L : ℝ} {C : ℝ × ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0) (m : Fin 2 → _)
    (hresidual : |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) x m| ≤ B)
    (hleading : |iteratedFDeriv ℝ 2 (cartesianRegularLeading a b C) x m| ≤ L) :
    |⟪graphUnitNormal (fderiv ℝ f x), iteratedFDeriv ℝ 2 (graphMap f) x m⟫_ℝ| ≤ B + L :=
  abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le_of_cartesianRegularResidual hf
    (contDiffAt_cartesianRegularLeading hx) m hresidual hleading

/-- The literal exterior leading Hessian estimate is an actual consumer of the source-shaped
residual-to-normal reduction.  The residual estimate remains an explicit hypothesis: this does
not establish the paper's `O(|X|⁻⁴)` remainder, a second fundamental form, or curvature. -/
theorem abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le_of_cartesianRegularResidual_leading_bound
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b B : ℝ} {C : ℝ × ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0) (m : Fin 2 → _)
    (hresidual : |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) x m| ≤ B) :
    |⟪graphUnitNormal (fderiv ℝ f x), iteratedFDeriv ℝ 2 (graphMap f) x m⟫_ℝ| ≤
      B + (|a| * (3 * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2) +
        14 * ‖cartesianDipoleCoefficient C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3) :=
  abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le_of_cartesianRegularResidual_of_ne_zero
    hf hx m hresidual (abs_iteratedFDeriv_two_cartesianRegularLeading_le m hx)

/-- The literal Cartesian residual-plus-leading estimate is available directly for the actual
parametrized graph second-fundamental form.  The residual Hessian bound is deliberately retained
as an input, so this is not yet the paper's differentiated regular-end estimate. -/
theorem abs_graphParametricSecondFundamentalForm_apply_le_of_cartesianRegularResidual_leading_bound
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b B : ℝ} {C : ℝ × ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0)
    (m : Fin 2 → WithLp 2 (ℝ × ℝ))
    (hresidual : |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) x m| ≤ B) :
    |graphParametricSecondFundamentalForm f x hf m| ≤
      B + (|a| * (3 * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2) +
        14 * ‖cartesianDipoleCoefficient C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3) := by
  rw [graphParametricSecondFundamentalForm_apply]
  exact abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le_of_cartesianRegularResidual_leading_bound
    hf hx m hresidual

/-- The dipole numerator is uniformly controlled by the coefficient's `ℓ¹` size. -/
theorem abs_polarDipole_numerator_le (C : ℝ × ℝ) (θ : ℝ) :
    |C.1 * Real.cos θ + C.2 * Real.sin θ| ≤ |C.1| + |C.2| := by
  have hcos : |Real.cos θ| ≤ 1 :=
    abs_le.2 ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hsin : |Real.sin θ| ≤ 1 :=
    abs_le.2 ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
  calc
    |C.1 * Real.cos θ + C.2 * Real.sin θ| ≤
        |C.1 * Real.cos θ| + |C.2 * Real.sin θ| := abs_add_le _ _
    _ = |C.1| * |Real.cos θ| + |C.2| * |Real.sin θ| := by rw [abs_mul, abs_mul]
    _ ≤ |C.1| * 1 + |C.2| * 1 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hcos (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hsin (abs_nonneg _))
    _ = |C.1| + |C.2| := by ring

/-- The polar dipole has its exact radial derivative away from the origin. -/
theorem hasDerivAt_polarDipole_radial (C : ℝ × ℝ) {r θ : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ polarDipole C s θ)
      (-(C.1 * Real.cos θ + C.2 * Real.sin θ) / r ^ 2) r := by
  have hnum : HasDerivAt (fun _ : ℝ ↦ C.1 * Real.cos θ + C.2 * Real.sin θ) 0 r :=
    hasDerivAt_const r _
  have hinv := hasDerivAt_inv hr
  have hmul := hnum.mul hinv
  change HasDerivAt
    (fun s : ℝ ↦ (C.1 * Real.cos θ + C.2 * Real.sin θ) * s⁻¹)
    (0 * r⁻¹ + (C.1 * Real.cos θ + C.2 * Real.sin θ) * -(r ^ 2)⁻¹) r at hmul
  convert hmul using 1
  · simp [polarDipole, div_eq_mul_inv]
  · ring

/-- At positive radius, the radial dipole derivative has the source-order `r⁻²` bound. -/
theorem abs_deriv_polarDipole_radial_le (C : ℝ × ℝ) {r θ : ℝ} (hr : 0 < r) :
    |deriv (fun s : ℝ ↦ polarDipole C s θ) r| ≤ (|C.1| + |C.2|) / r ^ 2 := by
  rw [(hasDerivAt_polarDipole_radial C hr.ne').deriv, abs_div, abs_neg,
    abs_of_pos (sq_pos_of_pos hr)]
  exact div_le_div_of_nonneg_right (abs_polarDipole_numerator_le C θ)
    (le_of_lt (sq_pos_of_pos hr))

/-- The polar dipole has its exact angular derivative. -/
theorem hasDerivAt_polarDipole_angular (C : ℝ × ℝ) {r θ : ℝ} :
    HasDerivAt (fun s : ℝ ↦ polarDipole C r s)
      ((-C.1 * Real.sin θ + C.2 * Real.cos θ) / r) θ := by
  have hcos := (Real.hasDerivAt_cos θ).const_mul C.1
  have hsin := (Real.hasDerivAt_sin θ).const_mul C.2
  have hnum := hcos.add hsin
  have hdiv := hnum.div_const r
  simpa [polarDipole, mul_add, add_mul, sub_eq_add_neg] using hdiv

/-- The angular dipole numerator has the same uniform coefficient bound. -/
theorem abs_polarDipole_angular_numerator_le (C : ℝ × ℝ) (θ : ℝ) :
    |-C.1 * Real.sin θ + C.2 * Real.cos θ| ≤ |C.1| + |C.2| := by
  calc
    |-C.1 * Real.sin θ + C.2 * Real.cos θ| =
        |C.2 * Real.cos θ + (-C.1) * Real.sin θ| := by ring
    _ ≤ |C.2| + |-C.1| := abs_polarDipole_numerator_le (C.2, -C.1) θ
    _ = |C.1| + |C.2| := by simp [add_comm]

/-- At positive radius, the angular dipole derivative has the source-order `r⁻¹` bound. -/
theorem abs_deriv_polarDipole_angular_le (C : ℝ × ℝ) {r θ : ℝ} (hr : 0 < r) :
    |deriv (fun s : ℝ ↦ polarDipole C r s) θ| ≤ (|C.1| + |C.2|) / r := by
  rw [(hasDerivAt_polarDipole_angular C).deriv, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right (abs_polarDipole_angular_numerator_le C θ) (le_of_lt hr)

/-- A Fréchet derivative of the graph height gives the actual radial derivative of its polar
reading.  This is the chain-rule bridge needed to use the differentiated logarithmic regular-end
expansion in the already proved metric estimates. -/
theorem hasDerivAt_polarHeight_radial
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ : ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ)))) :
    HasDerivAt (fun s : ℝ ↦ polarHeight f s θ) (f' (polarRadial θ)) r := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s, θ)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
  have h := (hf.comp r
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp r
      ((hasFDerivAt_polarCoord_symm (r, θ)).comp r hline.hasFDerivAt))).hasDerivAt
  simpa [polarHeight, polarRadial, Function.comp_def, ContinuousLinearMap.comp_apply,
    fderivPolarCoordSymm] using h

/-- Differentiating a logarithmic radial leading term separates its exact `a/r` contribution
from the residual derivative.  The residual may include the paper's `r⁻¹` angular term and the
smaller regular-end error; no bound on it is hidden in this identity. -/
theorem deriv_log_leading_add_residual
    {F R : ℝ → ℝ} {a b r : ℝ} (hr : 0 < r) (hR : DifferentiableAt ℝ R r)
    (hF : F = fun s ↦ a * Real.log s + b + R s) :
    deriv F r = a / r + deriv R r := by
  rw [hF]
  have hlog : HasDerivAt (fun s : ℝ ↦ a * Real.log s + b) (a / r) r := by
    simpa [div_eq_mul_inv] using
      ((Real.hasDerivAt_log (ne_of_gt hr)).const_mul a).const_add b
  have hsplit : (fun s : ℝ ↦ a * Real.log s + b + R s) =
      (fun s ↦ a * Real.log s + b) + R := by
    rfl
  rw [hsplit, deriv_add hlog.differentiableAt hR]
  rw [hlog.deriv]

/-- A differentiated logarithmic polar-height expansion produces precisely the radial
derivative remainder used in the regular graph metric estimates.  This is local calculus only:
the equality and residual bound must still be supplied by the paper's regular-end hypothesis. -/
theorem abs_radial_deriv_sub_log_le_of_polarHeight_residual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    {R : ℝ → ℝ} {a b r θ B : ℝ} (hr : 0 < r)
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hheight : (fun s : ℝ ↦ polarHeight f s θ) = fun s ↦ a * Real.log s + b + R s)
    (hR : DifferentiableAt ℝ R r)
    (hres : |deriv R r| ≤ B / r ^ 2) :
    |f' (polarRadial θ) - a / r| ≤ B / r ^ 2 := by
  have hpolar := hasDerivAt_polarHeight_radial hf
  have hderiv : deriv (fun s : ℝ ↦ polarHeight f s θ) r = f' (polarRadial θ) := hpolar.deriv
  calc
    |f' (polarRadial θ) - a / r| =
        |deriv (fun s : ℝ ↦ polarHeight f s θ) r - a / r| := by rw [hderiv]
    _ = |deriv R r| := by
      rw [deriv_log_leading_add_residual hr hR hheight]
      congr 1
      ring
    _ ≤ B / r ^ 2 := hres

/-- A Fréchet derivative of the graph height gives the actual angular derivative of its polar
reading.  Together with the radial theorem, this is the direct local chain-rule link from polar
regular-end expansions to the two derivative inputs of the graph metric formula. -/
theorem hasDerivAt_polarHeight_angular
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ : ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ)))) :
    HasDerivAt (fun s : ℝ ↦ polarHeight f r s) (f' (polarAngular r θ)) θ := by
  have hline : HasDerivAt (fun s : ℝ ↦ (r, s)) (0, 1) θ :=
    (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
  have h := (hf.comp θ
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp θ
      ((hasFDerivAt_polarCoord_symm (r, θ)).comp θ hline.hasFDerivAt))).hasDerivAt
  simpa [polarHeight, polarAngular, Function.comp_def, ContinuousLinearMap.comp_apply,
    fderivPolarCoordSymm] using h

/-- The angular derivative of a logarithmic polar-height expansion is exactly the derivative of
its angular residual.  The paper's `r⁻¹` angular term and smaller error are retained inside that
residual; their decay is an explicit premise, not a conclusion of this identity. -/
theorem abs_angular_deriv_le_of_polarHeight_residual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    {R : ℝ → ℝ} {a b r θ C : ℝ}
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hheight : (fun s : ℝ ↦ polarHeight f r s) = fun s ↦ a * Real.log r + b + R s)
    (hR : DifferentiableAt ℝ R θ)
    (hres : |deriv R θ| ≤ C / r) :
    |f' (polarAngular r θ)| ≤ C / r := by
  have hpolar := hasDerivAt_polarHeight_angular hf
  have hderiv : deriv (fun s : ℝ ↦ polarHeight f r s) θ = f' (polarAngular r θ) := hpolar.deriv
  have hconst : HasDerivAt (fun _ : ℝ ↦ a * Real.log r + b) 0 θ :=
    hasDerivAt_const θ _
  have hsplit : (fun s : ℝ ↦ a * Real.log r + b + R s) =
      (fun _ ↦ a * Real.log r + b) + R := by
    rfl
  calc
    |f' (polarAngular r θ)| = |deriv (fun s : ℝ ↦ polarHeight f r s) θ| := by rw [hderiv]
    _ = |deriv R θ| := by
      rw [hheight, hsplit, deriv_add hconst.differentiableAt hR, hconst.deriv, zero_add]
    _ ≤ C / r := hres

/-- The radial derivative of the literal polar logarithmic residual is exactly the radial graph
derivative minus `a/r`.  This derives the metric-input quantity directly from the paper-shaped
residual, without choosing an auxiliary residual extension beyond the point under consideration. -/
theorem hasDerivAt_polarLogResidual_radial
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ a b : ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 0 < r)
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ)))) :
    HasDerivAt (fun s : ℝ ↦ polarLogResidual f a b s θ)
      (f' (polarRadial θ) - a / r) r := by
  have hlog : HasDerivAt (fun s : ℝ ↦ a * Real.log s) (a / r) r := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log (ne_of_gt hr)).const_mul a
  simpa [polarLogResidual, sub_eq_add_neg] using
    ((hasDerivAt_polarHeight_radial hf).sub hlog).sub_const b

/-- The full source-shaped polar residual has the expected radial derivative. -/
theorem hasDerivAt_polarRegularResidual_radial
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b r θ : ℝ} {C : ℝ × ℝ}
    {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 0 < r)
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ)))) :
    HasDerivAt (fun s : ℝ ↦ polarRegularResidual f a b C s θ)
      ((f' (polarRadial θ) - a / r) -
        (-(C.1 * Real.cos θ + C.2 * Real.sin θ) / r ^ 2)) r := by
  have hlog := hasDerivAt_polarLogResidual_radial
    (f := f) (a := a) (b := b) (θ := θ) (f' := f') hr hf
  have hdip := hasDerivAt_polarDipole_radial C (r := r) (θ := θ) hr.ne'
  have hderiv := hlog.sub hdip
  change HasDerivAt
    (fun s : ℝ ↦ polarLogResidual f a b s θ - polarDipole C s θ) _ r at hderiv
  simpa [polarRegularResidual] using hderiv

/-- A derivative bound on the literal radial logarithmic residual is exactly the radial derivative
remainder needed by the existing graph metric estimates. -/
theorem abs_radial_deriv_sub_log_le_of_polarLogResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ a b B : ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 0 < r)
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hres : |deriv (fun s : ℝ ↦ polarLogResidual f a b s θ) r| ≤ B / r ^ 2) :
    |f' (polarRadial θ) - a / r| ≤ B / r ^ 2 := by
  rw [(hasDerivAt_polarLogResidual_radial hr hf).deriv] at hres
  exact hres

/-- A source-order radial bound for the full regular-end remainder supplies the `r⁻²` graph
derivative remainder required by the metric bridge.  The coefficient constant is explicit. -/
theorem abs_radial_deriv_sub_log_le_of_polarRegularResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ a b A : ℝ} {C : ℝ × ℝ}
    {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 1 ≤ r) (hA : 0 ≤ A)
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hres : |deriv (fun s : ℝ ↦ polarRegularResidual f a b C s θ) r| ≤ A / r ^ 3) :
    |f' (polarRadial θ) - a / r| ≤ (A + |C.1| + |C.2|) / r ^ 2 := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlog := (hasDerivAt_polarLogResidual_radial
    (f := f) (a := a) (b := b) (θ := θ) (f' := f') hr0 hf).deriv
  have hregular := (hasDerivAt_polarRegularResidual_radial
    (f := f) (a := a) (b := b) (C := C) (θ := θ) (f' := f') hr0 hf).deriv
  have hdip := (hasDerivAt_polarDipole_radial C (r := r) (θ := θ) hr0.ne').deriv
  have hsplit : deriv (fun s : ℝ ↦ polarLogResidual f a b s θ) r =
      deriv (fun s : ℝ ↦ polarRegularResidual f a b C s θ) r +
        deriv (fun s : ℝ ↦ polarDipole C s θ) r := by
    rw [hlog, hregular, hdip]
    ring
  have hdip_bound := abs_deriv_polarDipole_radial_le C (θ := θ) hr0
  have hpow : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ hr (by norm_num)
  have hAdiv : A / r ^ 3 ≤ A / r ^ 2 :=
    div_le_div_of_nonneg_left hA (pow_pos hr0 2) hpow
  calc
    |f' (polarRadial θ) - a / r| =
        |deriv (fun s : ℝ ↦ polarLogResidual f a b s θ) r| := by rw [hlog]
    _ = |deriv (fun s : ℝ ↦ polarRegularResidual f a b C s θ) r +
        deriv (fun s : ℝ ↦ polarDipole C s θ) r| := by rw [hsplit]
    _ ≤ |deriv (fun s : ℝ ↦ polarRegularResidual f a b C s θ) r| +
        |deriv (fun s : ℝ ↦ polarDipole C s θ) r| := abs_add_le _ _
    _ ≤ A / r ^ 3 + (|C.1| + |C.2|) / r ^ 2 := add_le_add hres hdip_bound
    _ ≤ A / r ^ 2 + (|C.1| + |C.2|) / r ^ 2 := add_le_add hAdiv le_rfl
    _ = (A + |C.1| + |C.2|) / r ^ 2 := by
      rw [← add_div]
      ring

/-- The angular derivative of the literal polar logarithmic residual is the angular graph
derivative, since the logarithmic leading part is constant on each polar circle. -/
theorem hasDerivAt_polarLogResidual_angular
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ a b : ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ)))) :
    HasDerivAt (fun s : ℝ ↦ polarLogResidual f a b r s) (f' (polarAngular r θ)) θ := by
  simpa [polarLogResidual, sub_eq_add_neg] using
    (hasDerivAt_polarHeight_angular hf).sub_const (a * Real.log r + b)

/-- The full source-shaped polar residual has the expected angular derivative. -/
theorem hasDerivAt_polarRegularResidual_angular
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ a b : ℝ} {C : ℝ × ℝ}
    {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ)))) :
    HasDerivAt (fun s : ℝ ↦ polarRegularResidual f a b C r s)
      (f' (polarAngular r θ) -
        ((-C.1 * Real.sin θ + C.2 * Real.cos θ) / r)) θ := by
  have hlog := hasDerivAt_polarLogResidual_angular
    (f := f) (r := r) (a := a) (b := b) (f' := f') hf
  have hdip := hasDerivAt_polarDipole_angular C (r := r) (θ := θ)
  have hderiv := hlog.sub hdip
  change HasDerivAt
    (fun s : ℝ ↦ polarLogResidual f a b r s - polarDipole C r s) _ θ at hderiv
  simpa [polarRegularResidual] using hderiv

/-- A derivative bound on the literal angular logarithmic residual is exactly the angular
derivative remainder used by the graph metric estimates. -/
theorem abs_angular_deriv_le_of_polarLogResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ a b C : ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hres : |deriv (fun s : ℝ ↦ polarLogResidual f a b r s) θ| ≤ C / r) :
    |f' (polarAngular r θ)| ≤ C / r := by
  rw [(hasDerivAt_polarLogResidual_angular hf).deriv] at hres
  exact hres

/-- A source-order angular bound for the full regular-end remainder supplies the `r⁻¹` graph
derivative remainder required by the angular and mixed metric bridges. -/
theorem abs_angular_deriv_le_of_polarRegularResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ a b A : ℝ} {C : ℝ × ℝ}
    {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 1 ≤ r) (hA : 0 ≤ A)
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hres : |deriv (fun s : ℝ ↦ polarRegularResidual f a b C r s) θ| ≤ A / r ^ 2) :
    |f' (polarAngular r θ)| ≤ (A + |C.1| + |C.2|) / r := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlog := (hasDerivAt_polarLogResidual_angular
    (f := f) (r := r) (a := a) (b := b) (f' := f') hf).deriv
  have hregular := (hasDerivAt_polarRegularResidual_angular
    (f := f) (r := r) (a := a) (b := b) (C := C) (f' := f') hf).deriv
  have hdip := (hasDerivAt_polarDipole_angular C (r := r) (θ := θ)).deriv
  have hsplit : deriv (fun s : ℝ ↦ polarLogResidual f a b r s) θ =
      deriv (fun s : ℝ ↦ polarRegularResidual f a b C r s) θ +
        deriv (fun s : ℝ ↦ polarDipole C r s) θ := by
    rw [hlog, hregular, hdip]
    ring
  have hdip_bound := abs_deriv_polarDipole_angular_le C (θ := θ) hr0
  have hpow : r ≤ r ^ 2 := by
    nlinarith [mul_nonneg (le_trans zero_le_one hr) (sub_nonneg.mpr hr)]
  have hAdiv : A / r ^ 2 ≤ A / r :=
    div_le_div_of_nonneg_left hA hr0 hpow
  calc
    |f' (polarAngular r θ)| =
        |deriv (fun s : ℝ ↦ polarLogResidual f a b r s) θ| := by rw [hlog]
    _ = |deriv (fun s : ℝ ↦ polarRegularResidual f a b C r s) θ +
        deriv (fun s : ℝ ↦ polarDipole C r s) θ| := by rw [hsplit]
    _ ≤ |deriv (fun s : ℝ ↦ polarRegularResidual f a b C r s) θ| +
        |deriv (fun s : ℝ ↦ polarDipole C r s) θ| := abs_add_le _ _
    _ ≤ A / r ^ 2 + (|C.1| + |C.2|) / r := add_le_add hres hdip_bound
    _ ≤ A / r + (|C.1| + |C.2|) / r := add_le_add hAdiv le_rfl
    _ = (A + |C.1| + |C.2|) / r := by
      rw [← add_div]
      ring

/-- On the standard polar-coordinate target `(0,∞) × (-π,π)`, the local graph parametrization
is injective.  This is only a coordinate-domain statement, not an assertion that the paper's
geometric end has been constructed. -/
theorem polarGraphMap_injOn (f : WithLp 2 (ℝ × ℝ) → ℝ) :
    Set.InjOn (polarGraphMap f) polarCoord.target := by
  intro p hp q hq hpq
  apply polarCoord.symm.injOn hp hq
  apply WithLp.toLp_injective 2
  apply graphMap_injective f
  simpa [polarGraphMap] using hpq

/-- The polar graph parametrization restricted to Mathlib's open polar target is a measurable
   embedding.  This is the measurable carrier prerequisite for a future polar change-of-variables
   or area proof; it does not identify the image with induced or Hausdorff surface area. -/
theorem measurableEmbedding_polarGraphMap_target
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f) :
    MeasurableEmbedding (polarCoord.target.domRestrict (polarGraphMap f)) :=
  (continuous_polarGraphMap hf).continuousOn.measurableEmbedding
    polarCoord.open_target.measurableSet (polarGraphMap_injOn f)

/-- A measurable source patch contained in the open polar target has measurable ambient graph image.
This is a carrier-level consequence of the preceding embedding theorem, not an area formula. -/
theorem measurableSet_polarGraphMap_image_of_measurableSet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (hsub : s ⊆ polarCoord.target) :
    MeasurableSet (polarGraphMap f '' s) := by
  let e := polarCoord.target.domRestrict (polarGraphMap f)
  let u : Set polarCoord.target := (fun p : polarCoord.target ↦ (p : ℝ × ℝ)) ⁻¹' s
  have hu : MeasurableSet u := measurable_subtype_coe hs
  have he : MeasurableSet (e '' u) :=
    (measurableEmbedding_polarGraphMap_target hf).measurableSet_image' hu
  have himage : e '' u = polarGraphMap f '' s := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hsub hp⟩, hp, rfl⟩
  rw [← himage]
  exact he

/-- Intersecting an arbitrary measurable source set with the open polar target gives a
measurable ambient graph image. This packages the target side-condition for patch arguments. -/
theorem measurableSet_polarGraphMap_image_inter_target_of_measurableSet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) :
    MeasurableSet (polarGraphMap f '' (s ∩ polarCoord.target)) :=
  measurableSet_polarGraphMap_image_of_measurableSet hf
    (hs.inter polarCoord.open_target.measurableSet) Set.inter_subset_right

/-- The Euclidean polar base point recovered from an ambient point in the local graph model. -/
def polarGraphBasePoint : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ℝ × ℝ :=
  fun z => WithLp.ofLp ((WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ) z).1

theorem polarGraphBasePoint_polarGraphMap (f : WithLp 2 (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) :
    polarGraphBasePoint (polarGraphMap f p) = polarCoord.symm p := by
  simp [polarGraphBasePoint, polarGraphMap, graphMap]

/-- The inverse polar-coordinate candidate recovered from the ambient base point. -/
def polarGraphParameter : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ℝ × ℝ :=
  fun z => polarCoord (polarGraphBasePoint z)

/-- On Mathlib's standard polar domain, `polarGraphParameter` recovers the graph parameter
exactly.  It is a local coordinate-recovery result, not a construction of the paper's end. -/
theorem polarGraphParameter_polarGraphMap (f : WithLp 2 (ℝ × ℝ) → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ polarCoord.target) : polarGraphParameter (polarGraphMap f p) = p := by
  rw [polarGraphParameter, polarGraphBasePoint_polarGraphMap, polarCoord.right_inv hp]

/-- The fixed-radius local polar graph parametrization has matching endpoints on the standard
angular traversal.  This is only a closed local loop in the graph model, not the paper's end cut. -/
theorem polarGraphMap_neg_pi_eq_pi (f : WithLp 2 (ℝ × ℝ) → ℝ) (r : ℝ) :
    polarGraphMap f (r, 0 - Real.pi) = polarGraphMap f (r, Real.pi) := by
  simp [polarGraphMap, polarCoord]

/-- The fixed-radius graph parametrization is genuinely `2π`-periodic, not merely equal at one
choice of interval endpoints.  This is still a local graph-coordinate identity; it does not
construct a paper end or identify the resulting circle with a geometric exhaustion cut. -/
theorem polarGraphMap_add_two_pi (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ) :
    polarGraphMap f (r, θ + 2 * Real.pi) = polarGraphMap f (r, θ) := by
  change graphMap f (polarBase r (θ + 2 * Real.pi)) = graphMap f (polarBase r θ)
  rw [polarBase_add_two_pi]

/-- The actual local graph traversal has exactly the additive-circle period. -/
theorem polarGraphMap_angular_periodic (f : WithLp 2 (ℝ × ℝ) → ℝ) (r : ℝ) :
    Function.Periodic (fun θ ↦ polarGraphMap f (r, θ)) (2 * Real.pi) :=
  fun θ ↦ polarGraphMap_add_two_pi f r θ

/-- The fixed-radius local graph traversal descended to the actual compact angular circle.  It
is a quotient of a supplied graph coordinate, not a construction of a cross-section of the
paper surface, its induced length, or `ExhaustionSetup.cutLen`. -/
def polarGraphCircle (f : WithLp 2 (ℝ × ℝ) → ℝ) (r : ℝ) :
    AddCircle (2 * Real.pi) → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  (polarGraphMap_angular_periodic f r).lift

/-- The actual graph parametrization on the radial coordinate times the angular quotient.  It is
defined from the graph map, rather than postulating an abstract annular end; no induced metric or
surface measure is attached to this source-level cylinder. -/
def polarGraphCylinderMap (f : WithLp 2 (ℝ × ℝ) → ℝ) :
    ℝ × AddCircle (2 * Real.pi) → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  fun p ↦ polarGraphCircle f p.1 p.2

/-- A continuous graph height gives a jointly continuous graph-cylinder map.  The proof descends
the literal continuous polar graph parametrization through the open angular quotient; this remains
a source-level topological statement and does not construct a conformal chart or induced metric. -/
theorem continuous_polarGraphCylinderMap {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : Continuous f) : Continuous (polarGraphCylinderMap f) := by
  rw [← (IsOpenQuotientMap.id.prodMap
    QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff]
  change Continuous (fun p : ℝ × ℝ ↦ graphMap f (polarBase p.1 p.2))
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ
  change Continuous (fun p : ℝ × ℝ ↦ e.symm
    (polarBase p.1 p.2, f (polarBase p.1 p.2)))
  apply e.symm.toHomeomorph.continuous.comp
  exact continuous_uncurried_polarBase.prodMk
    (hf.comp continuous_uncurried_polarBase)

/-- Pulling the descended local graph circle back to a real angular representative recovers the
literal polar graph parametrization. -/
theorem polarGraphCircle_coe (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ) :
    polarGraphCircle f r (θ : AddCircle (2 * Real.pi)) = polarGraphMap f (r, θ) := by
  exact (polarGraphMap_angular_periodic f r).lift_coe θ

/-- A continuous supplied graph height gives a continuous map from the actual compact angular
circle to its local graph image.  This supplies only a source-level circle carrier, not an
embedded regular end, a geometric cut, field 5 `q`, or an exhaustion decay theorem. -/
theorem continuous_polarGraphCircle {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : Continuous f) (r : ℝ) : Continuous (polarGraphCircle f r) := by
  apply continuous_coinduced_dom.mpr
  have hgraph : Continuous (fun θ : ℝ ↦ polarGraphMap f (r, θ)) := by
    change Continuous (fun θ : ℝ ↦ graphMap f (polarBase r θ))
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ
    change Continuous (fun θ : ℝ ↦ e.symm (polarBase r θ, f (polarBase r θ)))
    apply e.symm.toHomeomorph.continuous.comp
    exact (continuous_polarBase r).prodMk (hf.comp (continuous_polarBase r))
  have hpull : polarGraphCircle f r ∘
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
        ℝ → AddCircle (2 * Real.pi)) = fun θ ↦ polarGraphMap f (r, θ) := by
    funext θ
    change polarGraphCircle f r (θ : AddCircle (2 * Real.pi)) = _
    exact polarGraphCircle_coe f r θ
  change Continuous (polarGraphCircle f r ∘
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
      ℝ → AddCircle (2 * Real.pi)))
  rw [hpull]
  exact hgraph

/-- The image of the continuous local graph circle is compact.  This is a topological carrier
for one fixed-radius local graph traversal only: it is not identified with a paper end cut, an
induced Riemannian submanifold, its length, or any `ExhaustionSetup` datum. -/
theorem isCompact_range_polarGraphCircle {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : Continuous f) (r : ℝ) : IsCompact (Set.range (polarGraphCircle f r)) := by
  exact isCompact_range (continuous_polarGraphCircle hf r)

/-- At positive radius, the descended local graph circle is injective.  The proof uses only the
planar component of the graph and the faithful complex realization of the additive circle.  Thus
this makes the local graph traversal an embedded compact circle in ambient Euclidean space, but
does not identify that circle with a cut of the paper surface or equip it with the induced
Riemannian length. -/
theorem polarGraphCircle_injective (f : WithLp 2 (ℝ × ℝ) → ℝ) {r : ℝ} (hr : 0 < r) :
    Function.Injective (polarGraphCircle f r) := by
  intro x y hxy
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective y
  apply AddCircle.injective_toCircle circleFact.elim.ne'
  apply Subtype.ext
  rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk, Circle.coe_exp, Circle.coe_exp]
  have hbase := congrArg graphBaseProjection hxy
  rw [polarGraphCircle_coe, polarGraphCircle_coe] at hbase
  change graphBaseProjection (graphMap f (polarBase r θ)) =
    graphBaseProjection (graphMap f (polarBase r φ)) at hbase
  rw [graphBaseProjection_graphMap,
    graphBaseProjection_graphMap] at hbase
  have hcoord := congrArg (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) hbase
  change (r * Real.cos θ, r * Real.sin θ) = (r * Real.cos φ, r * Real.sin φ) at hcoord
  have hcos : Real.cos θ = Real.cos φ := by
    exact (mul_left_cancel₀ hr.ne' (congrArg Prod.fst hcoord))
  have hsin : Real.sin θ = Real.sin φ := by
    exact (mul_left_cancel₀ hr.ne' (congrArg Prod.snd hcoord))
  have hangle : θ = (2 * Real.pi / (2 * Real.pi)) * θ := by field_simp
  have hangle' : φ = (2 * Real.pi / (2 * Real.pi)) * φ := by field_simp
  rw [← hangle, ← hangle']
  rw [Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [congrArg Complex.ofReal hcos, congrArg Complex.ofReal hsin]

/-- A continuous graph height therefore realizes every positive-radius local angular traversal
as an embedded compact circle in ambient Euclidean space.  This is still a graph-model topology
statement: it supplies neither a paper-surface end identification nor any cut-length,
conformal-Laplacian, field-5, or exhaustion-decay transfer. -/
theorem isClosedEmbedding_polarGraphCircle {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    Topology.IsClosedEmbedding (polarGraphCircle f r) :=
  (continuous_polarGraphCircle hf r).isClosedEmbedding (polarGraphCircle_injective f hr)

/-- Away from the identified angular endpoints, a positive-radius local polar graph traversal is
injective.  This is a fact about the local graph model only, not an embedded paper end. -/
theorem polarGraphMap_angular_injOn (f : WithLp 2 (ℝ × ℝ) → ℝ) {r : ℝ} (hr : 0 < r) :
    Set.InjOn (fun θ ↦ polarGraphMap f (r, θ)) (Set.Ioo (0 - Real.pi) Real.pi) := by
  intro θ hθ φ hφ h
  have hp : (r, θ) ∈ polarCoord.target := ⟨hr, by simpa only [zero_sub] using hθ⟩
  have hq : (r, φ) ∈ polarCoord.target := ⟨hr, by simpa only [zero_sub] using hφ⟩
  exact congrArg Prod.snd (polarGraphMap_injOn f hp hq h)

/-- The chain-rule derivative candidate for `polarGraphMap`. -/
def polarGraphDifferential (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  (graphDifferential f').comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
      (fderivPolarCoordSymm p))

/-- The same actual polar graph differential with its coordinate domain equipped with the
Euclidean `L²` inner-product structure.  This is a transport of the proved differential, not a
new parametrization or an area formula; it supplies the exact domain required by `normDet`. -/
def polarGraphDifferentialL2 (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  (polarGraphDifferential f' p).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toContinuousLinearMap

/-- The literal radial and angular coordinate vectors, transported to the Euclidean `L²`
coordinate source, form a two-element orthonormal basis.  Naming this basis allows the standard
Gram-determinant theorem to compute the actual tangent area factor without introducing a surface
measure or a nonlinear change-of-variables claim. -/
noncomputable def polarCoordinateOrthonormalBasis :
    OrthonormalBasis (Fin 2) ℝ (WithLp 2 (ℝ × ℝ)) :=
  ((OrthonormalBasis.singleton (Fin 1) ℝ).prod
    (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex
    (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)

/-- The first named polar-coordinate basis vector is the transported radial coordinate vector. -/
theorem polarCoordinateOrthonormalBasis_zero :
    polarCoordinateOrthonormalBasis 0 = WithLp.toLp 2 (1, 0) := by
  unfold polarCoordinateOrthonormalBasis
  rw [OrthonormalBasis.reindex_apply]
  rw [show (0 : Fin 2) = Fin.castAdd 1 0 by rfl,
    finSumFinEquiv_symm_apply_castAdd]
  simp

/-- The second named polar-coordinate basis vector is the transported angular coordinate vector. -/
theorem polarCoordinateOrthonormalBasis_one :
    polarCoordinateOrthonormalBasis 1 = WithLp.toLp 2 (0, 1) := by
  unfold polarCoordinateOrthonormalBasis
  rw [OrthonormalBasis.reindex_apply]
  rw [show (1 : Fin 2) = Fin.last 1 by rfl, finSumFinEquiv_symm_last]
  simp

/-- The polar radial vector is the usual rotation of the named Cartesian basis. -/
theorem polarRadial_eq_cos_smul_basis_add_sin_smul_basis (θ : ℝ) :
    polarRadial θ = Real.cos θ • polarCoordinateOrthonormalBasis 0 +
      Real.sin θ • polarCoordinateOrthonormalBasis 1 := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  apply e.injective
  simp [e, polarRadial, polarCoordinateOrthonormalBasis_zero,
    polarCoordinateOrthonormalBasis_one,
    WithLp.prodContinuousLinearEquiv_symm_apply]

/-- The polar angular vector is the radius-scaled quarter-turn of the named Cartesian basis. -/
theorem polarAngular_eq_neg_r_sin_smul_basis_add_r_cos_smul_basis (r θ : ℝ) :
    polarAngular r θ = (-r * Real.sin θ) • polarCoordinateOrthonormalBasis 0 +
      (r * Real.cos θ) • polarCoordinateOrthonormalBasis 1 := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  apply e.injective
  simp [e, polarAngular, polarCoordinateOrthonormalBasis_zero,
    polarCoordinateOrthonormalBasis_one,
    WithLp.prodContinuousLinearEquiv_symm_apply]

/-- The actual polar graph parametrization with its source equipped with the Euclidean `L²`
structure.  This is definitionally the same graph map after the explicit coordinate equivalence,
not a replacement end model. -/
def polarGraphMapL2 (f : WithLp 2 (ℝ × ℝ) → ℝ) :
    WithLp 2 (ℝ × ℝ) → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  polarGraphMap f ∘ (WithLp.linearEquiv 2 ℝ (ℝ × ℝ))

/-- Evaluating the transported `L²` differential on a literal coordinate vector recovers the
actual polar graph differential exactly. -/
theorem polarGraphDifferentialL2_apply_toLp
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (p v : ℝ × ℝ) :
    polarGraphDifferentialL2 f' p (WithLp.toLp 2 v) = polarGraphDifferential f' p v := by
  rfl

/-- The local polar graph parametrization has the displayed chain-rule derivative whenever the
graph height is differentiable at the actual polar base point.  No exterior domain, injectivity,
or regular-end asymptotic is smuggled into this local statement. -/
theorem hasFDerivAt_polarGraphMap
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {p : ℝ × ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p))) :
    HasFDerivAt (polarGraphMap f) (polarGraphDifferential f' p) p := by
  exact (hasFDerivAt_graphMap hf).comp p
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p
      (hasFDerivAt_polarCoord_symm p))

/-- The transported differential is the genuine derivative of the `L²`-source graph
parametrization.  It still supplies no nonlinear area formula or induced surface measure. -/
theorem hasFDerivAt_polarGraphMapL2
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {p : ℝ × ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p))) :
    HasFDerivAt (polarGraphMapL2 f) (polarGraphDifferentialL2 f' p) (WithLp.toLp 2 p) := by
  exact (hasFDerivAt_polarGraphMap hf).comp (WithLp.toLp 2 p)
    (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toContinuousLinearMap.hasFDerivAt

/-- A genuinely supplied derivative field of the graph height gives the tangent of the angular
polar-graph parametrization.  The result does not identify a paper regular end or integrate this
speed to a geometric cut length. -/
theorem hasDerivAt_polarGraphMap_angular
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ : ℝ}
    {f' : ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : ∀ u, HasFDerivAt f (f' u)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, u)))) :
    HasDerivAt (fun u : ℝ ↦ polarGraphMap f (r, u))
      (polarGraphDifferential (f' θ) (r, θ) (0, 1)) θ := by
  have hline : HasDerivAt (fun u : ℝ ↦ (r, u)) (0, 1) θ :=
    (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
  have h := ((hasFDerivAt_polarGraphMap (hf θ)).comp θ hline.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using h

/-- The fixed-radius angular local-graph parametrization is continuous when its supplied
derivative field differentiates the graph height along the traversal. -/
theorem continuous_polarGraphMap_angular
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r : ℝ}
    {f' : ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : ∀ u, HasFDerivAt f (f' u)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, u)))) :
    Continuous fun u : ℝ ↦ polarGraphMap f (r, u) := by
  rw [continuous_iff_continuousAt]
  intro u
  exact (hasDerivAt_polarGraphMap_angular hf).continuousAt

/-- The pullback of the ambient Euclidean inner product along the graph differential. -/
def graphPullbackMetric (f' : E →L[ℝ] ℝ) (v w : E) : ℝ :=
  ⟪graphDifferential f' v, graphDifferential f' w⟫_ℝ

/-- The graph pullback metric is the base metric plus the `Df ⊗ Df` term. -/
theorem graphPullbackMetric_apply (f' : E →L[ℝ] ℝ) (v w : E) :
    graphPullbackMetric f' v w = ⟪v, w⟫_ℝ + f' v * f' w := by
  simp [graphPullbackMetric, graphDifferential, WithLp.prod_inner_apply]
  ring

/-- In the literal Cartesian orthonormal coordinates of the planar graph domain, the determinant
of the graph pullback metric is `1 + |Df(e₁)|² + |Df(e₂)|²`.  This is the pointwise density that
a future nonlinear graph area formula must use; no change-of-variables or Hausdorff equality is
asserted here. -/
theorem graphPullbackMetric_cartesian_det
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :
    graphPullbackMetric f' (polarCoordinateOrthonormalBasis 0)
        (polarCoordinateOrthonormalBasis 0) *
      graphPullbackMetric f' (polarCoordinateOrthonormalBasis 1)
        (polarCoordinateOrthonormalBasis 1) -
      graphPullbackMetric f' (polarCoordinateOrthonormalBasis 0)
        (polarCoordinateOrthonormalBasis 1) ^ 2 =
      1 + (f' (polarCoordinateOrthonormalBasis 0)) ^ 2 +
        (f' (polarCoordinateOrthonormalBasis 1)) ^ 2 := by
  rw [graphPullbackMetric_apply, graphPullbackMetric_apply, graphPullbackMetric_apply,
    polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-- The norm determinant of the actual Cartesian graph differential has the exact squared area
factor `1 + |Df(e₁)|² + |Df(e₂)|²`.  This is a linear tangent calculation only; the missing
nonlinear codimension-one area formula is still required to integrate this factor over a graph. -/
theorem graphDifferential_normDet_sq_cartesian
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :
    ↑((graphDifferential f').toLinearMap.normDet ^ 2) =
      1 + (f' (polarCoordinateOrthonormalBasis 0)) ^ 2 +
        (f' (polarCoordinateOrthonormalBasis 1)) ^ 2 := by
  calc
    ↑((graphDifferential f').toLinearMap.normDet ^ 2) =
        (Matrix.gram ℝ (graphDifferential f' <| polarCoordinateOrthonormalBasis ·)).det := by
      simpa using LinearMap.normDet_sq_eq_det_gram
        (graphDifferential f').toLinearMap polarCoordinateOrthonormalBasis
    _ = graphPullbackMetric f' (polarCoordinateOrthonormalBasis 0)
        (polarCoordinateOrthonormalBasis 0) *
      graphPullbackMetric f' (polarCoordinateOrthonormalBasis 1)
        (polarCoordinateOrthonormalBasis 1) -
      graphPullbackMetric f' (polarCoordinateOrthonormalBasis 0)
        (polarCoordinateOrthonormalBasis 1) ^ 2 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.gram, Matrix.of_apply, graphPullbackMetric]
      rw [real_inner_comm (graphDifferential f' (polarCoordinateOrthonormalBasis 1))
        (graphDifferential f' (polarCoordinateOrthonormalBasis 0))]
      ring
    _ = _ := graphPullbackMetric_cartesian_det f'

/-- The actual Cartesian graph tangent has the square-root density dictated by the preceding
Gram-determinant calculation.  This is a pointwise linear identity only: the nonlinear theorem
identifying its integral with graph Hausdorff measure remains separate. -/
theorem graphDifferential_normDet_eq_cartesianAreaDensity
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :
    (graphDifferential f').toLinearMap.normDet =
      Real.sqrt (1 + (f' (polarCoordinateOrthonormalBasis 0)) ^ 2 +
        (f' (polarCoordinateOrthonormalBasis 1)) ^ 2) := by
  rw [← graphDifferential_normDet_sq_cartesian, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (LinearMap.normDet_nonneg _)]

/-- The tangent norm-determinant is continuous as a function of the supplied graph differential.
This is the pointwise continuity needed by a future tangent-approximation argument; it is not the
nonlinear graph area formula and does not identify a limiting pushforward measure. -/
theorem continuous_graphDifferential_normDet :
    Continuous (fun f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
      (graphDifferential f').toLinearMap.normDet) := by
  have hzero : Continuous (fun f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
      f' (polarCoordinateOrthonormalBasis 0)) :=
    (continuous_id.clm_apply
      (continuous_const : Continuous fun _ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
        polarCoordinateOrthonormalBasis 0))
  have hone : Continuous (fun f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
      f' (polarCoordinateOrthonormalBasis 1)) :=
    (continuous_id.clm_apply
      (continuous_const : Continuous fun _ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
        polarCoordinateOrthonormalBasis 1))
  rw [show (fun f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
      (graphDifferential f').toLinearMap.normDet) =
      (fun f' ↦ Real.sqrt (1 + (f' (polarCoordinateOrthonormalBasis 0)) ^ 2 +
        (f' (polarCoordinateOrthonormalBasis 1)) ^ 2)) by
    funext f'
    exact graphDifferential_normDet_eq_cartesianAreaDensity f']
  exact (((continuous_const : Continuous fun _ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦ (1 : ℝ)).add
    (hzero.pow 2)).add (hone.pow 2)).sqrt

/-- Convergence of supplied graph differentials transports to convergence of their tangent
`normDet` densities.  This is an explicit pointwise limit consumer for future area
approximations; no measure convergence or nonlinear area formula is asserted. -/
theorem tendsto_graphDifferential_normDet
    {α : Type*} {l : Filter α} {f₀ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    {f' : α → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf' : Filter.Tendsto f' l (𝓝 f₀)) :
    Filter.Tendsto (fun a ↦ (graphDifferential (f' a)).toLinearMap.normDet) l
      (𝓝 ((graphDifferential f₀).toLinearMap.normDet)) :=
  (continuous_graphDifferential_normDet.tendsto f₀).comp hf'

/-- Dominated convergence transports pointwise convergence of supplied graph differentials to
convergence of the integrals of their tangent `normDet` densities.  The measurable majorant and
the pointwise tangent convergence are explicit inputs: this is a measure-level prerequisite for a
future area argument, not Hausdorff-measure convergence or the nonlinear graph area formula. -/
theorem tendsto_integral_graphDifferential_normDet_of_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → (WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ)} {F₀ : X → (WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ)}
    {bound : X → ℝ}
    (hF_meas : ∀ n, AEStronglyMeasurable
      (fun x ↦ (graphDifferential (F n x)).toLinearMap.normDet) μ)
    (hbound_integrable : Integrable bound μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ,
      ‖(graphDifferential (F n x)).toLinearMap.normDet‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n ↦ F n x) Filter.atTop (𝓝 (F₀ x))) :
    Filter.Tendsto
      (fun n ↦ ∫ x, (graphDifferential (F n x)).toLinearMap.normDet ∂μ)
      Filter.atTop
      (𝓝 <| ∫ x, (graphDifferential (F₀ x)).toLinearMap.normDet ∂μ) := by
  apply MeasureTheory.tendsto_integral_of_dominated_convergence
    bound hF_meas hbound_integrable hbound
  filter_upwards [hlim] with x hx
  exact (continuous_graphDifferential_normDet.tendsto (F₀ x)).comp (hx)

/-- The explicit Cartesian coordinate density of the actual tangent map of a global graph.
It is intentionally named a coordinate density: no result below identifies the resulting
`withDensity` measure with an induced or Hausdorff area measure. -/
def graphCartesianCoordinateAreaDensity (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  Real.sqrt (1 + (fderiv ℝ f x (polarCoordinateOrthonormalBasis 0)) ^ 2 +
    (fderiv ℝ f x (polarCoordinateOrthonormalBasis 1)) ^ 2)

/- The Cartesian coordinate density is everywhere at least the base Euclidean density.  This is
   a nondegeneracy fact for the explicit coordinate candidate, not a graph area formula. -/
theorem one_le_graphCartesianCoordinateAreaDensity
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    1 ≤ graphCartesianCoordinateAreaDensity f x := by
  unfold graphCartesianCoordinateAreaDensity
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + (fderiv ℝ f x (polarCoordinateOrthonormalBasis 0)) ^ 2 +
        (fderiv ℝ f x (polarCoordinateOrthonormalBasis 1)) ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (fderiv ℝ f x (polarCoordinateOrthonormalBasis 0)),
        sq_nonneg (fderiv ℝ f x (polarCoordinateOrthonormalBasis 1))]

/-- The named Cartesian coordinate density is exactly the norm determinant of the actual graph
differential at the supplied derivative.  This identifies an integrand pointwise only; it does
not identify the measure below with graph Hausdorff or induced area. -/
theorem graphDifferential_fderiv_normDet_eq_graphCartesianCoordinateAreaDensity
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    (graphDifferential (fderiv ℝ f x)).toLinearMap.normDet =
      graphCartesianCoordinateAreaDensity f x := by
  simpa [graphCartesianCoordinateAreaDensity] using
    graphDifferential_normDet_eq_cartesianAreaDensity (fderiv ℝ f x)

/-- Dominated convergence transports pointwise convergence of actual height differentials to
convergence of the corresponding Cartesian graph-density integrals.  The measurable majorant and
the pointwise `fderiv` convergence remain explicit: this is a source-coordinate consumer, not a
nonlinear Hausdorff-area formula. -/
theorem tendsto_integral_graphCartesianCoordinateAreaDensity_of_tendsto_fderiv
    {μ : Measure (WithLp 2 (ℝ × ℝ))}
    {F : ℕ → (WithLp 2 (ℝ × ℝ) → ℝ)}
    {F₀ bound : WithLp 2 (ℝ × ℝ) → ℝ}
    (hF_meas : ∀ n, AEStronglyMeasurable
      (fun x ↦ graphCartesianCoordinateAreaDensity (F n) x) μ)
    (hbound_integrable : Integrable bound μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ,
      ‖graphCartesianCoordinateAreaDensity (F n) x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n ↦ fderiv ℝ (F n) x) Filter.atTop
      (𝓝 (fderiv ℝ F₀ x))) :
    Filter.Tendsto
      (fun n ↦ ∫ x, graphCartesianCoordinateAreaDensity (F n) x ∂μ)
      Filter.atTop
      (𝓝 <| ∫ x, graphCartesianCoordinateAreaDensity F₀ x ∂μ) := by
  have hF_meas' : ∀ n, AEStronglyMeasurable
      (fun x ↦ (graphDifferential (fderiv ℝ (F n) x)).toLinearMap.normDet) μ := by
    intro n
    simpa only [graphDifferential_fderiv_normDet_eq_graphCartesianCoordinateAreaDensity] using
      hF_meas n
  have hbound' : ∀ n, ∀ᵐ x ∂μ,
      ‖(graphDifferential (fderiv ℝ (F n) x)).toLinearMap.normDet‖ ≤ bound x := by
    intro n
    filter_upwards [hbound n] with x hx
    simpa only [graphDifferential_fderiv_normDet_eq_graphCartesianCoordinateAreaDensity] using hx
  simpa only [graphDifferential_fderiv_normDet_eq_graphCartesianCoordinateAreaDensity] using
    (tendsto_integral_graphDifferential_normDet_of_tendsto
      (μ := μ)
      (F := fun n x ↦ fderiv ℝ (F n) x)
      (F₀ := fun x ↦ fderiv ℝ F₀ x)
      hF_meas' hbound_integrable hbound' hlim)

/-- The nonnegative Cartesian coordinate density, suitable as a `withDensity` weight. -/
def graphCartesianCoordinateAreaDensityNNReal (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (x : WithLp 2 (ℝ × ℝ)) : NNReal :=
  Real.toNNReal (graphCartesianCoordinateAreaDensity f x)

/- The nonnegative version preserves the same lower bound and can therefore be used directly as a
   `withDensity` weight. -/
theorem one_le_graphCartesianCoordinateAreaDensityNNReal
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    1 ≤ graphCartesianCoordinateAreaDensityNNReal f x := by
  rw [← NNReal.coe_le_coe]
  change (1 : ℝ) ≤ Real.toNNReal (graphCartesianCoordinateAreaDensity f x)
  rw [Real.coe_toNNReal (graphCartesianCoordinateAreaDensity f x) (Real.sqrt_nonneg _)]
  exact one_le_graphCartesianCoordinateAreaDensity f x

/-- For a `C¹` graph height, its explicit Cartesian tangent density is continuous.  This is
continuity of a coordinate integrand only, not an area formula. -/
theorem continuous_graphCartesianCoordinateAreaDensity
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (graphCartesianCoordinateAreaDensity f) := by
  have hderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hzero := hderiv.clm_apply
    (continuous_const : Continuous fun _ : WithLp 2 (ℝ × ℝ) ↦ polarCoordinateOrthonormalBasis 0)
  have hone := hderiv.clm_apply
    (continuous_const : Continuous fun _ : WithLp 2 (ℝ × ℝ) ↦ polarCoordinateOrthonormalBasis 1)
  exact (((continuous_const : Continuous fun _ : WithLp 2 (ℝ × ℝ) ↦ (1 : ℝ)).add
    (hzero.pow 2)).add (hone.pow 2)).sqrt

/- On a compact source patch, the actual `fderiv`-based graph density has uniformly
   small oscillation.  This is a convergence prerequisite for tangent partitions,
   not an area formula or an identification with induced/Hausdorff measure. -/
theorem uniformContinuousOn_graphCartesianCoordinateAreaDensity_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) :
    UniformContinuousOn (graphCartesianCoordinateAreaDensity f) K :=
  hK.uniformContinuousOn_of_continuous
    (continuous_graphCartesianCoordinateAreaDensity hf).continuousOn

/- The same compact source patch carries a finite ordinary-volume integral of the actual
   tangent density.  This is the local integrability input for dominated-convergence arguments,
   not a pushforward or induced-area statement. -/
theorem integrableOn_graphCartesianCoordinateAreaDensity_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) :
    IntegrableOn (graphCartesianCoordinateAreaDensity f) K volume :=
  (continuous_graphCartesianCoordinateAreaDensity hf).continuousOn.integrableOn_compact hK

/- The form needed on individual measurable tangent-partition pieces: a measurable subset of a
   compact patch inherits integrability of the same actual density. -/
theorem integrableOn_graphCartesianCoordinateAreaDensity_of_measurable_subset_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) :
    IntegrableOn (graphCartesianCoordinateAreaDensity f) s volume := by
  apply ContinuousOn.integrableOn_of_subset_isCompact
    (continuous_graphCartesianCoordinateAreaDensity hf).continuousOn hK hs hsub
  have hsK : volume s ≤ volume K := measure_mono hsub
  have hKtop : volume K < (⊤ : ENNReal) := lt_top_iff_ne_top.mpr hK.measure_ne_top
  exact (lt_of_le_of_lt hsK hKtop).ne

/- The frozen tangent maps selected from a compact C¹ source patch lie in a compact set of
   actual derivatives.  The global continuity of the graph norm determinant therefore gives the
   uniform continuity needed to compare nearby frozen tangent densities. -/
theorem uniformContinuousOn_graphDifferential_normDet_fderiv_image_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) :
    UniformContinuousOn
      (fun f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
        (graphDifferential f').toLinearMap.normDet)
      (fderiv ℝ f '' K) := by
  have hderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have himage : IsCompact (fderiv ℝ f '' K) :=
    hK.image_of_continuousOn hderiv.continuousOn
  exact himage.uniformContinuousOn_of_continuous
    continuous_graphDifferential_normDet.continuousOn

/- The equal-dimensional Jacobian file contains the same density-point argument only for
   endomorphisms.  This scalar version repeats that argument with the actual target `ℝ`, so the
   graph-height derivative slot is not obtained by an invalid E -> E coercion. -/
theorem ApproximatesLinearOn.norm_fderiv_sub_le_scalar
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {A : E →L[ℝ] ℝ} {s : Set E} {δ : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (hs : MeasurableSet s)
    (f' : E → E →L[ℝ] ℝ)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    ∀ᵐ x ∂volume.restrict s, ‖f' x - A‖₊ ≤ δ := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume s,
    ae_restrict_mem hs]
  intro x hx xs
  apply ContinuousLinearMap.opNorm_le_bound _ δ.2 fun z => ?_
  suffices H : ∀ ε, 0 < ε → ‖(f' x - A) z‖ ≤
      (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε by
    have hlim :
        Tendsto (fun ε : ℝ ↦ ((δ : ℝ) + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε)
          (𝓝[>] 0)
          (𝓝 ((δ + 0) * (‖z‖ + 0) + ‖f' x - A‖ * 0)) :=
      Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
    simp only [add_zero, mul_zero] at hlim
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin]
    exact H
  intro ε εpos
  have B₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (s ∩ ({x} + r • closedBall z ε)).Nonempty :=
    eventually_nonempty_inter_smul_of_density_one volume s x hx _ measurableSet_closedBall
      (measure_closedBall_pos volume z εpos).ne'
  obtain ⟨ρ, ρpos, hρ⟩ :
      ∃ ρ > 0, ball x ρ ∩ s ⊆
        {y : E | ‖f y - f x - (f' x) (y - x)‖ ≤ ε * ‖y - x‖} :=
    mem_nhdsWithin_iff.1 ((hf' x xs).isLittleO.def εpos)
  have B₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      {x} + r • closedBall z ε ⊆ ball x ρ := by
    apply nhdsWithin_le_nhds
    exact eventually_singleton_add_smul_subset isBounded_closedBall (ball_mem_nhds x ρpos)
  obtain ⟨r, ⟨y, ⟨ys, hy⟩⟩, rρ, rpos⟩ :
      ∃ r : ℝ,
        (s ∩ ({x} + r • closedBall z ε)).Nonempty ∧
          {x} + r • closedBall z ε ⊆ ball x ρ ∧ 0 < r :=
    (B₁.and (B₂.and self_mem_nhdsWithin)).exists
  obtain ⟨a, az, ya⟩ : ∃ a, a ∈ closedBall z ε ∧ y = x + r • a := by
    simp only [mem_smul_set, image_add_left, mem_preimage, singleton_add] at hy
    rcases hy with ⟨a, az, ha⟩
    exact ⟨a, az, by simp only [ha, add_neg_cancel_left]⟩
  have norm_a : ‖a‖ ≤ ‖z‖ + ε :=
    calc
      ‖a‖ = ‖z + (a - z)‖ := by simp only [add_sub_cancel]
      _ ≤ ‖z‖ + ‖a - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + ε := by grw [mem_closedBall_iff_norm.1 az]
  have I : r * ‖(f' x - A) a‖ ≤ r * (δ + ε) * (‖z‖ + ε) :=
    calc
      r * ‖(f' x - A) a‖ = ‖(f' x - A) (r • a)‖ := by
        simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
      _ = ‖f y - f x - A (y - x) -
          (f y - f x - (f' x) (y - x))‖ := by
        simp only [ya, add_sub_cancel_left, sub_sub_sub_cancel_left, FunLike.coe_sub,
          Pi.sub_apply, map_smul, smul_sub]
      _ ≤ ‖f y - f x - A (y - x)‖ +
          ‖f y - f x - (f' x) (y - x)‖ := norm_sub_le _ _
      _ ≤ δ * ‖y - x‖ + ε * ‖y - x‖ :=
        add_le_add (hf _ ys _ xs) (hρ ⟨rρ hy, ys⟩)
      _ = r * (δ + ε) * ‖a‖ := by
        simp only [ya, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
        ring
      _ ≤ r * (δ + ε) * (‖z‖ + ε) := by gcongr
  calc
    ‖(f' x - A) z‖ = ‖(f' x - A) a + (f' x - A) (z - a)‖ := by
      congr 1
      simp only [FunLike.coe_sub, map_sub, Pi.sub_apply]
      abel
    _ ≤ ‖(f' x - A) a‖ + ‖(f' x - A) (z - a)‖ := norm_add_le _ _
    _ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ‖z - a‖ := by
      apply add_le_add
      · rw [mul_assoc] at I
        exact (mul_le_mul_iff_right₀ rpos).1 I
      · exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε := by
      rw [mem_closedBall_iff_norm'] at az
      gcongr

/- Uniform continuity of the tangent density now consumes the scalar derivative estimate on a
   measurable approximation piece.  The frozen derivative membership is explicit, so this is a
   genuine almost-everywhere density comparison and not an implicit area formula. -/
theorem ae_dist_graphDifferential_normDet_fderiv_le_of_approximatesLinearOn
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) {A : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hA : A ∈ fderiv ℝ f '' K)
    {c : ℝ≥0} (happrox : ApproximatesLinearOn f A s c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ((c : ℝ) ≤ δ →
      ∀ᵐ x ∂volume.restrict s,
        dist ((graphDifferential (fderiv ℝ f x)).toLinearMap.normDet)
          ((graphDifferential A).toLinearMap.normDet) ≤ ε) := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    (Metric.uniformContinuousOn_iff_le.mp
      (uniformContinuousOn_graphDifferential_normDet_fderiv_image_of_isCompact hf hK)) ε hε
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt f (fderiv ℝ f x) s x := by
    intro x hx
    exact ((hf.differentiable (by norm_num)) x).hasFDerivAt.hasFDerivWithinAt
  have hclose := ApproximatesLinearOn.norm_fderiv_sub_le_scalar
    happrox hs (fderiv ℝ f) hderiv
  refine ⟨δ, hδpos, fun hcδ ↦ ?_⟩
  filter_upwards [hclose, ae_restrict_mem hs] with x hcx hxs
  apply hδ (fderiv ℝ f x) (by exact ⟨x, hsub hxs, rfl⟩) A hA
  rw [dist_eq_norm]
  have hcx' : (‖fderiv ℝ f x - A‖₊ : ℝ) ≤ (c : ℝ) := by
    exact NNReal.coe_le_coe.mpr hcx
  exact le_trans hcx' hcδ

/- The compact-source integrability input can now be decomposed over the same measurable
   tangent-partition pieces.  This is an exact Bochner integral identity, not a claim that the
   pieces already carry frozen tangent densities or that their graph images have Hausdorff area. -/
theorem integral_graphCartesianCoordinateAreaDensity_eq_tsum_inter_partition_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) {t : ℕ → Set (WithLp 2 (ℝ × ℝ))}
    (hcover : s ⊆ ⋃ n, t n) (hdisj : Pairwise (Disjoint on t))
    (hmeas : ∀ n, MeasurableSet (t n)) :
    ∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume =
      ∑' n, ∫ x in s ∩ t n, graphCartesianCoordinateAreaDensity f x ∂volume := by
  have hunion : (⋃ n, s ∩ t n) = s := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
      exact hxn.1
    · intro x hxs
      rcases Set.mem_iUnion.mp (hcover hxs) with ⟨n, hxn⟩
      exact Set.mem_iUnion.mpr ⟨n, ⟨hxs, hxn⟩⟩
  have hdisj' : Pairwise (Disjoint on fun n ↦ s ∩ t n) := by
    intro i j hij
    exact (hdisj hij).mono inter_subset_right inter_subset_right
  have hmeas' : ∀ n, MeasurableSet (s ∩ t n) := fun n ↦ hs.inter (hmeas n)
  have hint : IntegrableOn (graphCartesianCoordinateAreaDensity f)
      (⋃ n, s ∩ t n) volume := by
    rw [hunion]
    exact integrableOn_graphCartesianCoordinateAreaDensity_of_measurable_subset_isCompact
      hf hK hs hsub
  calc
    ∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume =
        ∫ x in ⋃ n, s ∩ t n, graphCartesianCoordinateAreaDensity f x ∂volume := by
      rw [hunion]
    _ = ∑' n, ∫ x in s ∩ t n, graphCartesianCoordinateAreaDensity f x ∂volume :=
      integral_iUnion hmeas' hdisj' hint

/- The same measurable partition has an exact real-volume tsum identity.  This is the finite
   measure majorant for summing the local density errors; it is not a graph-area identity. -/
theorem measureReal_eq_tsum_inter_partition_of_isCompact
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) {t : ℕ → Set (WithLp 2 (ℝ × ℝ))}
    (hcover : s ⊆ ⋃ n, t n) (hdisj : Pairwise (Disjoint on t))
    (hmeas : ∀ n, MeasurableSet (t n)) :
    volume.real s = ∑' n, volume.real (s ∩ t n) := by
  have hunion : (⋃ n, s ∩ t n) = s := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
      exact hxn.1
    · intro x hxs
      rcases Set.mem_iUnion.mp (hcover hxs) with ⟨n, hxn⟩
      exact Set.mem_iUnion.mpr ⟨n, ⟨hxs, hxn⟩⟩
  have hdisj' : Pairwise (Disjoint on fun n ↦ s ∩ t n) := by
    intro i j hij
    exact (hdisj hij).mono inter_subset_right inter_subset_right
  have hmeas' : ∀ n, MeasurableSet (s ∩ t n) := fun n ↦ hs.inter (hmeas n)
  have hmeasureUnion : volume (⋃ n, s ∩ t n) = ∑' n, volume (s ∩ t n) :=
    measure_iUnion hdisj' hmeas'
  have hmeasure : volume s = ∑' n, volume (s ∩ t n) := by
    simpa only [hunion] using hmeasureUnion
  have hfinite : ∀ n, volume (s ∩ t n) ≠ (⊤ : ENNReal) := by
    intro n
    have hKtop : volume K < (⊤ : ENNReal) := lt_top_iff_ne_top.mpr hK.measure_ne_top
    exact (lt_of_le_of_lt (measure_mono ((inter_subset_left).trans hsub)) hKtop).ne
  simp only [measureReal_def]
  rw [hmeasure, ENNReal.tsum_toReal_eq hfinite]

/- A local error bound can now be summed over the whole measurable partition.  The conclusion is
   deliberately stated for the tsum of local differences; identifying that difference with an
   actual integral minus a frozen-density tsum needs separate summability of the frozen terms. -/
theorem norm_tsum_partition_integral_error_le_of_isCompact
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) {t : ℕ → Set (WithLp 2 (ℝ × ℝ))}
    (hcover : s ⊆ ⋃ n, t n) (hdisj : Pairwise (Disjoint on t))
    (hmeas : ∀ n, MeasurableSet (t n)) {d : ℕ → ℝ} {ε : ℝ}
    (hd : ∀ n, ‖d n‖ ≤ ε * volume.real (s ∩ t n)) :
    ‖∑' n, d n‖ ≤ ε * volume.real s := by
  have hunion : (⋃ n, s ∩ t n) = s := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
      exact hxn.1
    · intro x hxs
      rcases Set.mem_iUnion.mp (hcover hxs) with ⟨n, hxn⟩
      exact Set.mem_iUnion.mpr ⟨n, ⟨hxs, hxn⟩⟩
  have hdisj' : Pairwise (Disjoint on fun n ↦ s ∩ t n) := by
    intro i j hij
    exact (hdisj hij).mono inter_subset_right inter_subset_right
  have hmeas' : ∀ n, MeasurableSet (s ∩ t n) := fun n ↦ hs.inter (hmeas n)
  have hint : IntegrableOn (fun _ : WithLp 2 (ℝ × ℝ) ↦ (1 : ℝ))
      (⋃ n, s ∩ t n) volume := by
    rw [hunion]
    exact integrableOn_const
      (lt_top_iff_ne_top.mpr (measure_ne_top_of_subset hsub hK.measure_ne_top)).ne
  have hsumVol : HasSum (fun n ↦ volume.real (s ∩ t n)) (volume.real s) := by
    have hsum := hasSum_integral_iUnion (f := fun _ : WithLp 2 (ℝ × ℝ) ↦ (1 : ℝ))
      hmeas' hdisj' hint
    simpa only [setIntegral_const, smul_eq_mul, mul_one, hunion] using hsum
  have hsumMajor : HasSum (fun n ↦ ε * volume.real (s ∩ t n))
      (ε * volume.real s) := hsumVol.mul_left ε
  have hmajor : Summable (fun n ↦ ε * volume.real (s ∩ t n)) := hsumMajor.summable
  have hd' : ∀ n, ‖‖d n‖‖ ≤ ε * volume.real (s ∩ t n) := by
    intro n
    simpa only [norm_norm] using hd n
  have hnorm : Summable (fun n ↦ ‖d n‖) :=
    Summable.of_norm_bounded hmajor hd'
  calc
    ‖∑' n, d n‖ ≤ ∑' n, ‖d n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, ε * volume.real (s ∩ t n) := hnorm.tsum_le_tsum hd hmajor
    _ = ε * volume.real s := hsumMajor.tsum_eq

/- Frozen tangent set integrals are summable when the frozen maps are selected from the compact
   derivative image.  This is the missing summability premise for rewriting a tsum of local
   differences as an actual integral minus a frozen-density tsum. -/
theorem summable_frozen_graph_density_setIntegrals_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) {t : ℕ → Set (WithLp 2 (ℝ × ℝ))}
    (hcover : s ⊆ ⋃ n, t n) (hdisj : Pairwise (Disjoint on t))
    (hmeas : ∀ n, MeasurableSet (t n))
    {f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hA : ∀ n, f' n ∈ fderiv ℝ f '' K) :
    Summable (fun n ↦
      ∫ x in s ∩ t n, (graphDifferential (f' n)).toLinearMap.normDet ∂volume) := by
  have hderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have himage : IsCompact (fderiv ℝ f '' K) := hK.image_of_continuousOn hderiv.continuousOn
  have hnormimage : IsCompact ((fun f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
      (graphDifferential f').toLinearMap.normDet) '' (fderiv ℝ f '' K)) :=
    himage.image_of_continuousOn continuous_graphDifferential_normDet.continuousOn
  obtain ⟨C, hC⟩ := hnormimage.isBounded.exists_norm_le
  have hunion : (⋃ n, s ∩ t n) = s := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
      exact hxn.1
    · intro x hxs
      rcases Set.mem_iUnion.mp (hcover hxs) with ⟨n, hxn⟩
      exact Set.mem_iUnion.mpr ⟨n, ⟨hxs, hxn⟩⟩
  have hdisj' : Pairwise (Disjoint on fun n ↦ s ∩ t n) := by
    intro i j hij
    exact (hdisj hij).mono inter_subset_right inter_subset_right
  have hmeas' : ∀ n, MeasurableSet (s ∩ t n) := fun n ↦ hs.inter (hmeas n)
  have hint : IntegrableOn (fun _ : WithLp 2 (ℝ × ℝ) ↦ (1 : ℝ))
      (⋃ n, s ∩ t n) volume := by
    rw [hunion]
    exact integrableOn_const
      (lt_top_iff_ne_top.mpr (measure_ne_top_of_subset hsub hK.measure_ne_top)).ne
  have hsumVol : HasSum (fun n ↦ volume.real (s ∩ t n)) (volume.real s) := by
    have hsum := hasSum_integral_iUnion (f := fun _ : WithLp 2 (ℝ × ℝ) ↦ (1 : ℝ))
      hmeas' hdisj' hint
    simpa only [setIntegral_const, smul_eq_mul, mul_one, hunion] using hsum
  have himage_bound : ∀ n,
      (graphDifferential (f' n)).toLinearMap.normDet ≤ C := by
    intro n
    simpa only [Real.norm_eq_abs, abs_of_nonneg (LinearMap.normDet_nonneg _)] using
      hC _ ⟨f' n, hA n, rfl⟩
  have hmajor : Summable (fun n ↦ C * volume.real (s ∩ t n)) :=
    (hsumVol.mul_left C).summable
  apply Summable.of_norm_bounded hmajor
  intro n
  rw [setIntegral_const, smul_eq_mul]
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg measureReal_nonneg (LinearMap.normDet_nonneg _))]
  calc
    volume.real (s ∩ t n) * (graphDifferential (f' n)).toLinearMap.normDet ≤
        volume.real (s ∩ t n) * C :=
      mul_le_mul_of_nonneg_left (himage_bound n) measureReal_nonneg
    _ = C * volume.real (s ∩ t n) := mul_comm _ _

/- With the frozen terms known to be summable, the summed local error estimate becomes an actual
   global coordinate-density estimate.  The local bounds remain explicit hypotheses: this theorem
   does not manufacture the nonlinear graph area formula. -/
theorem norm_integral_graphCartesianCoordinateAreaDensity_sub_tsum_frozen_le_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) {t : ℕ → Set (WithLp 2 (ℝ × ℝ))}
    (hcover : s ⊆ ⋃ n, t n) (hdisj : Pairwise (Disjoint on t))
    (hmeas : ∀ n, MeasurableSet (t n))
    {f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hA : ∀ n, f' n ∈ fderiv ℝ f '' K) {ε : ℝ}
    (herror : ∀ n,
      ‖(∫ x in s ∩ t n, graphCartesianCoordinateAreaDensity f x ∂volume) -
          ∫ x in s ∩ t n, (graphDifferential (f' n)).toLinearMap.normDet ∂volume‖ ≤
        ε * volume.real (s ∩ t n)) :
    ‖(∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) -
        ∑' n, ∫ x in s ∩ t n, (graphDifferential (f' n)).toLinearMap.normDet ∂volume‖ ≤
      ε * volume.real s := by
  have hunion : (⋃ n, s ∩ t n) = s := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
      exact hxn.1
    · intro x hxs
      rcases Set.mem_iUnion.mp (hcover hxs) with ⟨n, hxn⟩
      exact Set.mem_iUnion.mpr ⟨n, ⟨hxs, hxn⟩⟩
  have hdisj' : Pairwise (Disjoint on fun n ↦ s ∩ t n) := by
    intro i j hij
    exact (hdisj hij).mono inter_subset_right inter_subset_right
  have hmeas' : ∀ n, MeasurableSet (s ∩ t n) := fun n ↦ hs.inter (hmeas n)
  have hactual : IntegrableOn (graphCartesianCoordinateAreaDensity f)
      (⋃ n, s ∩ t n) volume := by
    rw [hunion]
    exact integrableOn_graphCartesianCoordinateAreaDensity_of_measurable_subset_isCompact
      hf hK hs hsub
  have hsumactual : HasSum (fun n ↦
      ∫ x in s ∩ t n, graphCartesianCoordinateAreaDensity f x ∂volume)
      (∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) := by
    have hsum := hasSum_integral_iUnion (f := graphCartesianCoordinateAreaDensity f)
      hmeas' hdisj' hactual
    simpa only [hunion] using hsum
  have hsumfrozen : HasSum (fun n ↦
      ∫ x in s ∩ t n, (graphDifferential (f' n)).toLinearMap.normDet ∂volume)
      (∑' n, ∫ x in s ∩ t n,
        (graphDifferential (f' n)).toLinearMap.normDet ∂volume) :=
    (summable_frozen_graph_density_setIntegrals_of_isCompact
      hf hK hs hsub hcover hdisj hmeas hA).hasSum
  have hsumdiff := hsumactual.sub hsumfrozen
  rw [← hsumdiff.tsum_eq]
  exact norm_tsum_partition_integral_error_le_of_isCompact
    hK hs hsub hcover hdisj hmeas herror

/- An almost-everywhere density comparison on one finite compact piece has the corresponding
   integral error bound.  The frozen term is kept as its set integral here; converting it to
   `normDet * volume` is a separate affine/calibration step. -/
theorem norm_setIntegral_graphCartesianCoordinateAreaDensity_sub_frozen_le_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) {A : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    {ε : ℝ}
    (hclose : ∀ᵐ x ∂volume.restrict s,
      dist (graphCartesianCoordinateAreaDensity f x)
        ((graphDifferential A).toLinearMap.normDet) ≤ ε) :
    ‖(∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) -
        ∫ x in s, (graphDifferential A).toLinearMap.normDet ∂volume‖ ≤
      ε * (volume.real s) := by
  have hsfin : volume s < (⊤ : ENNReal) := by
    exact lt_of_le_of_lt (measure_mono hsub)
      (lt_top_iff_ne_top.mpr hK.measure_ne_top)
  have hactual : IntegrableOn (graphCartesianCoordinateAreaDensity f) s volume :=
    integrableOn_graphCartesianCoordinateAreaDensity_of_measurable_subset_isCompact
      hf hK hs hsub
  have hfrozen : IntegrableOn (fun _ : WithLp 2 (ℝ × ℝ) ↦
      (graphDifferential A).toLinearMap.normDet) s volume :=
    integrableOn_const hsfin.ne
  have hbound : ∀ᵐ x ∂volume.restrict s,
      ‖graphCartesianCoordinateAreaDensity f x -
        (graphDifferential A).toLinearMap.normDet‖ ≤ ε := by
    simpa only [dist_eq_norm] using hclose
  rw [← integral_sub hactual hfrozen]
  exact norm_setIntegral_le_of_norm_le_const_ae hsfin hbound

/- The same integral estimate with the uniform-continuity modulus supplied explicitly.  This is
   the reusable form for a whole partition: one modulus can be applied to every frozen tangent
   selected from the compact derivative image. -/
theorem norm_setIntegral_graphCartesianCoordinateAreaDensity_sub_frozen_le_of_modulus
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) {A : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hA : A ∈ fderiv ℝ f '' K)
    {c : ℝ≥0} (happrox : ApproximatesLinearOn f A s c)
    {ε δ : ℝ}
    (hmod : ∀ x ∈ fderiv ℝ f '' K, ∀ y ∈ fderiv ℝ f '' K,
      dist x y ≤ δ →
        dist ((graphDifferential x).toLinearMap.normDet)
          ((graphDifferential y).toLinearMap.normDet) ≤ ε)
    (hcδ : (c : ℝ) ≤ δ) :
    ‖(∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) -
        ∫ x in s, (graphDifferential A).toLinearMap.normDet ∂volume‖ ≤
      ε * (volume.real s) := by
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt f (fderiv ℝ f x) s x := by
    intro x hx
    exact ((hf.differentiable (by norm_num)) x).hasFDerivAt.hasFDerivWithinAt
  have hclose := ApproximatesLinearOn.norm_fderiv_sub_le_scalar
    happrox hs (fderiv ℝ f) hderiv
  have hclose' : ∀ᵐ x ∂volume.restrict s,
      dist (graphCartesianCoordinateAreaDensity f x)
        ((graphDifferential A).toLinearMap.normDet) ≤ ε := by
    filter_upwards [hclose, ae_restrict_mem hs] with x hcx hxs
    have hmod' := hmod (fderiv ℝ f x) ⟨x, hsub hxs, rfl⟩ A hA
    have hdist : dist (fderiv ℝ f x) A ≤ δ := by
      rw [dist_eq_norm]
      have hcx' : (‖fderiv ℝ f x - A‖₊ : ℝ) ≤ (c : ℝ) := by
        exact NNReal.coe_le_coe.mpr hcx
      exact le_trans hcx' hcδ
    simpa only [graphDifferential_fderiv_normDet_eq_graphCartesianCoordinateAreaDensity] using
      hmod' hdist
  exact norm_setIntegral_graphCartesianCoordinateAreaDensity_sub_frozen_le_of_isCompact
    hf hK hs hsub hclose'

/- A compact C¹ source patch now admits a genuine uniform tangent partition whose actual and
   frozen coordinate-density integrals differ by the chosen ε-volume error on every piece.  The
   nonempty-source premise is retained because it is what makes each selected frozen derivative
   an element of the compact derivative image rather than an arbitrary witness. -/
theorem exists_partition_frozen_density_integral_error_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) (hsne : s.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ≥0), 0 < c ∧
      ∃ (t : ℕ → Set (WithLp 2 (ℝ × ℝ)))
        (f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ),
        Pairwise (Disjoint on t) ∧
          (∀ n, MeasurableSet (t n)) ∧
            (s ⊆ ⋃ n, t n) ∧
              (∀ n, ApproximatesLinearOn f (f' n) (s ∩ t n) c) ∧
                (∀ n, f' n ∈ fderiv ℝ f '' K) ∧
                  (∀ n,
                    ‖(∫ x in s ∩ t n, graphCartesianCoordinateAreaDensity f x ∂volume) -
                        ∫ x in s ∩ t n, (graphDifferential (f' n)).toLinearMap.normDet ∂volume‖ ≤
                      ε * volume.real (s ∩ t n)) := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    (Metric.uniformContinuousOn_iff_le.mp
      (uniformContinuousOn_graphDifferential_normDet_fderiv_image_of_isCompact hf hK)) ε hε
  let c : ℝ≥0 := ⟨min δ 1, (lt_min hδpos zero_lt_one).le⟩
  have hcpos : 0 < c := by
    dsimp [c]
    exact_mod_cast lt_min hδpos zero_lt_one
  have hcδ : (c : ℝ) ≤ δ := by
    dsimp [c]
    exact min_le_left _ _
  rcases exists_partition_approximatesLinearOn_scalar_of_differentiable_uniform
      (f := f) (s := s) (hf.differentiable (by norm_num)) hcpos with
    ⟨t, f', hdisj, hmeas, hcover, happrox, hselect⟩
  refine ⟨c, hcpos, t, f', hdisj, hmeas, hcover, happrox, ?_, ?_⟩
  · intro n
    rcases hselect hsne n with ⟨y, hy, hfy⟩
    rw [hfy]
    exact ⟨y, hsub hy, rfl⟩
  · intro n
    apply norm_setIntegral_graphCartesianCoordinateAreaDensity_sub_frozen_le_of_modulus
      hf hK (hs.inter (hmeas n)) (fun x hx ↦ hsub hx.1) (by
        rcases hselect hsne n with ⟨y, hy, hfy⟩
        rw [hfy]
        exact ⟨y, hsub hy, rfl⟩) (happrox n) hδ hcδ

/- The uniform partition consumer and the global summation consumer compose into an explicit
   existential coordinate-density approximation theorem.  Its hypotheses still expose exactly
   the compact C¹ coordinate patch; no geometric area identification is hidden in the result. -/
theorem exists_partition_global_graphCartesianCoordinateAreaDensity_error_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) (hsne : s.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ≥0), 0 < c ∧
      ∃ (t : ℕ → Set (WithLp 2 (ℝ × ℝ)))
        (f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ),
        Pairwise (Disjoint on t) ∧
          (∀ n, MeasurableSet (t n)) ∧
            (s ⊆ ⋃ n, t n) ∧
              (∀ n, ApproximatesLinearOn f (f' n) (s ∩ t n) c) ∧
                (∀ n, f' n ∈ fderiv ℝ f '' K) ∧
                  ‖(∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) -
                      ∑' n, ∫ x in s ∩ t n,
                        (graphDifferential (f' n)).toLinearMap.normDet ∂volume‖ ≤
                    ε * volume.real s := by
  rcases exists_partition_frozen_density_integral_error_of_isCompact
      hf hK hs hsub hsne hε with
    ⟨c, hc, t, f', hdisj, hmeas, hcover, happrox, hA, herror⟩
  refine ⟨c, hc, t, f', hdisj, hmeas, hcover, happrox, hA, ?_⟩
  exact norm_integral_graphCartesianCoordinateAreaDensity_sub_tsum_frozen_le_of_isCompact
    hf hK hs hsub hcover hdisj hmeas hA herror

/- The existential partition can also be requested below any prescribed positive error scale.
   This gives the quantifier shape needed to build distortion factors converging to one; it still
   supplies no convergence of the frozen density sums or nonlinear area formula. -/
theorem exists_partition_global_graphCartesianCoordinateAreaDensity_error_with_approx_le_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) (hsne : s.Nonempty) {ε : ℝ} (hε : 0 < ε)
    {η : ℝ≥0} (hη : 0 < η) :
    ∃ (c : ℝ≥0), 0 < c ∧ (c : ℝ) ≤ η ∧
      ∃ (t : ℕ → Set (WithLp 2 (ℝ × ℝ)))
        (f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ),
        Pairwise (Disjoint on t) ∧
          (∀ n, MeasurableSet (t n)) ∧
            (s ⊆ ⋃ n, t n) ∧
              (∀ n, ApproximatesLinearOn f (f' n) (s ∩ t n) c) ∧
                (∀ n, f' n ∈ fderiv ℝ f '' K) ∧
                  ‖(∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) -
                      ∑' n, ∫ x in s ∩ t n,
                        (graphDifferential (f' n)).toLinearMap.normDet ∂volume‖ ≤
                    ε * volume.real s := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    (Metric.uniformContinuousOn_iff_le.mp
      (uniformContinuousOn_graphDifferential_normDet_fderiv_image_of_isCompact hf hK)) ε hε
  let c : ℝ≥0 := ⟨min (min δ (η : ℝ)) 1, (lt_min (lt_min hδpos hη) zero_lt_one).le⟩
  have hcpos : 0 < c := by
    dsimp [c]
    exact_mod_cast lt_min (lt_min hδpos hη) zero_lt_one
  have hcδ : (c : ℝ) ≤ δ := by
    dsimp [c]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hcη : (c : ℝ) ≤ η := by
    dsimp [c]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  rcases exists_partition_approximatesLinearOn_scalar_of_differentiable_uniform
      (f := f) (s := s) (hf.differentiable (by norm_num)) hcpos with
    ⟨t, f', hdisj, hmeas, hcover, happrox, hselect⟩
  refine ⟨c, hcpos, hcη, t, f', hdisj, hmeas, hcover, happrox, ?_, ?_⟩
  · intro n
    rcases hselect hsne n with ⟨y, hy, hfy⟩
    rw [hfy]
    exact ⟨y, hsub hy, rfl⟩
  · apply norm_integral_graphCartesianCoordinateAreaDensity_sub_tsum_frozen_le_of_isCompact
      hf hK hs hsub hcover hdisj hmeas
      (fun n ↦ by
        rcases hselect hsne n with ⟨y, hy, hfy⟩
        rw [hfy]
        exact ⟨y, hsub hy, rfl⟩)
    intro n
    apply norm_setIntegral_graphCartesianCoordinateAreaDensity_sub_frozen_le_of_modulus
      hf hK (hs.inter (hmeas n)) (fun x hx ↦ hsub hx.1)
      (by
        rcases hselect hsne n with ⟨y, hy, hfy⟩
        rw [hfy]
        exact ⟨y, hsub hy, rfl⟩)
      (happrox n) hδ hcδ

/- The two preceding consumers compose into the exact one-piece statement needed by a future
   tangent-partition limit: derivative approximation gives an integral error after the compact
   uniform-continuity modulus is made explicit. -/
theorem norm_setIntegral_graphCartesianCoordinateAreaDensity_sub_frozen_le_of_approximatesLinearOn
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) {A : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hA : A ∈ fderiv ℝ f '' K)
    {c : ℝ≥0} (happrox : ApproximatesLinearOn f A s c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ((c : ℝ) ≤ δ →
      ‖(∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) -
          ∫ x in s, (graphDifferential A).toLinearMap.normDet ∂volume‖ ≤
        ε * (volume.real s)) := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    ae_dist_graphDifferential_normDet_fderiv_le_of_approximatesLinearOn
      hf hK hs hsub hA happrox hε
  refine ⟨δ, hδpos, fun hcδ ↦ ?_⟩
  exact norm_setIntegral_graphCartesianCoordinateAreaDensity_sub_frozen_le_of_isCompact
    hf hK hs hsub
      (by
        simpa only [graphDifferential_fderiv_normDet_eq_graphCartesianCoordinateAreaDensity] using
          hδ hcδ)

/-- The nonnegative Cartesian coordinate density is continuous for a `C¹` graph height. -/
theorem continuous_graphCartesianCoordinateAreaDensityNNReal
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (graphCartesianCoordinateAreaDensityNNReal f) :=
  continuous_real_toNNReal.comp (continuous_graphCartesianCoordinateAreaDensity hf)

/-- The coordinate `withDensity` measure built from the exact Cartesian tangent density of a
global graph.  This is not a definition of the graph's induced measure. -/
noncomputable def graphCartesianCoordinateAreaMeasure (f : WithLp 2 (ℝ × ℝ) → ℝ) :
    Measure (WithLp 2 (ℝ × ℝ)) :=
  volume.withDensity (fun x ↦ (graphCartesianCoordinateAreaDensityNNReal f x : ENNReal))

/-- The Cartesian coordinate candidate has the expected `withDensity` integral formula for a
`C¹` graph height.  The density is the actual `fderiv`-based tangent density above; this remains
a coordinate-measure identity and does not identify the measure with Hausdorff or induced area. -/
theorem lintegral_graphCartesianCoordinateAreaMeasure
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {g : WithLp 2 (ℝ × ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ x, g x ∂(graphCartesianCoordinateAreaMeasure f) =
      ∫⁻ x, (graphCartesianCoordinateAreaDensityNNReal f x : ENNReal) * g x ∂volume := by
  rw [graphCartesianCoordinateAreaMeasure]
  simpa only [Pi.mul_apply] using
    (lintegral_withDensity_eq_lintegral_mul volume
      (continuous_graphCartesianCoordinateAreaDensityNNReal hf).measurable.coe_nnreal_ennreal hg)

/- The explicit Cartesian candidate dominates base volume.  This is a coordinate-measure
   comparison only; it does not identify the candidate with Hausdorff or induced area. -/
theorem volume_le_graphCartesianCoordinateAreaMeasure
    (f : WithLp 2 (ℝ × ℝ) → ℝ) :
    volume ≤ graphCartesianCoordinateAreaMeasure f := by
  rw [graphCartesianCoordinateAreaMeasure]
  calc
    volume = volume.withDensity (fun _ ↦ (1 : ENNReal)) := by
      have hfun : (fun _ : WithLp 2 (ℝ × ℝ) ↦ (1 : ENNReal)) =
          (1 : WithLp 2 (ℝ × ℝ) → ENNReal) := by
        funext x
        simp
      rw [hfun]
      exact (withDensity_one (μ := volume)).symm
    _ ≤ volume.withDensity (fun x ↦
        (graphCartesianCoordinateAreaDensityNNReal f x : ENNReal)) := by
      apply withDensity_mono
      exact Filter.Eventually.of_forall (fun x ↦ by
        exact ENNReal.coe_le_coe.mpr (one_le_graphCartesianCoordinateAreaDensityNNReal f x))

/- The Cartesian coordinate candidate and base volume have the same null sets.  This is a
   measure-class statement for the explicit coordinate construction only, not an area formula. -/
theorem graphCartesianCoordinateAreaMeasure_mutuallyAbsolutelyContinuous
    (f : WithLp 2 (ℝ × ℝ) → ℝ) :
    graphCartesianCoordinateAreaMeasure f ≪ volume ∧
      volume ≪ graphCartesianCoordinateAreaMeasure f := by
  constructor
  · unfold graphCartesianCoordinateAreaMeasure
    exact withDensity_absolutelyContinuous _ _
  · exact Measure.absolutelyContinuous_of_le (volume_le_graphCartesianCoordinateAreaMeasure f)

/-- The actual global graph map transports its Cartesian coordinate-area candidate to the
ambient carrier.  This pushforward construction alone makes no Hausdorff or intrinsic claim. -/
noncomputable def graphCartesianCoordinateAreaMeasureOnAmbient
    (f : WithLp 2 (ℝ × ℝ) → ℝ) : Measure (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :=
  Measure.map (graphMap f) (graphCartesianCoordinateAreaMeasure f)

/-- The ambient Cartesian coordinate candidate evaluates measurable ambient sets through the
actual global graph preimage.  This is the defining pushforward computation, not an area formula. -/
theorem graphCartesianCoordinateAreaMeasureOnAmbient_apply
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f)
    {s : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))} (hs : MeasurableSet s) :
    (graphCartesianCoordinateAreaMeasureOnAmbient f) s =
      (graphCartesianCoordinateAreaMeasure f) ((graphMap f) ⁻¹' s) := by
  rw [graphCartesianCoordinateAreaMeasureOnAmbient,
    Measure.map_apply (continuous_graphMap hf).measurable hs]

/-- Integrating a measurable ambient test against the Cartesian coordinate candidate is exactly
integration of its pullback along the actual global graph map.  It makes no Hausdorff or induced
area assertion. -/
theorem lintegral_graphCartesianCoordinateAreaMeasureOnAmbient
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f)
    {g : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ y, g y ∂(graphCartesianCoordinateAreaMeasureOnAmbient f) =
      ∫⁻ x, g (graphMap f x) ∂(graphCartesianCoordinateAreaMeasure f) := by
  rw [graphCartesianCoordinateAreaMeasureOnAmbient,
    lintegral_map hg (continuous_graphMap hf).measurable]

/-- The ambient Cartesian candidate integrates a measurable test by the actual graph `fderiv`
density on the source.  This is the complete coordinate pushforward formula; it remains weaker
than the missing identification with two-dimensional Hausdorff or induced graph area. -/
theorem lintegral_graphCartesianCoordinateAreaMeasureOnAmbient_eq_density_mul_pullback
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {g : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ y, g y ∂(graphCartesianCoordinateAreaMeasureOnAmbient f) =
      ∫⁻ x, (graphCartesianCoordinateAreaDensityNNReal f x : ENNReal) *
        g (graphMap f x) ∂volume := by
  calc
    ∫⁻ y, g y ∂(graphCartesianCoordinateAreaMeasureOnAmbient f) =
        ∫⁻ x, g (graphMap f x) ∂(graphCartesianCoordinateAreaMeasure f) :=
      lintegral_graphCartesianCoordinateAreaMeasureOnAmbient hf.continuous hg
    _ = ∫⁻ x, (graphCartesianCoordinateAreaDensityNNReal f x : ENNReal) *
          g (graphMap f x) ∂volume := by
      simpa only [Function.comp_apply] using
        (lintegral_graphCartesianCoordinateAreaMeasure hf
          (hg.comp (continuous_graphMap hf.continuous).measurable))

/-- On a fixed linear height, the new Cartesian candidate reduces to the constant tangent
norm-determinant density.  This is an affine calibration only, not a nonlinear area formula. -/
theorem graphCartesianCoordinateAreaDensity_linear
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    graphCartesianCoordinateAreaDensity (fun y ↦ f' y) x =
      (graphDifferential f').toLinearMap.normDet := by
  simpa [graphCartesianCoordinateAreaDensity, ContinuousLinearMap.fderiv] using
    (graphDifferential_normDet_eq_cartesianAreaDensity f').symm

/-- In the affine case, the Cartesian coordinate source measure is exactly constant
`normDet` times source volume.  This does not extend the calibration to nonlinear graphs. -/
theorem graphCartesianCoordinateAreaMeasure_linear_eq_normDet_smul_volume
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :
    graphCartesianCoordinateAreaMeasure (fun x ↦ f' x) =
      ENNReal.ofReal (graphDifferential f').toLinearMap.normDet • volume := by
  rw [graphCartesianCoordinateAreaMeasure]
  have hdensity : (fun x : WithLp 2 (ℝ × ℝ) ↦
      (graphCartesianCoordinateAreaDensityNNReal (fun y ↦ f' y) x : ENNReal)) =
      fun _ ↦ ENNReal.ofReal (graphDifferential f').toLinearMap.normDet := by
    funext x
    rw [graphCartesianCoordinateAreaDensityNNReal, graphCartesianCoordinateAreaDensity_linear]
    exact ENNReal.ofNNReal_toNNReal _
  rw [hdensity, withDensity_const]

/-- The affine global graph candidate is exactly Euclidean two-dimensional Hausdorff measure on
the linear graph range.  This is a sanity check for the candidate pipeline using Mathlib's fixed
linear-map theorem; it makes no claim for a nonlinear `C¹` graph. -/
theorem map_graphCartesianCoordinateAreaMeasure_linear_eq_euclideanHausdorffMeasure_restrict_range
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :
    graphCartesianCoordinateAreaMeasureOnAmbient (fun x ↦ f' x) =
      μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))].restrict (Set.range (graphDifferential f')) := by
  rw [graphCartesianCoordinateAreaMeasureOnAmbient, graphMap_linear_eq_graphDifferential,
    graphCartesianCoordinateAreaMeasure_linear_eq_normDet_smul_volume]
  exact map_normDet_smul_volume_graphDifferential_eq_euclideanHausdorffMeasure_restrict_range f'

/-- The Cartesian `WithLp` graph source is genuinely two-dimensional. -/
theorem finrank_cartesianGraphSource : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
  calc
    Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = Module.finrank ℝ (ℝ × ℝ) :=
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq
    _ = 2 := by
      rw [Module.finrank_prod]
      norm_num

/- The coarse tangent comparison has a normalized-Hausdorff form whose source measure is the
   ordinary coordinate volume.  The conversion is explicit: the same positive Hausdorff
   normalizing scalar multiplies both raw two-dimensional Hausdorff measures, while `μHE[2]` on
   the two-dimensional source is exactly `volume`.  This remains a coarse inequality, not the
   nonlinear graph area formula. -/
theorem euclideanHausdorffMeasure_graphMap_image_le_of_approximatesLinearOn_normDet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    {s : Set (WithLp 2 (ℝ × ℝ))} {c : ℝ≥0}
    (happrox : ApproximatesLinearOn f f' s c) :
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) ≤
      (↑(c + 1) : ENNReal) ^ (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
        ENNReal.ofReal (graphDifferential f').normDet * volume s := by
  let a : ℝ≥0 :=
    Measure.addHaarScalarFactor
      (volume : Measure (EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (WithLp 2 (ℝ × ℝ))))))
      μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)]
  have hsource :
      (μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] :
        Measure (WithLp 2 (ℝ × ℝ))) = volume :=
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have hsource_set :
      (a : ENNReal) *
          μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] s = volume s := by
    have h := congrArg (fun m : Measure (WithLp 2 (ℝ × ℝ)) ↦ m s) hsource
    simpa only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
      NNReal.smul_def, ENNReal.smul_def, smul_eq_mul, a] using h
  have hraw :
      μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] (graphMap f '' s) ≤
        (↑(c + 1) : ENNReal) ^
            (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
          ENNReal.ofReal (graphDifferential f').normDet *
            μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] s := by
    exact hausdorffMeasure_graphMap_image_le_of_approximatesLinearOn_normDet happrox
  calc
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) =
        (a : ENNReal) *
          μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] (graphMap f '' s) := by
      simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
        NNReal.smul_def, ENNReal.smul_def, smul_eq_mul, a]
    _ ≤ (a : ENNReal) *
        ((↑(c + 1) : ENNReal) ^
            (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
          ENNReal.ofReal (graphDifferential f').normDet *
            μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] s) :=
      by simpa [mul_comm] using mul_le_mul_right hraw (a : ENNReal)
    _ = (↑(c + 1) : ENNReal) ^
          (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
        ENNReal.ofReal (graphDifferential f').normDet * volume s := by
      rw [← hsource_set]
      ac_rfl

/- The matching lower coarse comparison has the same source-volume normalization.  It remains a
   one-sided bound for the frozen tangent density, not an identification with nonlinear graph
   area. -/
theorem euclideanHausdorffMeasure_graphDifferential_image_le_of_approximatesLinearOn_normDet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    {s : Set (WithLp 2 (ℝ × ℝ))} {c : ℝ≥0}
    (happrox : ApproximatesLinearOn f f' s c) :
    ENNReal.ofReal (graphDifferential f').normDet * volume s ≤
      (↑(c + 1) : ENNReal) ^ (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
        μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) := by
  let a : ℝ≥0 :=
    Measure.addHaarScalarFactor
      (volume : Measure (EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (WithLp 2 (ℝ × ℝ))))))
      μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)]
  have hsource :
      (μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] :
        Measure (WithLp 2 (ℝ × ℝ))) = volume :=
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have hsource_set :
      (a : ENNReal) *
          μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] s = volume s := by
    have h := congrArg (fun m : Measure (WithLp 2 (ℝ × ℝ)) ↦ m s) hsource
    simpa only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
      NNReal.smul_def, ENNReal.smul_def, smul_eq_mul, a] using h
  have hraw :
      ENNReal.ofReal (graphDifferential f').normDet *
          μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] s ≤
        (↑(c + 1) : ENNReal) ^ (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
          μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] (graphMap f '' s) := by
    exact hausdorffMeasure_graphDifferential_image_le_of_approximatesLinearOn_normDet happrox
  calc
    ENNReal.ofReal (graphDifferential f').normDet * volume s =
        (a : ENNReal) *
          (ENNReal.ofReal (graphDifferential f').normDet *
            μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] s) := by
      rw [← hsource_set]
      ac_rfl
    _ ≤ (a : ENNReal) *
        ((↑(c + 1) : ENNReal) ^
            (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
          μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] (graphMap f '' s)) := by
      simpa [mul_comm] using mul_le_mul_right hraw (a : ENNReal)
    _ = (↑(c + 1) : ENNReal) ^
          (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
        μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) := by
      simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
        NNReal.smul_def, ENNReal.smul_def, smul_eq_mul, a]
      ac_rfl

/- The countable upper comparison can likewise be expressed with ordinary source volume.  This
   exposes the source-side frozen-density tsum needed by a future partition limit, but remains
   one-sided coarse control and not a nonlinear area formula. -/
theorem euclideanHausdorffMeasure_graphMap_image_le_of_countable_approximatesLinearOn_normDet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (WithLp 2 (ℝ × ℝ))}
    {t : ℕ → Set (WithLp 2 (ℝ × ℝ))}
    {f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ} {c : ℝ≥0}
    (hcover : s ⊆ ⋃ n, t n)
    (happrox : ∀ n, ApproximatesLinearOn f (f' n) (s ∩ t n) c) :
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) ≤
      ∑' n, (↑(c + 1) : ENNReal) ^
          (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
        ENNReal.ofReal (graphDifferential (f' n)).normDet * volume (s ∩ t n) := by
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    calc
      Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = Module.finrank ℝ (ℝ × ℝ) :=
        (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq
      _ = 2 := by rw [Module.finrank_prod]; norm_num
  let a : ℝ≥0 :=
    Measure.addHaarScalarFactor
      (volume : Measure (EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (WithLp 2 (ℝ × ℝ))))))
      μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)]
  have hsource :
      (μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] :
        Measure (WithLp 2 (ℝ × ℝ))) = volume :=
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have hsource_set (u : Set (WithLp 2 (ℝ × ℝ))) :
      (a : ENNReal) * μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] u = volume u := by
    have h := congrArg (fun m : Measure (WithLp 2 (ℝ × ℝ)) ↦ m u) hsource
    simpa only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
      NNReal.smul_def, ENNReal.smul_def, smul_eq_mul, a] using h
  have hraw₂ := hausdorffMeasure_graphMap_image_le_of_countable_approximatesLinearOn_normDet
    (f := f) (s := s) (t := t) (f' := f') (c := c) hcover happrox
  have hraw :
      μH[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) ≤
        ∑' n, (↑(c + 1) : ENNReal) ^
            (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
          ENNReal.ofReal (graphDifferential (f' n)).normDet *
            μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] (s ∩ t n) := by
    simpa [hdim] using hraw₂
  calc
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) =
        (a : ENNReal) *
          μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] (graphMap f '' s) := by
      simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
        NNReal.smul_def, ENNReal.smul_def, smul_eq_mul, a]
    _ ≤ (a : ENNReal) *
        (∑' n, (↑(c + 1) : ENNReal) ^
            (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
          ENNReal.ofReal (graphDifferential (f' n)).normDet *
            μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] (s ∩ t n)) := by
      exact mul_le_mul_right hraw (a : ENNReal)
    _ = ∑' n, (↑(c + 1) : ENNReal) ^
          (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
        ENNReal.ofReal (graphDifferential (f' n)).normDet * volume (s ∩ t n) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      rw [← hsource_set (s ∩ t n)]
      ac_rfl

/- The reverse countable comparison has the same ordinary source-volume normalization.  The
   cover remains explicitly measurable and pairwise disjoint, and this is still only a coarse
   lower bound rather than the nonlinear graph area formula. -/
theorem euclideanHausdorffMeasure_graphDifferential_image_le_of_countable_approximatesLinearOn_normDet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (WithLp 2 (ℝ × ℝ))}
    {t : ℕ → Set (WithLp 2 (ℝ × ℝ))}
    {f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ} {c : ℝ≥0}
    (hf : Continuous f) (hs : MeasurableSet s)
    (hcover : s ⊆ ⋃ n, t n)
    (hdisj : Pairwise (Disjoint on t))
    (hmeas : ∀ n, MeasurableSet (t n))
    (happrox : ∀ n, ApproximatesLinearOn f (f' n) (s ∩ t n) c) :
    ∑' n, ENNReal.ofReal (graphDifferential (f' n)).normDet * volume (s ∩ t n) ≤
      (↑(c + 1) : ENNReal) ^
          (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
        μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) := by
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    calc
      Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = Module.finrank ℝ (ℝ × ℝ) :=
        (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq
      _ = 2 := by rw [Module.finrank_prod]; norm_num
  let a : ℝ≥0 :=
    Measure.addHaarScalarFactor
      (volume : Measure (EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (WithLp 2 (ℝ × ℝ))))))
      μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)]
  have hsource :
      (μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] :
        Measure (WithLp 2 (ℝ × ℝ))) = volume :=
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have hsource_set (u : Set (WithLp 2 (ℝ × ℝ))) :
      (a : ENNReal) * μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] u = volume u := by
    have h := congrArg (fun m : Measure (WithLp 2 (ℝ × ℝ)) ↦ m u) hsource
    simpa only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
      NNReal.smul_def, ENNReal.smul_def, smul_eq_mul, a] using h
  have hraw₂ := tsum_normDet_mul_hausdorffMeasure_le_of_countable_approximatesLinearOn_normDet
    (f := f) (s := s) (t := t) (f' := f') (c := c) hf hs hcover hdisj hmeas happrox
  have hraw :
      (∑' n, ENNReal.ofReal (graphDifferential (f' n)).normDet *
          μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] (s ∩ t n)) ≤
        (↑(c + 1) : ENNReal) ^
            (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
          μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] (graphMap f '' s) := by
    simpa [hdim] using hraw₂
  calc
    ∑' n, ENNReal.ofReal (graphDifferential (f' n)).normDet * volume (s ∩ t n) =
        (a : ENNReal) *
          (∑' n, ENNReal.ofReal (graphDifferential (f' n)).normDet *
            μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] (s ∩ t n)) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      rw [← hsource_set (s ∩ t n)]
      ac_rfl
    _ ≤ (a : ENNReal) *
        ((↑(c + 1) : ENNReal) ^
            (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
          μH[(Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)] (graphMap f '' s)) := by
      exact mul_le_mul_right hraw (a : ENNReal)
    _ = (↑(c + 1) : ENNReal) ^
          (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
        μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) := by
      simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
        NNReal.smul_def, ENNReal.smul_def, smul_eq_mul, a]
      ac_rfl

/- The normalized countable bounds can be consumed together without hiding their distinct
   hypotheses: the lower side needs a measurable disjoint cover, while the upper side only needs
   a cover.  This is a coarse squeeze package, not the nonlinear area formula. -/
theorem euclideanHausdorffMeasure_graphMap_image_between_of_countable_approximatesLinearOn_normDet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (WithLp 2 (ℝ × ℝ))}
    {t : ℕ → Set (WithLp 2 (ℝ × ℝ))}
    {f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ} {c : ℝ≥0}
    (hf : Continuous f) (hs : MeasurableSet s)
    (hcover : s ⊆ ⋃ n, t n)
    (hdisj : Pairwise (Disjoint on t))
    (hmeas : ∀ n, MeasurableSet (t n))
    (happrox : ∀ n, ApproximatesLinearOn f (f' n) (s ∩ t n) c) :
    (∑' n, ENNReal.ofReal (graphDifferential (f' n)).normDet * volume (s ∩ t n)) ≤
          (↑(c + 1) : ENNReal) ^
              (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
            μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) ∧
      μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) ≤
        ∑' n, (↑(c + 1) : ENNReal) ^
            (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
          ENNReal.ofReal (graphDifferential (f' n)).normDet * volume (s ∩ t n) := by
  exact ⟨
    euclideanHausdorffMeasure_graphDifferential_image_le_of_countable_approximatesLinearOn_normDet
      hf hs hcover hdisj hmeas happrox,
    euclideanHausdorffMeasure_graphMap_image_le_of_countable_approximatesLinearOn_normDet
      hcover happrox⟩

/- The countable coarse squeeze becomes an exact Hausdorff-measure identification only after the
   two independent limits are supplied: the frozen tangent-density sums must converge, and the
   common distortion factors must converge to one.  Keeping these premises explicit prevents this
   consumer from masquerading as the nonlinear area formula. -/
theorem euclideanHausdorffMeasure_graphMap_image_eq_of_tendsto_countable_approximatesLinearOn_normDet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (WithLp 2 (ℝ × ℝ))}
    {t : ℕ → ℕ → Set (WithLp 2 (ℝ × ℝ))}
    {f' : ℕ → ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    {c : ℕ → ℝ≥0} {I : ENNReal}
    (hf : Continuous f) (hs : MeasurableSet s)
    (hcover : ∀ k, s ⊆ ⋃ n, t k n)
    (hdisj : ∀ k, Pairwise (Disjoint on t k))
    (hmeas : ∀ k n, MeasurableSet (t k n))
    (happrox : ∀ k n, ApproximatesLinearOn f (f' k n) (s ∩ t k n) (c k))
    (hS : Tendsto
      (fun k ↦ ∑' n, ENNReal.ofReal (graphDifferential (f' k n)).normDet *
        volume (s ∩ t k n)) atTop (𝓝 I))
    (hc : Tendsto
      (fun k ↦ (↑(c k + 1) : ENNReal) ^
        (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)) atTop (𝓝 1)) :
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) = I := by
  let S : ℕ → ENNReal := fun k ↦
    ∑' n, ENNReal.ofReal (graphDifferential (f' k n)).normDet * volume (s ∩ t k n)
  let C : ℕ → ENNReal := fun k ↦
    (↑(c k + 1) : ENNReal) ^ (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)
  have hS' : Tendsto S atTop (𝓝 I) := by
    simpa [S] using hS
  have hC' : Tendsto C atTop (𝓝 1) := by
    simpa [C] using hc
  apply ennreal_eq_of_tendsto_mul_bounds (S := S) (c := C)
    (M := μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s))
    (I := I) hS' hC'
  · intro k
    calc
      μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) ≤
          ∑' n, (↑(c k + 1) : ENNReal) ^
              (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) *
            (ENNReal.ofReal (graphDifferential (f' k n)).normDet *
              volume (s ∩ t k n)) := by
        simpa only [mul_assoc] using
          (euclideanHausdorffMeasure_graphMap_image_between_of_countable_approximatesLinearOn_normDet
            hf hs (hcover k) (hdisj k) (fun n ↦ hmeas k n) (fun n ↦ happrox k n)).2
      _ = C k * S k := by
        rw [ENNReal.tsum_mul_left]
  · intro k
    simpa [C, S] using
      (euclideanHausdorffMeasure_graphMap_image_between_of_countable_approximatesLinearOn_normDet
        hf hs (hcover k) (hdisj k) (fun n ↦ hmeas k n) (fun n ↦ happrox k n)).1

/- The distortion-factor convergence used above follows from the simpler analytic condition
   `c k → 0`.  This is only scalar ENNReal continuity; it does not supply the density-sum limit. -/
theorem tendsto_ennreal_one_add_nnreal_rpow_finrank_of_tendsto_zero
    {c : ℕ → ℝ≥0}
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto
      (fun k ↦ (↑(c k + 1) : ENNReal) ^
        (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)) atTop (𝓝 1) := by
  have hcoe : Tendsto (fun k ↦ (c k : ENNReal)) atTop (𝓝 0) := by
    change Tendsto (fun k ↦ ENNReal.ofNNReal (c k)) atTop (𝓝 (ENNReal.ofNNReal 0))
    exact (ENNReal.continuous_coe.tendsto 0).comp hc
  have hadd : Tendsto (fun k ↦ (c k : ENNReal) + 1) atTop (𝓝 1) := by
    simpa using hcoe.add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ENNReal)) atTop (𝓝 1))
  simpa using hadd.ennrpow_const
    (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ)

/- The global partition error estimate has a direct sequential consumer.  This is the honest
   frozen-density limit: it uses only the scalar error bound and does not identify the limit with
   Hausdorff measure or an induced graph area. -/
theorem tendsto_tsum_frozen_graph_density_setIntegrals_of_global_error
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (WithLp 2 (ℝ × ℝ))}
    {t : ℕ → ℕ → Set (WithLp 2 (ℝ × ℝ))}
    {f' : ℕ → ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (herror : ∀ k,
      ‖(∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) -
          ∑' n, ∫ x in s ∩ t k n,
            (graphDifferential (f' k n)).toLinearMap.normDet ∂volume‖ ≤
        ε k * volume.real s) :
    Tendsto
      (fun k ↦ ∑' n, ∫ x in s ∩ t k n,
        (graphDifferential (f' k n)).toLinearMap.normDet ∂volume) atTop
      (𝓝 (∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hscale : Tendsto (fun k ↦ ε k * volume.real s) atTop (𝓝 0) := by
    simpa using hε.mul_const (volume.real s)
  have hnonneg : ∀ k,
      0 ≤ ‖(∑' n, ∫ x in s ∩ t k n,
        (graphDifferential (f' k n)).toLinearMap.normDet ∂volume) -
          (∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume)‖ := by
    intro k
    exact norm_nonneg _
  apply squeeze_zero hnonneg
  · intro k
    simpa only [norm_sub_rev] using herror k
  · exact hscale

/- Choosing the approximation scale as `1 / (k + 1)` turns the preceding arbitrary-scale
   partition theorem into one honest sequence.  The returned data are still coordinate patches
   and supplied tangent maps; no geometric end or nonlinear area identification is inferred. -/
theorem exists_tendsto_global_graphCartesianCoordinateAreaDensity_error_partition_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) (hsne : s.Nonempty) :
    ∃ (c : ℕ → ℝ≥0) (t : ℕ → ℕ → Set (WithLp 2 (ℝ × ℝ)))
      (f' : ℕ → ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ),
      Tendsto c atTop (𝓝 0) ∧
        (∀ k, 0 < c k) ∧
          (∀ k, c k ≤ 1 / ((k : ℝ≥0) + 1)) ∧
            (∀ k, Pairwise (Disjoint on t k)) ∧
              (∀ k n, MeasurableSet (t k n)) ∧
                (∀ k, s ⊆ ⋃ n, t k n) ∧
                  (∀ k n, ApproximatesLinearOn f (f' k n) (s ∩ t k n) (c k)) ∧
                    (∀ k n, f' k n ∈ fderiv ℝ f '' K) ∧
                      (∀ k,
                        ‖(∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) -
                            ∑' n, ∫ x in s ∩ t k n,
                              (graphDifferential (f' k n)).toLinearMap.normDet ∂volume‖ ≤
                          (1 / ((k : ℝ) + 1)) * volume.real s) := by
  let η : ℕ → ℝ≥0 := fun k ↦ 1 / ((k : ℝ≥0) + 1)
  have hηpos : ∀ k, 0 < η k := by
    intro k
    dsimp [η]
    positivity
  have hex : ∀ k, ∃ (c : ℝ≥0), 0 < c ∧ (c : ℝ) ≤ (η k : ℝ) ∧
      ∃ (t : ℕ → Set (WithLp 2 (ℝ × ℝ)))
        (f' : ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ),
        Pairwise (Disjoint on t) ∧
          (∀ n, MeasurableSet (t n)) ∧
            (s ⊆ ⋃ n, t n) ∧
              (∀ n, ApproximatesLinearOn f (f' n) (s ∩ t n) c) ∧
                (∀ n, f' n ∈ fderiv ℝ f '' K) ∧
                  ‖(∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) -
                      ∑' n, ∫ x in s ∩ t n,
                        (graphDifferential (f' n)).toLinearMap.normDet ∂volume‖ ≤
                    (η k : ℝ) * volume.real s := by
    intro k
    simpa only [η] using
      (exists_partition_global_graphCartesianCoordinateAreaDensity_error_with_approx_le_of_isCompact
        hf hK hs hsub hsne (ε := (η k : ℝ)) (by positivity) (η := η k) (hηpos k))
  choose c hcpos hcη t f' hdisj hmeas hcover happrox hA herror using hex
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa [η] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hc : Tendsto c atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη
      (Eventually.of_forall (fun k ↦ by positivity))
      (Eventually.of_forall hcη)
  refine ⟨c, t, f', hc, hcpos, ?_, hdisj, ?_, hcover, ?_, ?_, ?_⟩
  · intro k
    exact NNReal.coe_le_coe.mp (hcη k)
  · intro k n
    exact hmeas k n
  · intro k n
    exact happrox k n
  · intro k n
    exact hA k n
  · intro k
    simpa [η] using herror k

/- The sequence package and the scalar squeeze consumer compose without any hidden choice of a
   graph-area measure: the frozen coordinate sums converge to the coordinate-density integral. -/
theorem exists_tendsto_global_graphCartesianCoordinateAreaDensity_error_partition_with_frozen_limit_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) (hsne : s.Nonempty) :
    ∃ (c : ℕ → ℝ≥0) (t : ℕ → ℕ → Set (WithLp 2 (ℝ × ℝ)))
      (f' : ℕ → ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ),
      Tendsto c atTop (𝓝 0) ∧
        (∀ k, 0 < c k) ∧
          (∀ k, c k ≤ 1 / ((k : ℝ≥0) + 1)) ∧
            (∀ k, Pairwise (Disjoint on t k)) ∧
              (∀ k n, MeasurableSet (t k n)) ∧
                (∀ k, s ⊆ ⋃ n, t k n) ∧
                  (∀ k n, ApproximatesLinearOn f (f' k n) (s ∩ t k n) (c k)) ∧
                    (∀ k n, f' k n ∈ fderiv ℝ f '' K) ∧
                      Tendsto
                        (fun k ↦ ∑' n, ∫ x in s ∩ t k n,
                          (graphDifferential (f' k n)).toLinearMap.normDet ∂volume) atTop
                        (𝓝 (∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume)) := by
  rcases exists_tendsto_global_graphCartesianCoordinateAreaDensity_error_partition_of_isCompact
      hf hK hs hsub hsne with
    ⟨c, t, f', hc, hcpos, hcη, hdisj, hmeas, hcover, happrox, hA, herror⟩
  have hε : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsum := tendsto_tsum_frozen_graph_density_setIntegrals_of_global_error
    (t := t) (f' := f') hε herror
  refine ⟨c, t, f', hc, hcpos, hcη, hdisj, hmeas, hcover, happrox, hA, hsum⟩

/- The real frozen set-integral limit has an ENNReal counterpart.  This is the typed conversion
   needed by the countable Hausdorff squeeze above: each frozen integrand is a nonnegative
   constant, its set integral is converted using finite compact-source measure, and Mathlib's
   `ofReal_tsum_of_nonneg` is applied only after genuine real summability has been established.
   No nonlinear area formula or induced graph measure is hidden in this conversion. -/
theorem tendsto_ennreal_tsum_frozen_graph_density_setIntegrals_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K)
    {t : ℕ → ℕ → Set (WithLp 2 (ℝ × ℝ))}
    (hcover : ∀ k, s ⊆ ⋃ n, t k n)
    (hdisj : ∀ k, Pairwise (Disjoint on t k))
    (hmeas : ∀ k n, MeasurableSet (t k n))
    {f' : ℕ → ℕ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hA : ∀ k n, f' k n ∈ fderiv ℝ f '' K)
    (hsum : Tendsto
      (fun k ↦ ∑' n, ∫ x in s ∩ t k n,
        (graphDifferential (f' k n)).toLinearMap.normDet ∂volume) atTop
      (𝓝 (∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume))) :
    Tendsto
      (fun k ↦ ∑' n, ENNReal.ofReal (graphDifferential (f' k n)).toLinearMap.normDet *
        volume (s ∩ t k n)) atTop
      (𝓝 (ENNReal.ofReal (∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume))) := by
  let a : ℕ → ℕ → ℝ := fun k n ↦
    ∫ x in s ∩ t k n, (graphDifferential (f' k n)).toLinearMap.normDet ∂volume
  have hsum_a : ∀ k, Summable (a k) := by
    intro k
    dsimp [a]
    exact summable_frozen_graph_density_setIntegrals_of_isCompact hf hK hs hsub
      (hcover k) (hdisj k) (fun n ↦ hmeas k n) (fun n ↦ hA k n)
  have hfinite : ∀ k n, volume (s ∩ t k n) ≠ (⊤ : ENNReal) := by
    intro k n
    have hKtop : volume K < (⊤ : ENNReal) :=
      lt_top_iff_ne_top.mpr hK.measure_ne_top
    exact (lt_of_le_of_lt (measure_mono ((inter_subset_left).trans hsub)) hKtop).ne
  have hterm : ∀ k n,
      ENNReal.ofReal (a k n) =
        ENNReal.ofReal (graphDifferential (f' k n)).toLinearMap.normDet *
          volume (s ∩ t k n) := by
    intro k n
    have hdet : 0 ≤ (graphDifferential (f' k n)).toLinearMap.normDet :=
      LinearMap.normDet_nonneg _
    have hconst : a k n =
        (graphDifferential (f' k n)).toLinearMap.normDet * volume.real (s ∩ t k n) := by
      dsimp [a]
      rw [setIntegral_const, smul_eq_mul]
      exact mul_comm _ _
    rw [hconst, ENNReal.ofReal_mul hdet, measureReal_def,
      ENNReal.ofReal_toReal (hfinite k n)]
  have hsum_ennreal : ∀ k,
      ENNReal.ofReal (∑' n, a k n) =
        ∑' n, ENNReal.ofReal (a k n) := by
    intro k
    apply ENNReal.ofReal_tsum_of_nonneg
    · intro n
      dsimp [a]
      exact setIntegral_nonneg (hs.inter (hmeas k n)) (fun _ _ ↦
        LinearMap.normDet_nonneg _)
    · exact hsum_a k
  have hsum_ofReal : Tendsto (fun k ↦ ENNReal.ofReal (∑' n, a k n)) atTop
      (𝓝 (ENNReal.ofReal (∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume))) :=
    ENNReal.tendsto_ofReal hsum
  simpa only [a, hsum_ennreal, hterm] using hsum_ofReal

/- The preceding ENNReal conversion now closes the compact C¹ graph area theorem.  The proof
   consumes the countable frozen-density squeeze and its vanishing distortion factors; it is a
   genuine Hausdorff-measure identity for this Euclidean graph map.  It remains a coordinate graph
   theorem: no induced metric on a paper surface, conformal end, or Huber--Osserman input is
   inferred from it. -/
theorem euclideanHausdorffMeasure_graphMap_image_eq_coordinateAreaMeasure_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K s : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) :
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) =
      ENNReal.ofReal (∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) := by
  rcases eq_empty_or_nonempty s with rfl | hsne
  · simp
  · rcases exists_tendsto_global_graphCartesianCoordinateAreaDensity_error_partition_with_frozen_limit_of_isCompact
      hf hK hs hsub hsne with
    ⟨c, t, f', hc, -, hcη, hdisj, hmeas, hcover, happrox, hA, hsum⟩
    have hS := tendsto_ennreal_tsum_frozen_graph_density_setIntegrals_of_isCompact
      hf hK hs hsub hcover hdisj hmeas hA hsum
    have hC := tendsto_ennreal_one_add_nnreal_rpow_finrank_of_tendsto_zero hc
    exact euclideanHausdorffMeasure_graphMap_image_eq_of_tendsto_countable_approximatesLinearOn_normDet
      hf.continuous hs hcover hdisj hmeas happrox hS hC

/- A bounded measurable source has compact closure in the finite-dimensional graph domain, so the
   compact theorem immediately gives the bounded-source form.  This is the first noncompact
   bookkeeping extension of the coordinate graph formula; it still says nothing about the paper's
   exterior end, polar exhaustion, or induced geometric area. -/
theorem euclideanHausdorffMeasure_graphMap_image_eq_coordinateAreaMeasure_of_isBounded
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {s : Set (WithLp 2 (ℝ × ℝ))} (hs : MeasurableSet s)
    (hbounded : Bornology.IsBounded s) :
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) =
      ENNReal.ofReal (∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) := by
  have hK : IsCompact (closure s) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbounded.closure⟩
  exact euclideanHausdorffMeasure_graphMap_image_eq_coordinateAreaMeasure_of_isCompact
    hf hK hs subset_closure

/- The bounded-source identity extends to an arbitrary measurable source whenever the named
   coordinate density is integrable there.  The proof uses the canonical disjointed closed-ball
   exhaustion, so it is a genuine noncompact graph-carrier theorem.  It still concerns the explicit
   Euclidean graph map and coordinate density only; no intrinsic end or induced-area statement is
   inferred. -/
theorem euclideanHausdorffMeasure_graphMap_image_eq_coordinateAreaMeasure_of_integrableOn
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {s : Set (WithLp 2 (ℝ × ℝ))} (hs : MeasurableSet s)
    (hint : IntegrableOn (graphCartesianCoordinateAreaDensity f) s volume) :
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) =
      ENNReal.ofReal (∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) := by
  let u : ℕ → Set (WithLp 2 (ℝ × ℝ)) :=
    fun n ↦ s ∩ Metric.closedBall 0 (n : ℝ)
  let d : ℕ → Set (WithLp 2 (ℝ × ℝ)) := disjointed u
  have hu_meas : ∀ n, MeasurableSet (u n) := by
    intro n
    exact hs.inter measurableSet_closedBall
  have hd_meas : ∀ n, MeasurableSet (d n) := by
    intro n
    exact MeasurableSet.disjointed hu_meas n
  have hd_disj : Pairwise (Disjoint on d) := by
    exact disjoint_disjointed u
  have hd_sub : ∀ n, d n ⊆ u n := by
    intro n
    exact disjointed_subset u n
  have hd_bounded : ∀ n, Bornology.IsBounded (d n) := by
    intro n
    exact Bornology.IsBounded.subset isBounded_closedBall (hd_sub n |>.trans inter_subset_right)
  have harea : ∀ n,
      μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' d n) =
        ENNReal.ofReal (∫ x in d n, graphCartesianCoordinateAreaDensity f x ∂volume) := by
    intro n
    exact euclideanHausdorffMeasure_graphMap_image_eq_coordinateAreaMeasure_of_isBounded
      hf (hd_meas n) (hd_bounded n)
  have hunion : (⋃ n, d n) = s := by
    simp only [d, iUnion_disjointed, u, Metric.iUnion_inter_closedBall_nat]
  have himage_union : graphMap f '' s = ⋃ n, graphMap f '' d n := by
    rw [← hunion, Set.image_iUnion]
  have himage_meas : ∀ n, MeasurableSet (graphMap f '' d n) := by
    intro n
    exact (measurableEmbedding_graphMap hf.continuous).measurableSet_image' (hd_meas n)
  have himage_disj : Pairwise (Disjoint on fun n ↦ graphMap f '' d n) := by
    intro i j hij
    change Disjoint (graphMap f '' d i) (graphMap f '' d j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hzi with ⟨x, hxi, rfl⟩
    rcases hzj with ⟨y, hyj, hxy⟩
    have hyx : y = x := graphMap_injective f hxy
    exact (Set.disjoint_left.1 (hd_disj hij)) hxi (hyx ▸ hyj)
  have hintegrable_union : IntegrableOn
      (graphCartesianCoordinateAreaDensity f) (⋃ n, d n) volume := by
    rw [hunion]
    exact hint
  have hint_sum := integral_iUnion hd_meas hd_disj hintegrable_union
  have hint_eq :
      (∫ x in s, graphCartesianCoordinateAreaDensity f x ∂volume) =
        ∑' n, ∫ x in d n, graphCartesianCoordinateAreaDensity f x ∂volume := by
    rw [← hunion]
    exact hint_sum
  have hsum : Summable (fun n ↦
      ∫ x in d n, graphCartesianCoordinateAreaDensity f x ∂volume) :=
    (hasSum_integral_iUnion hd_meas hd_disj hintegrable_union).summable
  have hnonneg : ∀ n, 0 ≤
      ∫ x in d n, graphCartesianCoordinateAreaDensity f x ∂volume := by
    intro n
    exact integral_nonneg (fun x ↦ Real.sqrt_nonneg _)
  rw [himage_union, measure_iUnion himage_disj himage_meas]
  rw [hint_eq]
  rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
  exact tsum_congr harea

/- The same exhaustion gives the genuinely noncompact ENNReal formula, without assuming that the
   total coordinate area is finite.  Each bounded piece is converted from the real integral using
   compact local integrability, and the disjointed exhaustion handles both possible infinite sums. -/
theorem euclideanHausdorffMeasure_graphMap_image_eq_lintegral_coordinateAreaMeasure_of_measurableSet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {s : Set (WithLp 2 (ℝ × ℝ))} (hs : MeasurableSet s) :
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) := by
  let u : ℕ → Set (WithLp 2 (ℝ × ℝ)) :=
    fun n ↦ s ∩ Metric.closedBall 0 (n : ℝ)
  let d : ℕ → Set (WithLp 2 (ℝ × ℝ)) := disjointed u
  have hu_meas : ∀ n, MeasurableSet (u n) := by
    intro n
    exact hs.inter measurableSet_closedBall
  have hd_meas : ∀ n, MeasurableSet (d n) := by
    intro n
    exact MeasurableSet.disjointed hu_meas n
  have hd_disj : Pairwise (Disjoint on d) := by
    exact disjoint_disjointed u
  have hd_sub : ∀ n, d n ⊆ u n := by
    intro n
    exact disjointed_subset u n
  have hd_bounded : ∀ n, Bornology.IsBounded (d n) := by
    intro n
    exact Bornology.IsBounded.subset isBounded_closedBall (hd_sub n |>.trans inter_subset_right)
  have harea : ∀ n,
      μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' d n) =
        ∫⁻ x in d n, ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) := by
    intro n
    have hfi : IntegrableOn (graphCartesianCoordinateAreaDensity f) (d n) volume :=
      integrableOn_graphCartesianCoordinateAreaDensity_of_measurable_subset_isCompact hf
        (isCompact_closedBall 0 (n : ℝ)) (hd_meas n)
        (hd_sub n |>.trans inter_subset_right)
    have hnonneg : 0 ≤ᵐ[volume.restrict (d n)] graphCartesianCoordinateAreaDensity f :=
      Filter.Eventually.of_forall (fun x ↦ by
        unfold graphCartesianCoordinateAreaDensity
        exact Real.sqrt_nonneg _)
    have hofreal : ENNReal.ofReal
        (∫ x in d n, graphCartesianCoordinateAreaDensity f x ∂volume) =
        ∫⁻ x in d n, ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) ∂volume :=
      ofReal_integral_eq_lintegral_ofReal hfi hnonneg
    calc
      μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (graphMap f '' d n) =
          ENNReal.ofReal (∫ x in d n, graphCartesianCoordinateAreaDensity f x ∂volume) :=
        euclideanHausdorffMeasure_graphMap_image_eq_coordinateAreaMeasure_of_isBounded
          hf (hd_meas n) (hd_bounded n)
      _ = ∫⁻ x in d n, ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) ∂volume := hofreal
  have hunion : (⋃ n, d n) = s := by
    simp only [d, iUnion_disjointed, u, Metric.iUnion_inter_closedBall_nat]
  have himage_union : graphMap f '' s = ⋃ n, graphMap f '' d n := by
    rw [← hunion, Set.image_iUnion]
  have himage_meas : ∀ n, MeasurableSet (graphMap f '' d n) := by
    intro n
    exact (measurableEmbedding_graphMap hf.continuous).measurableSet_image' (hd_meas n)
  have himage_disj : Pairwise (Disjoint on fun n ↦ graphMap f '' d n) := by
    intro i j hij
    change Disjoint (graphMap f '' d i) (graphMap f '' d j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hzi with ⟨x, hxi, rfl⟩
    rcases hzj with ⟨y, hyj, hxy⟩
    have hyx : y = x := graphMap_injective f hxy
    exact (Set.disjoint_left.1 (hd_disj hij)) hxi (hyx ▸ hyj)
  have hlintegral :
      ∫⁻ x in s, ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) ∂volume =
        ∑' n, ∫⁻ x in d n, ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) ∂volume := by
    rw [← hunion]
    exact lintegral_iUnion hd_meas hd_disj _
  rw [himage_union, measure_iUnion himage_disj himage_meas, hlintegral]
  exact tsum_congr harea

/- The arbitrary-source graph-area identity now has a polar-carrier form.  The source remains a
   measurable subset of the genuine polar target, and the right side is deliberately the Cartesian
   base-image integral; the polar Jacobian and any intrinsic end identification stay separate. -/
theorem euclideanHausdorffMeasure_polarGraphMap_image_eq_coordinateAreaMeasure_of_integrableOn
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ polarCoord.target)
    (hint : IntegrableOn (graphCartesianCoordinateAreaDensity f)
      ((fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s) volume) :
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (polarGraphMap f '' s) =
      ENNReal.ofReal (∫ x in (fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s,
        graphCartesianCoordinateAreaDensity f x ∂volume) := by
  have hbase : MeasurableSet ((fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s) :=
    measurableSet_polarBase_image_of_measurableSet hs hsub
  have himage : polarGraphMap f '' s = graphMap f ''
      ((fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨polarBase p.1 p.2, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
  rw [himage]
  exact euclideanHausdorffMeasure_graphMap_image_eq_coordinateAreaMeasure_of_integrableOn
    hf hbase hint

/- A compact polar patch has a compact Cartesian base image, so the compact Cartesian graph-area
   theorem applies to its actual polar graph image.  The right-hand side is intentionally written
   over that Cartesian base image; the polar Jacobian change of variables and any geometric-end
   identification remain separate obligations. -/
theorem euclideanHausdorffMeasure_polarGraphMap_image_eq_coordinateAreaMeasure_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {s : Set (ℝ × ℝ)} (hs : IsCompact s)
    (_htarget : s ⊆ polarCoord.target) :
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (polarGraphMap f '' s) =
      ENNReal.ofReal (∫ x in (fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s,
        graphCartesianCoordinateAreaDensity f x ∂volume) := by
  have hbase : IsCompact ((fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s) :=
    hs.image continuous_uncurried_polarBase
  have hbase_measurable :
      MeasurableSet ((fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s) := hbase.measurableSet
  have himage : polarGraphMap f '' s =
      graphMap f '' ((fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨polarBase p.1 p.2, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
  rw [himage]
  exact euclideanHausdorffMeasure_graphMap_image_eq_coordinateAreaMeasure_of_isCompact
    hf hbase hbase_measurable subset_rfl

/-- The affine candidate calibration is consequently an equality with the literal
two-dimensional Euclidean Hausdorff measure.  It remains strictly an affine statement. -/
theorem map_graphCartesianCoordinateAreaMeasure_linear_eq_euclideanHausdorffMeasure_two_restrict_range
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :
    graphCartesianCoordinateAreaMeasureOnAmbient (fun x ↦ f' x) =
      μHE[2].restrict (Set.range (graphDifferential f')) := by
  rw [← finrank_cartesianGraphSource]
  exact
    map_graphCartesianCoordinateAreaMeasure_linear_eq_euclideanHausdorffMeasure_restrict_range f'

/-- The explicit Cartesian coordinate measure has finite mass on compact planar sets. -/
theorem measure_graphCartesianCoordinateAreaMeasure_lt_top_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {K : Set (WithLp 2 (ℝ × ℝ))} (hK : IsCompact K) :
    (graphCartesianCoordinateAreaMeasure f) K < ⊤ := by
  have hμK : volume K ≠ ⊤ := hK.measure_ne_top
  rw [graphCartesianCoordinateAreaMeasure, withDensity_apply _ hK.measurableSet]
  exact MeasureTheory.setLIntegral_lt_top_of_bddAbove hμK
    (hK.bddAbove_image (continuous_graphCartesianCoordinateAreaDensityNNReal hf).continuousOn)

/-- The Cartesian source coordinate-area candidate is finite on compact sets.  This remains
local finiteness of a coordinate measure, not of a geometric induced area measure. -/
theorem isFiniteMeasureOnCompacts_graphCartesianCoordinateAreaMeasure
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    IsFiniteMeasureOnCompacts (graphCartesianCoordinateAreaMeasure f) where
  lt_top_of_isCompact K hK :=
    measure_graphCartesianCoordinateAreaMeasure_lt_top_of_isCompact hf hK

/-- The ambient Cartesian coordinate candidate is finite on compact ambient sets, by properness
of the actual closed graph embedding.  It is still not identified with Hausdorff measure. -/
theorem isFiniteMeasureOnCompacts_graphCartesianCoordinateAreaMeasureOnAmbient
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    IsFiniteMeasureOnCompacts (graphCartesianCoordinateAreaMeasureOnAmbient f) := by
  letI : IsFiniteMeasureOnCompacts (graphCartesianCoordinateAreaMeasure f) :=
    isFiniteMeasureOnCompacts_graphCartesianCoordinateAreaMeasure hf
  constructor
  intro K hK
  rw [graphCartesianCoordinateAreaMeasureOnAmbient,
    Measure.map_apply (isClosedEmbedding_graphMap hf.continuous).measurableEmbedding.measurable
      hK.measurableSet]
  exact ((isClosedEmbedding_graphMap hf.continuous).isProperMap.isCompact_preimage hK).measure_lt_top

/-- The graph pullback metric dominates the Euclidean squared norm. -/
theorem norm_sq_le_graphPullbackMetric_self (f' : E →L[ℝ] ℝ) (v : E) :
    ‖v‖ ^ 2 ≤ graphPullbackMetric f' v v := by
  rw [graphPullbackMetric_apply, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/- The graph pullback form is strictly positive on every nonzero direction.  This is the
pointwise positive-definiteness prerequisite for a metric on the parameter domain; it does not
construct an induced metric on the graph image. -/
theorem graphPullbackMetric_self_pos (f' : E →L[ℝ] ℝ) {v : E} (hv : v ≠ 0) :
    0 < graphPullbackMetric f' v v := by
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hv))
    (norm_sq_le_graphPullbackMetric_self f' v)

/- The same pointwise form vanishes exactly on the zero direction. -/
theorem graphPullbackMetric_self_eq_zero_iff (f' : E →L[ℝ] ℝ) (v : E) :
    graphPullbackMetric f' v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    exact (graphPullbackMetric_self_pos f' hv).ne' h
  · intro h
    subst v
    simp [graphPullbackMetric_apply]

/-! ## Polar coordinate components in the graphical plane -/

/-- The genuine polar-coordinate differential sends the radial basis vector to `polarRadial`. -/
theorem fderivPolarCoordSymm_apply_fst (r θ : ℝ) :
    fderivPolarCoordSymm (r, θ) (1, 0) = (Real.cos θ, Real.sin θ) := by
  simp [fderivPolarCoordSymm]

/-- The genuine polar-coordinate differential sends the angular basis vector to `polarAngular`. -/
theorem fderivPolarCoordSymm_apply_snd (r θ : ℝ) :
    fderivPolarCoordSymm (r, θ) (0, 1) = (-r * Real.sin θ, r * Real.cos θ) := by
  simp [fderivPolarCoordSymm]

/-- The chain-rule derivative of the local polar graph map sends the radial coordinate vector to
the graph differential on the actual radial vector. -/
theorem polarGraphDifferential_apply_fst
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    polarGraphDifferential f' (r, θ) (1, 0) = graphDifferential f' (polarRadial θ) := by
  simp [polarGraphDifferential, fderivPolarCoordSymm_apply_fst, polarRadial]

/-- The chain-rule derivative of the local polar graph map sends the angular coordinate vector to
the graph differential on the actual angular vector. -/
theorem polarGraphDifferential_apply_snd
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    polarGraphDifferential f' (r, θ) (0, 1) = graphDifferential f' (polarAngular r θ) := by
  simp [polarGraphDifferential, fderivPolarCoordSymm_apply_snd, polarAngular]

/-- The metric induced by the chain-rule derivative of the local polar graph parametrization. -/
def polarGraphPullbackMetric (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (p v w : ℝ × ℝ) : ℝ :=
  ⟪polarGraphDifferential f' p v, polarGraphDifferential f' p w⟫_ℝ

/-- The squared norm of the local polar-graph differential is its pullback metric on the same
vector. -/
theorem norm_sq_polarGraphDifferential
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (p v : ℝ × ℝ) :
    ‖polarGraphDifferential f' p v‖ ^ 2 = polarGraphPullbackMetric f' p v v := by
  rw [polarGraphPullbackMetric, real_inner_self_eq_norm_sq]

/-- With an explicitly supplied derivative field, the actual angular local-graph speed equals
the square root of the induced angular metric coefficient.  This does not construct a paper end,
a closed cut, or an exhaustion field. -/
theorem norm_deriv_polarGraphMap_angular
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ : ℝ}
    {f' : ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
  (hf : ∀ u, HasFDerivAt f (f' u)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, u)))) :
    ‖deriv (fun u : ℝ ↦ polarGraphMap f (r, u)) θ‖ =
      Real.sqrt (polarGraphPullbackMetric (f' θ) (r, θ) (0, 1) (0, 1)) := by
  rw [(hasDerivAt_polarGraphMap_angular hf).deriv]
  rw [← norm_sq_polarGraphDifferential, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

theorem polarGraphPullbackMetric_rr
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    polarGraphPullbackMetric f' (r, θ) (1, 0) (1, 0) =
      graphPullbackMetric f' (polarRadial θ) (polarRadial θ) := by
  simp [polarGraphPullbackMetric, polarGraphDifferential_apply_fst, graphPullbackMetric]

theorem polarGraphPullbackMetric_rθ
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    polarGraphPullbackMetric f' (r, θ) (1, 0) (0, 1) =
      graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) := by
  simp [polarGraphPullbackMetric, polarGraphDifferential_apply_fst,
    polarGraphDifferential_apply_snd, graphPullbackMetric]

theorem polarGraphPullbackMetric_θθ
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    polarGraphPullbackMetric f' (r, θ) (0, 1) (0, 1) =
      graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) := by
  simp [polarGraphPullbackMetric, polarGraphDifferential_apply_snd, graphPullbackMetric]

theorem inner_polarRadial_self (θ : ℝ) :
    ⟪polarRadial θ, polarRadial θ⟫_ℝ = 1 := by
  rw [show polarRadial θ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (Real.cos θ, Real.sin θ) by rfl]
  rw [WithLp.prod_inner_apply]
  change Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The radial polar direction has Euclidean norm one. -/
theorem norm_polarRadial (θ : ℝ) : ‖polarRadial θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_polarRadial_self]
  norm_num

/-- At positive radius, the planar base point of the polar parametrization has norm `r`. -/
theorem norm_polarBase (r θ : ℝ) (hr : 0 < r) : ‖polarBase r θ‖ = r := by
  rw [show polarBase r θ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
        (r * Real.cos θ, r * Real.sin θ) by rfl]
  rw [norm_eq_sqrt_real_inner, WithLp.prod_inner_apply]
  change Real.sqrt ((r * Real.cos θ) * (r * Real.cos θ) +
    (r * Real.sin θ) * (r * Real.sin θ)) = r
  have hsq : (r * Real.cos θ) * (r * Real.cos θ) +
      (r * Real.sin θ) * (r * Real.sin θ) = r ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hr]

/-- On positive radial coordinates, quotienting the angular period makes the actual graph
parametrization injective.  This is an elementary graph-cylinder fact only: it does not identify
the image with the paper's geometric end or prove a conformal, curvature, or area statement. -/
theorem polarGraphCylinderMap_injOn (f : WithLp 2 (ℝ × ℝ) → ℝ) :
    Set.InjOn (polarGraphCylinderMap f) (Set.Ioi 0 ×ˢ Set.univ) := by
  rintro ⟨r, x⟩ ⟨hr, _⟩ ⟨s, y⟩ ⟨hs, _⟩ h
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective y
  change polarGraphCircle f r (θ : AddCircle (2 * Real.pi)) =
    polarGraphCircle f s (φ : AddCircle (2 * Real.pi)) at h
  have hbase := congrArg graphBaseProjection h
  rw [polarGraphCircle_coe, polarGraphCircle_coe] at hbase
  change graphBaseProjection (graphMap f (polarBase r θ)) =
    graphBaseProjection (graphMap f (polarBase s φ)) at hbase
  rw [graphBaseProjection_graphMap, graphBaseProjection_graphMap] at hbase
  have hnorm := congrArg norm hbase
  rw [norm_polarBase r θ hr, norm_polarBase s φ hs] at hnorm
  subst s
  exact Prod.ext rfl (polarGraphCircle_injective f hr h)

/-- Every compact positive radial shell is realized as a closed embedded graph cylinder.  This
uses compactness only for the shell source and the already proved continuous/injective cylinder
map; it still does not identify the image with a paper end or equip it with conformal or induced
Riemannian geometry. -/
theorem isClosedEmbedding_polarGraphCylinderMap_compactShell
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f) {R S : ℝ} (hR : 0 < R) :
    Topology.IsClosedEmbedding (fun p : Set.Icc R S × AddCircle (2 * Real.pi) ↦
      polarGraphCylinderMap f (p.1, p.2)) := by
  apply Continuous.isClosedEmbedding
  · exact (continuous_polarGraphCylinderMap hf).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro p q hpq
    have hp : ((p.1 : ℝ), p.2) ∈ Set.Ioi 0 ×ˢ Set.univ :=
      ⟨lt_of_lt_of_le hR p.1.2.1, Set.mem_univ _⟩
    have hq : ((q.1 : ℝ), q.2) ∈ Set.Ioi 0 ×ˢ Set.univ :=
      ⟨lt_of_lt_of_le hR q.1.2.1, Set.mem_univ _⟩
    have hpair := polarGraphCylinderMap_injOn f hp hq hpq
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hpair)
    · exact congrArg (fun z : ℝ × AddCircle (2 * Real.pi) ↦ z.2) hpair

/-- The open polar coordinate domain of an exterior graph end.  Its radius condition is strict
so it is an honest open chart region; the paper's closed exterior can be restricted to any
larger radius before applying this definition. -/
def exteriorPolarDomain (R : ℝ) := {p : ℝ × ℝ |
  R < p.1 ∧ 0 < p.1 ∧ -Real.pi < p.2 ∧ p.2 < Real.pi}

/-- The polar base point, now bundled with the proof that it lies in the exterior graph domain. -/
def exteriorPolarBase {R : ℝ} (p : exteriorPolarDomain R) : exteriorBase R :=
  ⟨polarBase p.1.1 p.1.2, by
    rw [norm_polarBase p.1.1 p.1.2 p.2.2.1]
    exact p.2.1⟩

/-- The exterior polar domain lies in Mathlib's genuine polar-coordinate target. -/
theorem exteriorPolarDomain_subset_target {R : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ exteriorPolarDomain R) : p ∈ polarCoord.target :=
  ⟨hp.2.1, hp.2.2⟩

/-- The canonical inclusion of the exterior polar domain into Mathlib's polar target. -/
def exteriorPolarToTarget {R : ℝ} (p : exteriorPolarDomain R) : polarCoord.target :=
  ⟨p.1, exteriorPolarDomain_subset_target p.2⟩

/-- This domain inclusion is continuous. -/
theorem continuous_exteriorPolarToTarget (R : ℝ) :
    Continuous (exteriorPolarToTarget (R := R)) := by
  exact continuous_subtype_val.subtype_mk fun p ↦ exteriorPolarDomain_subset_target p.2

/-- The exterior polar inclusion preserves the subtype topology exactly. -/
theorem isEmbedding_exteriorPolarToTarget (R : ℝ) :
    Topology.IsEmbedding (exteriorPolarToTarget (R := R)) := by
  apply Topology.IsEmbedding.of_comp (continuous_exteriorPolarToTarget R) continuous_subtype_val
  change Topology.IsEmbedding ((↑) : exteriorPolarDomain R → ℝ × ℝ)
  exact isUniformEmbedding_subtype_val.isEmbedding

/-- The exterior polar base parametrization is a topological embedding into the planar base. -/
theorem isEmbedding_exteriorPolarBase (R : ℝ) :
    Topology.IsEmbedding (exteriorPolarBase (R := R)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have hpolar : Topology.IsEmbedding
      (polarCoord.symm.toPartialHomeomorph.source.domRestrict
        (polarCoord.symm : ℝ × ℝ → ℝ × ℝ)) :=
    polarCoord.symm.toPartialHomeomorph.isEmbedding_restrict
  have he : Topology.IsEmbedding e.symm := e.symm.toHomeomorph.isEmbedding
  have hraw : Topology.IsEmbedding (fun p : exteriorPolarDomain R ↦
    e.symm (polarCoord.symm (exteriorPolarToTarget p).1))
    := he.comp (hpolar.comp (isEmbedding_exteriorPolarToTarget R))
  apply Topology.IsEmbedding.of_comp
    (hraw.continuous.subtype_mk fun p ↦ by
      change R < ‖polarBase p.1.1 p.1.2‖
      rw [norm_polarBase p.1.1 p.1.2 p.2.2.1]
      exact p.2.1)
    continuous_subtype_val
  change Topology.IsEmbedding (fun p : exteriorPolarDomain R ↦
    e.symm (polarCoord.symm (exteriorPolarToTarget p).1))
  exact hraw

/-- The exterior polar base parametrization is injective on the exact open polar domain. -/
theorem exteriorPolarBase_injective (R : ℝ) :
    Function.Injective (exteriorPolarBase (R := R)) := by
  intro p q hpq
  apply Subtype.ext
  apply polarCoord.symm.injOn (exteriorPolarDomain_subset_target p.2)
    (exteriorPolarDomain_subset_target q.2)
  apply WithLp.toLp_injective 2
  simpa [exteriorPolarBase, polarBase] using congrArg Subtype.val hpq

/-- The actual graph parametrization on the open exterior polar domain. -/
def exteriorPolarGraphMap {R : ℝ} (f : exteriorBase R → ℝ) :
    exteriorPolarDomain R → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  fun p ↦ exteriorGraphMap f (exteriorPolarBase p)

/-- A height function defined only outside radius `R` gives an injective exterior polar graph
chart.  This is still a graph model, not an identification with the paper surface's end. -/
theorem exteriorPolarGraphMap_injective {R : ℝ} (f : exteriorBase R → ℝ) :
    Function.Injective (exteriorPolarGraphMap f) := by
  intro p q hpq
  apply exteriorPolarBase_injective R
  exact exteriorGraphMap_injective f hpq

/-- A continuous exterior height gives a topological embedding of the genuine open polar graph
chart.  It still does not identify this chart image with an end of a paper surface. -/
theorem isEmbedding_exteriorPolarGraphMap {R : ℝ} {f : exteriorBase R → ℝ}
    (hf : Continuous f) : Topology.IsEmbedding (exteriorPolarGraphMap f) := by
  change Topology.IsEmbedding (exteriorGraphMap f ∘ exteriorPolarBase)
  exact (isEmbedding_exteriorGraphMap hf).comp (isEmbedding_exteriorPolarBase R)

/-- The logarithmic-cylinder version of the open exterior polar domain.  The hypothesis
`0 < R` below is essential: it is what makes `t = log r` an honest inverse coordinate rather
than a merely formal substitution. -/
def exteriorLogPolarDomain (R : ℝ) := {p : ℝ × ℝ |
  Real.log R < p.1 ∧ -Real.pi < p.2 ∧ p.2 < Real.pi}

/-- On a positive exterior radius, exponentiating the cylinder coordinate gives an actual point
of the exterior polar graph domain. -/
def exteriorLogPolarToPolar {R : ℝ} (hR : 0 < R)
    (p : exteriorLogPolarDomain R) : exteriorPolarDomain R :=
  ⟨(Real.exp p.1.1, p.1.2),
    (Real.log_lt_iff_lt_exp hR).mp p.2.1, Real.exp_pos _, p.2.2.1, p.2.2.2⟩

/-- Conversely, the radial logarithm sends an exterior polar point to the cylinder domain. -/
def exteriorPolarToLog {R : ℝ} (hR : 0 < R)
    (p : exteriorPolarDomain R) : exteriorLogPolarDomain R :=
  ⟨(Real.log p.1.1, p.1.2),
    (Real.log_lt_log_iff hR p.2.2.1).mpr p.2.1, p.2.2.2.1, p.2.2.2.2⟩

/-- The logarithmic radial coordinate is exactly an equivalence between the positive exterior
cylinder and its exterior polar chart.  This is a coordinate bridge only; it neither supplies a
conformal parametrization of a paper end nor transfers harmonicity. -/
def exteriorLogPolarEquiv (R : ℝ) (hR : 0 < R) :
    exteriorLogPolarDomain R ≃ exteriorPolarDomain R where
  toFun := exteriorLogPolarToPolar hR
  invFun := exteriorPolarToLog hR
  left_inv p := by
    apply Subtype.ext
    simp [exteriorLogPolarToPolar, exteriorPolarToLog]
  right_inv p := by
    apply Subtype.ext
    simp [exteriorLogPolarToPolar, exteriorPolarToLog, Real.exp_log p.2.2.1]

/-- Exponentiating the radial cylinder coordinate is continuous on the exact exterior domain. -/
theorem continuous_exteriorLogPolarToPolar {R : ℝ} (hR : 0 < R) :
    Continuous (exteriorLogPolarToPolar (R := R) hR) := by
  have hfst : Continuous (fun p : exteriorLogPolarDomain R ↦ p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous (fun p : exteriorLogPolarDomain R ↦ p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  exact ((Real.continuous_exp.comp hfst).prodMk hsnd).subtype_mk fun p ↦
    ⟨(Real.log_lt_iff_lt_exp hR).mp p.2.1, Real.exp_pos _, p.2.2.1, p.2.2.2⟩

/-- Taking the radial logarithm is continuous on the positive exterior polar domain. -/
theorem continuous_exteriorPolarToLog {R : ℝ} (hR : 0 < R) :
    Continuous (exteriorPolarToLog (R := R) hR) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p, hp⟩
  have hfst : ContinuousAt (fun q : exteriorPolarDomain R ↦ q.1.1) ⟨p, hp⟩ :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have hsnd : ContinuousAt (fun q : exteriorPolarDomain R ↦ q.1.2) ⟨p, hp⟩ :=
    (continuous_snd.comp continuous_subtype_val).continuousAt
  have hlog : ContinuousAt (fun q : exteriorPolarDomain R ↦ Real.log q.1.1) ⟨p, hp⟩ :=
    (Real.continuousAt_log (ne_of_gt hp.2.1)).comp_of_eq hfst rfl
  have hmem : ∀ q : exteriorPolarDomain R,
      (Real.log q.1.1, q.1.2) ∈ exteriorLogPolarDomain R := by
    intro q
    exact ⟨(Real.log_lt_log_iff hR q.2.2.1).mpr q.2.1, q.2.2.2.1, q.2.2.2.2⟩
  exact (hlog.prodMk hsnd).codRestrict hmem

/-- The exterior cylinder and polar domains are homeomorphic through `r = exp t`. -/
def exteriorLogPolarHomeomorph (R : ℝ) (hR : 0 < R) :
    exteriorLogPolarDomain R ≃ₜ exteriorPolarDomain R :=
  { exteriorLogPolarEquiv R hR with
    continuous_toFun := continuous_exteriorLogPolarToPolar hR
    continuous_invFun := continuous_exteriorPolarToLog hR }

/-- The exterior graph chart can therefore be read in the same logarithmic radial variable used
by the flat Fourier model.  No geometric end, harmonic transfer, or interface field is produced. -/
def exteriorLogPolarGraphMap {R : ℝ} (hR : 0 < R) (f : exteriorBase R → ℝ) :
    exteriorLogPolarDomain R → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  exteriorPolarGraphMap f ∘ exteriorLogPolarToPolar hR

/-- Under a continuous exterior height, the logarithmic-cylinder graph chart is a topological
embedding.  It is still only the supplied exterior graph model. -/
theorem isEmbedding_exteriorLogPolarGraphMap {R : ℝ} (hR : 0 < R)
    {f : exteriorBase R → ℝ} (hf : Continuous f) :
    Topology.IsEmbedding (exteriorLogPolarGraphMap hR f) := by
  exact (isEmbedding_exteriorPolarGraphMap hf).comp
    (exteriorLogPolarHomeomorph R hR).isEmbedding

/-- The fixed-radius graph traversal formed directly from a height which is defined only on the
exterior base domain.  The two radius inequalities make every displayed polar base point a
genuine point of that exterior domain; no extension of `f` across its inner boundary is chosen. -/
def exteriorGraphCircleLine {R : ℝ} (f : exteriorBase R → ℝ) (r : ℝ)
    (hRr : R < r) (hr : 0 < r) : ℝ → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  fun θ ↦ exteriorGraphMap f ⟨polarBase r θ, by
    rw [norm_polarBase r θ hr]
    exact hRr⟩

/-- The exterior graph circle-line has the literal angular period. -/
theorem exteriorGraphCircleLine_add_two_pi {R : ℝ} (f : exteriorBase R → ℝ) (r : ℝ)
    (hRr : R < r) (hr : 0 < r) (θ : ℝ) :
    exteriorGraphCircleLine f r hRr hr (θ + 2 * Real.pi) =
      exteriorGraphCircleLine f r hRr hr θ := by
  apply congrArg (exteriorGraphMap f)
  apply Subtype.ext
  exact polarBase_add_two_pi r θ

/-- The exterior graph circle-line is periodic with the actual circle period. -/
theorem exteriorGraphCircleLine_periodic {R : ℝ} (f : exteriorBase R → ℝ) (r : ℝ)
    (hRr : R < r) (hr : 0 < r) :
    Function.Periodic (exteriorGraphCircleLine f r hRr hr) (2 * Real.pi) :=
  fun θ ↦ exteriorGraphCircleLine_add_two_pi f r hRr hr θ

/-- The fixed positive-radius traversal of an exterior graph, descended to the actual compact
angular circle.  Unlike `polarGraphCircle`, its height is defined only where the paper's graph
end is supposed to live.  It remains an ambient graph-model carrier, not a cut of `Sigma`. -/
def exteriorGraphCircle {R : ℝ} (f : exteriorBase R → ℝ) (r : ℝ)
    (hRr : R < r) (hr : 0 < r) :
    AddCircle (2 * Real.pi) → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  (exteriorGraphCircleLine_periodic f r hRr hr).lift

/-- Pullback along the quotient map recovers the literal exterior graph traversal. -/
theorem exteriorGraphCircle_coe {R : ℝ} (f : exteriorBase R → ℝ) (r : ℝ)
    (hRr : R < r) (hr : 0 < r) (θ : ℝ) :
    exteriorGraphCircle f r hRr hr (θ : AddCircle (2 * Real.pi)) =
      exteriorGraphCircleLine f r hRr hr θ :=
  (exteriorGraphCircleLine_periodic f r hRr hr).lift_coe θ

/-- A continuous exterior height gives a continuous actual-circle traversal at each permitted
positive radius. -/
theorem continuous_exteriorGraphCircle {R : ℝ} {f : exteriorBase R → ℝ}
    (hf : Continuous f) (r : ℝ) (hRr : R < r) (hr : 0 < r) :
    Continuous (exteriorGraphCircle f r hRr hr) := by
  apply continuous_coinduced_dom.mpr
  have hbase : Continuous (fun θ : ℝ ↦
      (⟨polarBase r θ, by rw [norm_polarBase r θ hr]; exact hRr⟩ : exteriorBase R)) :=
    (continuous_polarBase r).subtype_mk fun θ ↦ by
      rw [norm_polarBase r θ hr]
      exact hRr
  have hline : Continuous (exteriorGraphCircleLine f r hRr hr) :=
    (isEmbedding_exteriorGraphMap hf).continuous.comp hbase
  change Continuous (exteriorGraphCircle f r hRr hr ∘
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
      ℝ → AddCircle (2 * Real.pi)))
  convert hline using 1
  funext θ
  exact exteriorGraphCircle_coe f r hRr hr θ

/-- At every permitted positive radius, the exterior graph circle is injective.  Its planar
projection recovers the polar base point, so no regularity of the height beyond being defined on
the exterior is needed. -/
theorem exteriorGraphCircle_injective {R : ℝ} (f : exteriorBase R → ℝ) (r : ℝ)
    (hRr : R < r) (hr : 0 < r) : Function.Injective (exteriorGraphCircle f r hRr hr) := by
  intro x y hxy
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective y
  apply AddCircle.injective_toCircle circleFact.elim.ne'
  apply Subtype.ext
  rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk, Circle.coe_exp, Circle.coe_exp]
  rw [exteriorGraphCircle_coe, exteriorGraphCircle_coe] at hxy
  have hbase := exteriorGraphMap_injective f hxy
  have hcoord := congrArg Subtype.val hbase
  have hpolar := congrArg (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) hcoord
  change (r * Real.cos θ, r * Real.sin θ) = (r * Real.cos φ, r * Real.sin φ) at hpolar
  have hcos : Real.cos θ = Real.cos φ := by
    exact mul_left_cancel₀ hr.ne' (congrArg Prod.fst hpolar)
  have hsin : Real.sin θ = Real.sin φ := by
    exact mul_left_cancel₀ hr.ne' (congrArg Prod.snd hpolar)
  have hangle : θ = (2 * Real.pi / (2 * Real.pi)) * θ := by field_simp
  have hangle' : φ = (2 * Real.pi / (2 * Real.pi)) * φ := by field_simp
  rw [← hangle, ← hangle']
  rw [Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [congrArg Complex.ofReal hcos, congrArg Complex.ofReal hsin]

/-- The permitted exterior graph traversal is a closed embedded compact circle whenever the
exterior height is continuous.  This is a topological graph-end fact only: it does not construct
the paper surface, induced Riemannian cut length, conformal chart, harmonic field, or any
`ExhaustionSetup` component. -/
theorem isClosedEmbedding_exteriorGraphCircle {R : ℝ} {f : exteriorBase R → ℝ}
    (hf : Continuous f) (r : ℝ) (hRr : R < r) (hr : 0 < r) :
    Topology.IsClosedEmbedding (exteriorGraphCircle f r hRr hr) :=
  (continuous_exteriorGraphCircle hf r hRr hr).isClosedEmbedding
    (exteriorGraphCircle_injective f r hRr hr)

/-- The planar exterior-base curve at fixed positive radius has the expected angular tangent. -/
theorem hasDerivAt_polarBase_angular (r θ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ polarBase r u) (polarAngular r θ) θ := by
  have hline : HasDerivAt (fun u : ℝ ↦ (r, u)) (0, 1) θ :=
    (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
  have h :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp θ
      ((hasFDerivAt_polarCoord_symm (r, θ)).comp θ hline.hasFDerivAt)).hasDerivAt
  simpa [polarBase, polarAngular, Function.comp_def, ContinuousLinearMap.comp_apply,
    fderivPolarCoordSymm] using h

/-- The ambient angular tangent candidate for an exterior graph circle.  Its vertical component
is supplied directly as the derivative of the exterior height along that circle; no extension of
the height to the interior plane is involved. -/
def exteriorGraphCircleLineDerivative (r θ d : ℝ) : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ).symm (polarAngular r θ, d)

/-- Differentiating an exterior graph circle requires only the height derivative along the
displayed circle.  This is the derivative bridge needed to read its parametrized speed without
assuming a global graph height; it does not construct a surface conormal or cut length. -/
theorem hasDerivAt_exteriorGraphCircleLine_angular {R : ℝ} {f : exteriorBase R → ℝ}
    {r θ d : ℝ} (hRr : R < r) (hr : 0 < r)
    (hheight : HasDerivAt (fun u : ℝ ↦
      f ⟨polarBase r u, by rw [norm_polarBase r u hr]; exact hRr⟩) d θ) :
    HasDerivAt (exteriorGraphCircleLine f r hRr hr)
      (exteriorGraphCircleLineDerivative r θ d) θ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ
  have hpair := (hasDerivAt_polarBase_angular r θ).prodMk hheight
  have h := e.symm.toContinuousLinearMap.hasFDerivAt.comp θ hpair.hasFDerivAt
  change HasDerivAt
    (fun u : ℝ ↦ e.symm (polarBase r u,
      f ⟨polarBase r u, by rw [norm_polarBase r u hr]; exact hRr⟩))
    (e.symm (polarAngular r θ, d)) θ
  simpa [e, Function.comp_def] using h.hasDerivAt

/-- The norm of the exterior graph-circle tangent is the elementary graph speed
`sqrt(r^2 + d^2)`.  This is a parametrized ambient-speed equality only, not an equality with the
induced Riemannian length of a paper-surface cut. -/
theorem norm_exteriorGraphCircleLineDerivative (r θ d : ℝ) :
    ‖exteriorGraphCircleLineDerivative r θ d‖ = Real.sqrt (r ^ 2 + d ^ 2) := by
  rw [exteriorGraphCircleLineDerivative, norm_eq_sqrt_real_inner]
  change Real.sqrt ((-r * Real.sin θ) * (-r * Real.sin θ) +
    (r * Real.cos θ) * (r * Real.cos θ) + d * d) = Real.sqrt (r ^ 2 + d ^ 2)
  congr 1
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The actual derivative speed of an exterior-only graph height agrees with the same explicit
graph-speed formula.  The supplied one-dimensional derivative is retained, so this does not
quietly assume differentiability across the excluded inner disk. -/
theorem norm_deriv_exteriorGraphCircleLine_angular {R : ℝ} {f : exteriorBase R → ℝ}
    {r θ d : ℝ} (hRr : R < r) (hr : 0 < r)
    (hheight : HasDerivAt (fun u : ℝ ↦
      f ⟨polarBase r u, by rw [norm_polarBase r u hr]; exact hRr⟩) d θ) :
    ‖deriv (exteriorGraphCircleLine f r hRr hr) θ‖ = Real.sqrt (r ^ 2 + d ^ 2) := by
  rw [(hasDerivAt_exteriorGraphCircleLine_angular hRr hr hheight).deriv]
  exact norm_exteriorGraphCircleLineDerivative r θ d

/-- The interval integral of the actual speed of one exterior graph-circle traversal.  This is
only an ambient parametrized-speed integral: it is not the length of a cut in the paper surface.
-/
noncomputable def exteriorGraphAngularSpeedIntegral {R : ℝ} (f : exteriorBase R → ℝ) (r : ℝ)
    (hRr : R < r) (hr : 0 < r) : ℝ :=
  ∫ θ in (0 - Real.pi)..Real.pi, ‖deriv (exteriorGraphCircleLine f r hRr hr) θ‖

/-- An explicit continuous angular derivative and inverse-radius remainder bound control the
actual exterior graph-circle speed integral without choosing any extension through the inner
disk.  This is still neither a surface cut-length estimate nor an `ExhaustionSetup` statement.
-/
theorem exteriorGraphAngularSpeedIntegral_le_of_continuous_angular_remainder_div
    {R : ℝ} {f : exteriorBase R → ℝ} {r B : ℝ} (hRr : R < r) (hr : 0 < r)
    {d : ℝ → ℝ} (hd : Continuous d)
    (hderiv : ∀ θ, HasDerivAt (fun u : ℝ ↦
      f ⟨polarBase r u, by rw [norm_polarBase r u hr]; exact hRr⟩) (d θ) θ)
    (hbound : ∀ θ, |d θ| ≤ B / r) :
    exteriorGraphAngularSpeedIntegral f r hRr hr ≤
      2 * Real.pi * Real.sqrt (r ^ 2 + (B / r) ^ 2) := by
  have hcont : Continuous (fun θ ↦ Real.sqrt (r ^ 2 + (d θ) ^ 2)) := by
    fun_prop
  have hpoint : ∀ θ, Real.sqrt (r ^ 2 + (d θ) ^ 2) ≤
      Real.sqrt (r ^ 2 + (B / r) ^ 2) := by
    intro θ
    apply Real.sqrt_le_sqrt
    have hnon : 0 ≤ B / r := le_trans (abs_nonneg (d θ)) (hbound θ)
    have hsq : (d θ) ^ 2 ≤ (B / r) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg hnon]
      exact hbound θ
    linarith
  unfold exteriorGraphAngularSpeedIntegral
  calc
    (∫ θ in (0 - Real.pi)..Real.pi, ‖deriv (exteriorGraphCircleLine f r hRr hr) θ‖) =
        ∫ θ in (0 - Real.pi)..Real.pi, Real.sqrt (r ^ 2 + (d θ) ^ 2) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      exact norm_deriv_exteriorGraphCircleLine_angular hRr hr (hderiv θ)
    _ ≤ ∫ _θ in (0 - Real.pi)..Real.pi, Real.sqrt (r ^ 2 + (B / r) ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun θ _ ↦ hpoint θ)
    _ = 2 * Real.pi * Real.sqrt (r ^ 2 + (B / r) ^ 2) := by
      rw [intervalIntegral.integral_const]
      ring

/-- The graph height in the logarithmic radial coordinate used by the flat cylinder model. -/
def logPolarHeight (f : WithLp 2 (ℝ × ℝ) → ℝ) (t θ : ℝ) : ℝ :=
  polarHeight f (Real.exp t) θ

/-- The literal logarithmic graph height is periodic in the angular variable, so its angular
coordinate is compatible with the period used by the flat Fourier carrier.  This does not yet
construct a descended `AddCircle` function or transfer a PDE to the graph. -/
theorem logPolarHeight_add_two_pi (f : WithLp 2 (ℝ × ℝ) → ℝ) (t θ : ℝ) :
    logPolarHeight f t (θ + 2 * Real.pi) = logPolarHeight f t θ := by
  exact polarHeight_add_two_pi f (Real.exp t) θ

/-- The literal logarithmic graph height is periodic with exactly the Fourier circle period. -/
theorem logPolarHeight_periodic (f : WithLp 2 (ℝ × ℝ) → ℝ) (t : ℝ) :
    Function.Periodic (logPolarHeight f t) (2 * Real.pi) :=
  fun θ ↦ logPolarHeight_add_two_pi f t θ

/-- The concrete angular circle slice of a supplied logarithmic graph height.  It is obtained by
quotienting the proved `2π`-periodic coordinate function, rather than by choosing an a.e.
representative.  No continuity, `L²` membership, harmonicity, or regular-end identification is
included in this definition. -/
def logPolarHeightCircle (f : WithLp 2 (ℝ × ℝ) → ℝ) (t : ℝ) :
    AddCircle (2 * Real.pi) → ℝ :=
  (logPolarHeight_periodic f t).lift

/-- Pulling the concrete graph circle slice back along the quotient map recovers the literal
logarithmic graph height at every angle. -/
theorem logPolarHeightCircle_coe (f : WithLp 2 (ℝ × ℝ) → ℝ) (t θ : ℝ) :
    logPolarHeightCircle f t (θ : AddCircle (2 * Real.pi)) = logPolarHeight f t θ := by
  exact (logPolarHeight_periodic f t).lift_coe θ

/-- A continuous supplied graph height produces a continuous actual-circle slice in every
logarithmic radial section.  This is a concrete quotient transfer, but it supplies neither the
weighted `L²` estimate nor the flat harmonic equation required for the paper end expansion. -/
theorem continuous_logPolarHeightCircle {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : Continuous f) (t : ℝ) : Continuous (logPolarHeightCircle f t) := by
  apply continuous_coinduced_dom.mpr
  have hheight : Continuous (logPolarHeight f t) := by
    exact hf.comp (continuous_polarBase (Real.exp t))
  have hpull : logPolarHeightCircle f t ∘
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
        ℝ → AddCircle (2 * Real.pi)) = logPolarHeight f t := by
    funext θ
    change logPolarHeightCircle f t (θ : AddCircle (2 * Real.pi)) = _
    exact logPolarHeightCircle_coe f t θ
  change Continuous (logPolarHeightCircle f t ∘
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
      ℝ → AddCircle (2 * Real.pi)))
  rw [hpull]
  exact hheight

/-- The continuous complex-valued circle section obtained from a continuous supplied graph
height.  This is a literal real-to-complex inclusion of the descended graph slice, not a
harmonic or weighted-Sobolev representative. -/
noncomputable def logPolarHeightCircleComplexContinuous
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (t : ℝ) (hf : Continuous f) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun θ ↦ (logPolarHeightCircle f t θ : ℂ),
    Complex.continuous_ofReal.comp (continuous_logPolarHeightCircle hf t)⟩

/-- The actual Haar-`L²` circle carrier of a continuous supplied logarithmic graph slice.
It makes the slice admissible for the standard circle Fourier coefficients, but says nothing
about its cylinder-time integrability, flat Laplace equation, or geometric-end identification. -/
noncomputable def logPolarHeightCircleLp
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (t : ℝ) (hf : Continuous f) :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ
    (logPolarHeightCircleComplexContinuous f t hf)

/-- The actual Haar-`L²` graph-slice carrier has the explicit descended graph height as its
almost-everywhere representative. -/
theorem coeFn_logPolarHeightCircleLp
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (t : ℝ) (hf : Continuous f) :
    (logPolarHeightCircleLp f t hf : AddCircle (2 * Real.pi) → ℂ) =ᵐ[
      @AddCircle.haarAddCircle (2 * Real.pi) inferInstance]
      fun θ ↦ (logPolarHeightCircle f t θ : ℂ) := by
  simpa only [logPolarHeightCircleLp, logPolarHeightCircleComplexContinuous,
    ContinuousMap.coe_mk] using
    ContinuousMap.coeFn_toLp (p := 2)
      (μ := @AddCircle.haarAddCircle (2 * Real.pi) inferInstance) (𝕜 := ℂ)
      (logPolarHeightCircleComplexContinuous f t hf)

/-- The explicit affine zero mode and decaying first angular mode in logarithmic-cylinder
coordinates.  This is only the displayed leading expression, before it is related to any
Fourier coefficient or geometric end. -/
def logPolarRegularLeading (a b : ℝ) (C : ℝ × ℝ) (t θ : ℝ) : ℝ :=
  a * t + b + Real.exp (-t) * (C.1 * Real.cos θ + C.2 * Real.sin θ)

/-- The displayed leading expression is exactly `2π`-periodic in its angular coordinate. -/
theorem logPolarRegularLeading_add_two_pi (a b : ℝ) (C : ℝ × ℝ) (t θ : ℝ) :
    logPolarRegularLeading a b C t (θ + 2 * Real.pi) =
      logPolarRegularLeading a b C t θ := by
  simp [logPolarRegularLeading, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The displayed leading expression has exactly the Fourier-circle period. -/
theorem logPolarRegularLeading_periodic (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) :
    Function.Periodic (logPolarRegularLeading a b C t) (2 * Real.pi) :=
  fun θ ↦ logPolarRegularLeading_add_two_pi a b C t θ

/-- The actual-circle version of the displayed affine-plus-first-mode expression. -/
def logPolarRegularLeadingCircle (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) :
    AddCircle (2 * Real.pi) → ℝ :=
  (logPolarRegularLeading_periodic a b C t).lift

/-- Pullback of the leading circle field is the literal displayed cylinder expression. -/
theorem logPolarRegularLeadingCircle_coe (a b : ℝ) (C : ℝ × ℝ) (t θ : ℝ) :
    logPolarRegularLeadingCircle a b C t (θ : AddCircle (2 * Real.pi)) =
      logPolarRegularLeading a b C t θ := by
  exact (logPolarRegularLeading_periodic a b C t).lift_coe θ

/-- The explicit leading circle field is continuous. -/
theorem continuous_logPolarRegularLeadingCircle (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) :
    Continuous (logPolarRegularLeadingCircle a b C t) := by
  apply continuous_coinduced_dom.mpr
  have hraw : Continuous (logPolarRegularLeading a b C t) := by
    change Continuous (fun θ ↦ a * t + b +
      Real.exp (-t) * (C.1 * Real.cos θ + C.2 * Real.sin θ))
    exact (continuous_const.add continuous_const).add
      (continuous_const.mul ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)))
  have hpull : logPolarRegularLeadingCircle a b C t ∘
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
        ℝ → AddCircle (2 * Real.pi)) = logPolarRegularLeading a b C t := by
    funext θ
    change logPolarRegularLeadingCircle a b C t (θ : AddCircle (2 * Real.pi)) = _
    exact logPolarRegularLeadingCircle_coe a b C t θ
  change Continuous (logPolarRegularLeadingCircle a b C t ∘
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
      ℝ → AddCircle (2 * Real.pi)))
  rw [hpull]
  exact hraw

/-- The continuous complex circle section of the explicit displayed leading expression. -/
noncomputable def logPolarRegularLeadingCircleComplexContinuous
    (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun θ ↦ (logPolarRegularLeadingCircle a b C t θ : ℂ),
    Complex.continuous_ofReal.comp (continuous_logPolarRegularLeadingCircle a b C t)⟩

/-- The explicit real affine-plus-dipole leading field is exactly its three complex Fourier
characters `0, 1, -1` on the period-`2π` circle.  This is a literal character calculation;
it does not identify these coefficients with the paper's extracted data or prove harmonicity. -/
theorem logPolarRegularLeadingCircleComplexContinuous_eq_fourier
    (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) :
    logPolarRegularLeadingCircleComplexContinuous a b C t =
      ((a * t + b : ℝ) : ℂ) • fourier (T := 2 * Real.pi) 0 +
        ((Real.exp (-t) : ℂ) * (((C.1 : ℂ) - Complex.I * C.2) / 2)) •
          fourier (T := 2 * Real.pi) 1 +
        ((Real.exp (-t) : ℂ) * (((C.1 : ℂ) + Complex.I * C.2) / 2)) •
          fourier (T := 2 * Real.pi) (-1) := by
  ext θ
  obtain ⟨φ, rfl⟩ := Quotient.exists_rep θ
  change (logPolarRegularLeading a b C t φ : ℂ) =
    ((a * t + b : ℝ) : ℂ) * fourier (T := 2 * Real.pi) 0 (φ : AddCircle (2 * Real.pi)) +
      ((Real.exp (-t) : ℂ) * (((C.1 : ℂ) - Complex.I * C.2) / 2) *
        fourier (T := 2 * Real.pi) 1 (φ : AddCircle (2 * Real.pi))) +
      ((Real.exp (-t) : ℂ) * (((C.1 : ℂ) + Complex.I * C.2) / 2) *
        fourier (T := 2 * Real.pi) (-1) (φ : AddCircle (2 * Real.pi)))
  rw [logPolarRegularLeading, fourier_zero, fourier_coe_apply, fourier_coe_apply]
  have hpos : Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * φ /
      ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  have hneg : Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * φ /
      ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-(φ : ℂ) * Complex.I) := by
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The actual Haar-`L²` carrier of the explicitly displayed affine-plus-first-mode field. -/
noncomputable def logPolarRegularLeadingCircleLp
    (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ
    (logPolarRegularLeadingCircleComplexContinuous a b C t)

/-- The actual Haar-Fourier coefficient of the explicit leading `L²` carrier is its literal
three-character sequence.  This evaluates only the displayed affine/dipole field, not an
extraction from a harmonic geometric end. -/
theorem fourierCoeff_logPolarRegularLeadingCircleLp
    (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) (n : ℤ) :
    fourierCoeff (logPolarRegularLeadingCircleLp a b C t) n =
      ((a * t + b : ℝ) : ℂ) * (Pi.single (0 : ℤ) (1 : ℂ) : ℤ → ℂ) n +
        ((Real.exp (-t) : ℂ) * (((C.1 : ℂ) - Complex.I * C.2) / 2)) *
          (Pi.single (1 : ℤ) (1 : ℂ) : ℤ → ℂ) n +
          ((Real.exp (-t) : ℂ) * (((C.1 : ℂ) + Complex.I * C.2) / 2)) *
            (Pi.single (-1 : ℤ) (1 : ℂ) : ℤ → ℂ) n := by
  have hLp : logPolarRegularLeadingCircleLp a b C t =
      ((a * t + b : ℝ) : ℂ) • ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
        (fourier (T := 2 * Real.pi) 0) +
        ((Real.exp (-t) : ℂ) * (((C.1 : ℂ) - Complex.I * C.2) / 2)) •
          ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (fourier (T := 2 * Real.pi) 1) +
        ((Real.exp (-t) : ℂ) * (((C.1 : ℂ) + Complex.I * C.2) / 2)) •
          ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (fourier (T := 2 * Real.pi) (-1)) := by
    change ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
      (logPolarRegularLeadingCircleComplexContinuous a b C t) = _
    rw [logPolarRegularLeadingCircleComplexContinuous_eq_fourier]
    simp only [map_add, map_smul]
  have hcoord := congrArg (fun u : Lp ℂ 2
      (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ↦
      CircleFourierL2.circleFourierEquiv u n) hLp
  simp only [map_add, map_smul] at hcoord
  change CircleFourierL2.circleFourierEquiv (logPolarRegularLeadingCircleLp a b C t) n =
    ((a * t + b : ℝ) : ℂ) *
        CircleFourierL2.circleFourierEquiv (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
          (fourier (T := 2 * Real.pi) 0)) n +
      ((Real.exp (-t) : ℂ) * (((C.1 : ℂ) - Complex.I * C.2) / 2) *
        CircleFourierL2.circleFourierEquiv (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
          (fourier (T := 2 * Real.pi) 1)) n) +
      ((Real.exp (-t) : ℂ) * (((C.1 : ℂ) + Complex.I * C.2) / 2) *
        CircleFourierL2.circleFourierEquiv (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
          (fourier (T := 2 * Real.pi) (-1))) n) at hcoord
  simpa only [CircleFourierL2.circleFourierEquiv_apply, fourierCoeff_toLp,
    fourierCoeff_fourier] using hcoord

/-- The literal regular-end residual written in the logarithmic cylinder variable.  Its three
displayed leading pieces are exactly the affine zero mode and the decaying first angular mode;
this definition does not assert that the residual is harmonic or Fourier-synthesized. -/
def logPolarRegularResidual (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b : ℝ) (C : ℝ × ℝ)
    (t θ : ℝ) : ℝ :=
  logPolarHeight f t θ - a * t - b -
    Real.exp (-t) * (C.1 * Real.cos θ + C.2 * Real.sin θ)

/-- The literal logarithmic height is the explicit leading expression plus the literal
regular residual.  This is an exact source-coordinate identity, not a Fourier, PDE, or
geometric-end assertion. -/
theorem logPolarHeight_eq_logPolarRegularLeading_add_residual
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b : ℝ) (C : ℝ × ℝ) (t θ : ℝ) :
    logPolarHeight f t θ = logPolarRegularLeading a b C t θ +
      logPolarRegularResidual f a b C t θ := by
  simp [logPolarRegularLeading, logPolarRegularResidual]

/-- The literal logarithmic regular residual is `2π`-periodic in its angular coordinate.
The affine zero mode and the displayed decaying first mode are kept explicitly; this is still
not a harmonicity statement or an identification with the paper interface field. -/
theorem logPolarRegularResidual_add_two_pi (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (a b : ℝ) (C : ℝ × ℝ) (t θ : ℝ) :
    logPolarRegularResidual f a b C t (θ + 2 * Real.pi) =
      logPolarRegularResidual f a b C t θ := by
  simp [logPolarRegularResidual, logPolarHeight_add_two_pi, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- The source-shaped regular residual is periodic with exactly the Fourier-circle period. -/
theorem logPolarRegularResidual_periodic (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) :
    Function.Periodic (logPolarRegularResidual f a b C t) (2 * Real.pi) :=
  fun θ ↦ logPolarRegularResidual_add_two_pi f a b C t θ

/-- The concrete circle slice of the literal regular residual.  It is obtained from the actual
graph residual after subtracting its displayed zero and first angular modes, without making a
flat-PDE, weighted-product, or geometric-end claim. -/
def logPolarRegularResidualCircle (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) : AddCircle (2 * Real.pi) → ℝ :=
  (logPolarRegularResidual_periodic f a b C t).lift

/-- Pullback of the regular-residual circle slice along the quotient map is the literal
logarithmic residual at every angle. -/
theorem logPolarRegularResidualCircle_coe (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (a b : ℝ) (C : ℝ × ℝ) (t θ : ℝ) :
    logPolarRegularResidualCircle f a b C t (θ : AddCircle (2 * Real.pi)) =
      logPolarRegularResidual f a b C t θ := by
  exact (logPolarRegularResidual_periodic f a b C t).lift_coe θ

/-- On the actual quotient circle, the supplied logarithmic graph height is exactly the
displayed leading field plus its literal regular residual. -/
theorem logPolarHeightCircle_eq_logPolarRegularLeadingCircle_add_residualCircle
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) :
    logPolarHeightCircle f t = logPolarRegularLeadingCircle a b C t +
      logPolarRegularResidualCircle f a b C t := by
  funext θ
  obtain ⟨φ, rfl⟩ := Quotient.exists_rep θ
  change logPolarHeight f t φ = logPolarRegularLeadingCircle a b C t
    (φ : AddCircle (2 * Real.pi)) +
      logPolarRegularResidualCircle f a b C t (φ : AddCircle (2 * Real.pi))
  rw [logPolarRegularLeadingCircle_coe, logPolarRegularResidualCircle_coe]
  exact logPolarHeight_eq_logPolarRegularLeading_add_residual f a b C t φ

/-- A continuous supplied graph height gives a continuous actual-circle slice of the literal
regular residual.  This supplies a single Fourier-admissible slice only, not its time-family
regularity, harmonic equation, or the paper's field 5. -/
theorem continuous_logPolarRegularResidualCircle {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : Continuous f) (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) :
    Continuous (logPolarRegularResidualCircle f a b C t) := by
  apply continuous_coinduced_dom.mpr
  have hresidual : Continuous (logPolarRegularResidual f a b C t) := by
    have hheight : Continuous (logPolarHeight f t) :=
      hf.comp (continuous_polarBase (Real.exp t))
    change Continuous (fun θ ↦ logPolarHeight f t θ - a * t - b -
      Real.exp (-t) * (C.1 * Real.cos θ + C.2 * Real.sin θ))
    exact ((hheight.sub continuous_const).sub continuous_const).sub
      (continuous_const.mul ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)))
  have hpull : logPolarRegularResidualCircle f a b C t ∘
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
        ℝ → AddCircle (2 * Real.pi)) = logPolarRegularResidual f a b C t := by
    funext θ
    change logPolarRegularResidualCircle f a b C t (θ : AddCircle (2 * Real.pi)) = _
    exact logPolarRegularResidualCircle_coe f a b C t θ
  change Continuous (logPolarRegularResidualCircle f a b C t ∘
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
      ℝ → AddCircle (2 * Real.pi)))
  rw [hpull]
  exact hresidual

/-- A continuous supplied graph height gives a jointly continuous literal residual on the
logarithmic cylinder with the angular coordinate descended to the actual circle.  This provides
the continuity premise of a flat slice theorem, but not its harmonicity, weighted carrier, or
low-mode hypotheses. -/
theorem continuous_logPolarRegularResidualCircle_uncurry {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : Continuous f) (a b : ℝ) (C : ℝ × ℝ) :
    Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      logPolarRegularResidualCircle f a b C p.1 p.2) := by
  apply (isQuotientMap_quotient_mk' : Topology.IsQuotientMap
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
      ℝ → AddCircle (2 * Real.pi))).continuous_lift_prod_right
  have hraw : Continuous (fun p : ℝ × ℝ ↦ logPolarRegularResidual f a b C p.1 p.2) := by
    have hheight : Continuous (fun p : ℝ × ℝ ↦ logPolarHeight f p.1 p.2) := by
      change Continuous (fun p : ℝ × ℝ ↦ f
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
          (polarCoord.symm (Real.exp p.1, p.2))))
      exact hf.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp
        (continuous_polarCoord_symm.comp
          ((Real.continuous_exp.comp continuous_fst).prodMk continuous_snd)))
    change Continuous (fun p : ℝ × ℝ ↦ logPolarHeight f p.1 p.2 - a * p.1 - b -
      Real.exp (-p.1) * (C.1 * Real.cos p.2 + C.2 * Real.sin p.2))
    exact ((hheight.sub (continuous_const.mul continuous_fst)).sub continuous_const).sub
      ((Real.continuous_exp.comp (continuous_fst.neg)).mul
        ((continuous_const.mul (Real.continuous_cos.comp continuous_snd)).add
          (continuous_const.mul (Real.continuous_sin.comp continuous_snd))))
  have hpull : (fun p : ℝ × ℝ ↦ logPolarRegularResidualCircle f a b C p.1
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) p.2)) =
      fun p ↦ logPolarRegularResidual f a b C p.1 p.2 := by
    funext p
    exact logPolarRegularResidualCircle_coe f a b C p.1 p.2
  change Continuous (fun p : ℝ × ℝ ↦ logPolarRegularResidualCircle f a b C p.1
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) p.2))
  rw [hpull]
  exact hraw

/-- The jointly continuous regular residual also has the literal complex-valued form required by
the flat Fourier slice theorems.  This changes only the scalar codomain; it supplies no complex
PDE, weighted `L²` family, or coefficient condition. -/
theorem continuous_logPolarRegularResidualCircleComplex_uncurry
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f) (a b : ℝ) (C : ℝ × ℝ) :
    Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      (logPolarRegularResidualCircle f a b C p.1 p.2 : ℂ)) :=
  Complex.continuous_ofReal.comp
    (continuous_logPolarRegularResidualCircle_uncurry hf a b C)

/-- The continuous complex-valued circle section of the literal regular residual. -/
noncomputable def logPolarRegularResidualCircleComplexContinuous
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) (hf : Continuous f) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun θ ↦ (logPolarRegularResidualCircle f a b C t θ : ℂ),
    Complex.continuous_ofReal.comp (continuous_logPolarRegularResidualCircle hf a b C t)⟩

/-- The actual Haar-`L²` Fourier carrier for one continuous literal regular-residual slice.
It records the intended removal of the displayed zero and first modes, but supplies neither a
weighted cylinder estimate nor any harmonic/geometric transfer. -/
noncomputable def logPolarRegularResidualCircleLp
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) (hf : Continuous f) :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℂ
    (logPolarRegularResidualCircleComplexContinuous f a b C t hf)

/-- The actual Haar-`L²` graph slice is exactly the sum of the explicit leading circle carrier
and the literal regular-residual carrier.  This exposes the source decomposition in the same
space used by Fourier coordinates, but does not compute those coordinates or prove harmonicity. -/
theorem logPolarHeightCircleLp_eq_logPolarRegularLeadingCircleLp_add_residualCircleLp
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) (hf : Continuous f) :
    logPolarHeightCircleLp f t hf = logPolarRegularLeadingCircleLp a b C t +
      logPolarRegularResidualCircleLp f a b C t hf := by
  change ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
      (logPolarHeightCircleComplexContinuous f t hf) =
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
      (logPolarRegularLeadingCircleComplexContinuous a b C t) +
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
        (logPolarRegularResidualCircleComplexContinuous f a b C t hf)
  rw [← map_add]
  congr 1
  ext θ
  change (logPolarHeightCircle f t θ : ℂ) =
    (logPolarRegularLeadingCircle a b C t θ : ℂ) +
      (logPolarRegularResidualCircle f a b C t θ : ℂ)
  have h := congrFun
    (logPolarHeightCircle_eq_logPolarRegularLeadingCircle_add_residualCircle f a b C t) θ
  rw [← Complex.ofReal_add]
  simpa only [Pi.add_apply] using congrArg Complex.ofReal h

/-- The Haar-`L²` regular-residual carrier has the explicit descended residual as its
almost-everywhere representative. -/
theorem coeFn_logPolarRegularResidualCircleLp
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b : ℝ) (C : ℝ × ℝ) (t : ℝ) (hf : Continuous f) :
    (logPolarRegularResidualCircleLp f a b C t hf : AddCircle (2 * Real.pi) → ℂ) =ᵐ[
      @AddCircle.haarAddCircle (2 * Real.pi) inferInstance]
      fun θ ↦ (logPolarRegularResidualCircle f a b C t θ : ℂ) := by
  simpa only [logPolarRegularResidualCircleLp,
    logPolarRegularResidualCircleComplexContinuous, ContinuousMap.coe_mk] using
    ContinuousMap.coeFn_toLp (p := 2)
      (μ := @AddCircle.haarAddCircle (2 * Real.pi) inferInstance) (𝕜 := ℂ)
      (logPolarRegularResidualCircleComplexContinuous f a b C t hf)

/-- A literal uniform bound on one descended regular-residual circle slice bounds the norm of
its actual Haar-`L²` carrier.  The Haar mass is one; this is only a per-time slice estimate and
does not integrate the family in the cylinder variable. -/
theorem norm_logPolarRegularResidualCircleLp_le_of_abs_le
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b B t : ℝ} {C : ℝ × ℝ} (hf : Continuous f)
    (hB : 0 ≤ B)
    (hbound : ∀ θ : AddCircle (2 * Real.pi),
      |logPolarRegularResidualCircle f a b C t θ| ≤ B) :
    ‖logPolarRegularResidualCircleLp f a b C t hf‖ ≤ B := by
  let g := logPolarRegularResidualCircleComplexContinuous f a b C t hf
  let μ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
  have hmem : MemLp (g : AddCircle (2 * Real.pi) → ℂ) 2 μ := ContinuousMap.memLp μ ℂ g
  have hae : ∀ᵐ θ ∂μ, ‖g θ‖ ≤ B := Filter.Eventually.of_forall fun θ ↦ by
    change ‖(logPolarRegularResidualCircle f a b C t θ : ℂ)‖ ≤ B
    simpa using hbound θ
  have hnorm : eLpNorm (g : AddCircle (2 * Real.pi) → ℂ) 2 μ ≤ ENNReal.ofReal B := by
    simpa [μ] using (eLpNorm_le_of_ae_bound (p := 2) hmem.aestronglyMeasurable hae)
  change ‖hmem.toLp g‖ ≤ B
  rw [Lp.norm_toLp]
  calc
    (eLpNorm (g : AddCircle (2 * Real.pi) → ℂ) 2 μ).toReal ≤
        (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
    _ = B := ENNReal.toReal_ofReal hB

/-- The paper's literal polar residual has this exact logarithmic-cylinder normal form at
`r = exp t`.  Thus the logarithmic and dipole leading terms are not silently discarded when
comparing to the flat Fourier model. -/
theorem polarRegularResidual_exp_eq_logPolarRegularResidual
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b : ℝ) (C : ℝ × ℝ) (t θ : ℝ) :
    polarRegularResidual f a b C (Real.exp t) θ =
      logPolarRegularResidual f a b C t θ := by
  rw [polarRegularResidual, polarLogResidual, polarDipole, logPolarRegularResidual,
    logPolarHeight, Real.log_exp, Real.exp_neg]
  field_simp [Real.exp_ne_zero]

/-- A supplied polar `O(r⁻²)` bound for the literal regular residual becomes the exact
logarithmic-cylinder `O(e⁻²ᵗ)` bound at `r = exp t`.  It is a scalar coordinate conversion,
not a weighted-circle estimate or a regular-end harmonic expansion. -/
theorem abs_logPolarRegularResidual_le_exp_neg_two_of_polar
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b A t θ : ℝ} {C : ℝ × ℝ}
    (hbound : |polarRegularResidual f a b C (Real.exp t) θ| ≤
      A / (Real.exp t) ^ 2) :
    |logPolarRegularResidual f a b C t θ| ≤ A * Real.exp (-2 * t) := by
  rw [← polarRegularResidual_exp_eq_logPolarRegularResidual]
  calc
    |polarRegularResidual f a b C (Real.exp t) θ| ≤ A / (Real.exp t) ^ 2 := hbound
    _ = A * Real.exp (-2 * t) := by
      rw [show -2 * t = -(t + t) by ring, Real.exp_neg, Real.exp_add]
      field_simp [Real.exp_ne_zero]

/-- The paper-shaped uniform polar `O(r⁻²)` value estimate gives the matching rate-two norm
bound for one actual regular-residual Haar-`L²` slice.  This still does not establish temporal
measurability or the weighted cylinder integral. -/
theorem norm_logPolarRegularResidualCircleLp_le_exp_neg_two_of_polar
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b A t : ℝ} {C : ℝ × ℝ} (hf : Continuous f)
    (hA : 0 ≤ A)
    (hbound : ∀ θ : ℝ, |polarRegularResidual f a b C (Real.exp t) θ| ≤
      A / (Real.exp t) ^ 2) :
    ‖logPolarRegularResidualCircleLp f a b C t hf‖ ≤ A * Real.exp (-2 * t) := by
  apply norm_logPolarRegularResidualCircleLp_le_of_abs_le hf
    (mul_nonneg hA (Real.exp_nonneg _))
  intro θ
  obtain ⟨φ, rfl⟩ := Quotient.exists_rep θ
  rw [logPolarRegularResidualCircle_coe]
  exact abs_logPolarRegularResidual_le_exp_neg_two_of_polar (hbound φ)

/-- The actual derivative in the logarithmic radial coordinate is `r` times the actual polar
radial derivative at `r = exp t`.  This is a calculus bridge only; it does not transfer a flat
harmonic equation to the graph end. -/
theorem hasDerivAt_logPolarHeight_longitudinal
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ} {t θ : ℝ}
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (Real.exp t, θ)))) :
    HasDerivAt (fun s : ℝ ↦ logPolarHeight f s θ)
      (Real.exp t * f' (polarRadial θ)) t := by
  simpa [logPolarHeight, Function.comp_def, mul_comm] using
    (hasDerivAt_polarHeight_radial hf).comp t (Real.hasDerivAt_exp t)

/-- The corresponding `deriv` identity records the same logarithmic-to-polar derivative
conversion for later tail estimates. -/
theorem deriv_logPolarHeight_longitudinal
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ} {t θ : ℝ}
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (Real.exp t, θ)))) :
    deriv (fun s : ℝ ↦ logPolarHeight f s θ) t =
      Real.exp t * f' (polarRadial θ) :=
  (hasDerivAt_logPolarHeight_longitudinal hf).deriv

/-- The longitudinal derivative of the cylinder residual keeps the exact decaying first-mode
contribution.  It is an identity for a supplied graph height, not a claim that this residual
solves the flat Laplace equation. -/
theorem hasDerivAt_logPolarRegularResidual_longitudinal
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    {a b t θ : ℝ} {C : ℝ × ℝ}
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (Real.exp t, θ)))) :
    HasDerivAt
      ((fun s : ℝ ↦ logPolarHeight f s θ) - (fun s : ℝ ↦ a * s) - (fun _ : ℝ ↦ b) -
        (fun s : ℝ ↦ Real.exp (-s) * (C.1 * Real.cos θ + C.2 * Real.sin θ)))
      ((Real.exp t * f' (polarRadial θ) - a - 0) -
        ((-Real.exp (-t)) * (C.1 * Real.cos θ + C.2 * Real.sin θ))) t := by
  have hheight := hasDerivAt_logPolarHeight_longitudinal hf
  have hlinear : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t hneg
  have htail : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-s) * (C.1 * Real.cos θ + C.2 * Real.sin θ))
      ((-Real.exp (-t)) * (C.1 * Real.cos θ + C.2 * Real.sin θ)) t :=
    hexp.mul_const _
  exact ((hheight.sub hlinear).sub (hasDerivAt_const t b)).sub htail

/-- A supplied polar `O(r⁻²)` radial remainder becomes the exact longitudinal `O(e⁻ᵗ)`
remainder in the logarithmic cylinder coordinate.  This matches the rate needed for a future
Fourier-tail comparison, but assumes the graph derivative estimate rather than deriving it from
the paper's geometric regular-end hypothesis. -/
theorem abs_deriv_logPolarHeight_sub_le_exp_neg_of_radial_remainder
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    {a B t θ : ℝ}
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (Real.exp t, θ))))
    (hrem : |f' (polarRadial θ) - a / Real.exp t| ≤ B / (Real.exp t) ^ 2) :
    |deriv (fun s : ℝ ↦ logPolarHeight f s θ) t - a| ≤ B * Real.exp (-t) := by
  rw [deriv_logPolarHeight_longitudinal hf]
  have hpos : 0 < Real.exp t := Real.exp_pos t
  have hmul := mul_le_mul_of_nonneg_left hrem (le_of_lt hpos)
  calc
    |Real.exp t * f' (polarRadial θ) - a| =
        |Real.exp t * (f' (polarRadial θ) - a / Real.exp t)| := by
      field_simp [hpos.ne']
    _ = Real.exp t * |f' (polarRadial θ) - a / Real.exp t| := by
      rw [abs_mul, abs_of_pos hpos]
    _ ≤ Real.exp t * (B / (Real.exp t) ^ 2) := hmul
    _ = B * Real.exp (-t) := by
      rw [Real.exp_neg]
      field_simp [hpos.ne']

/-- Pulling the literal regular-end remainder from polar radius to logarithmic radius multiplies
its radial derivative by `exp t`.  This is an exact chain-rule bridge; it does not assert any
harmonicity or Fourier representation for the remainder. -/
theorem hasDerivAt_logPolarRegularResidual_of_polar
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b t θ : ℝ} {C : ℝ × ℝ} {d : ℝ}
    (hpolar : HasDerivAt (fun r : ℝ ↦ polarRegularResidual f a b C r θ) d (Real.exp t)) :
    HasDerivAt (fun s : ℝ ↦ logPolarRegularResidual f a b C s θ)
      (Real.exp t * d) t := by
  have hcomp := hpolar.comp t (Real.hasDerivAt_exp t)
  have hfun : (fun s : ℝ ↦ polarRegularResidual f a b C (Real.exp s) θ) =
      fun s : ℝ ↦ logPolarRegularResidual f a b C s θ := by
    funext s
    exact polarRegularResidual_exp_eq_logPolarRegularResidual f a b C s θ
  simpa only [Function.comp_def, hfun, mul_comm] using hcomp

/-- A literal polar `O(r⁻³)` derivative bound for the regular-end residual becomes the
cylindrical `O(e⁻²ᵗ)` derivative bound.  This is the exact rate conversion needed before a
future regular-end chart can compare the residual with the flat high Fourier tail; it neither
constructs that chart nor identifies a geometric harmonic field. -/
theorem abs_deriv_logPolarRegularResidual_le_exp_neg_two_of_polar
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b A t θ : ℝ} {C : ℝ × ℝ}
    (hpolar : HasDerivAt (fun r : ℝ ↦ polarRegularResidual f a b C r θ)
      (deriv (fun r : ℝ ↦ polarRegularResidual f a b C r θ) (Real.exp t)) (Real.exp t))
    (hbound : |deriv (fun r : ℝ ↦ polarRegularResidual f a b C r θ) (Real.exp t)| ≤
      A / (Real.exp t) ^ 3) :
    |deriv (fun s : ℝ ↦ logPolarRegularResidual f a b C s θ) t| ≤
      A * Real.exp (-2 * t) := by
  rw [(hasDerivAt_logPolarRegularResidual_of_polar hpolar).deriv, abs_mul,
    abs_of_pos (Real.exp_pos t)]
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt (Real.exp_pos t))
  calc
    Real.exp t * |deriv (fun r : ℝ ↦ polarRegularResidual f a b C r θ) (Real.exp t)| ≤
        Real.exp t * (A / (Real.exp t) ^ 3) := hmul
    _ = A * Real.exp (-2 * t) := by
      rw [show -2 * t = -(t + t) by ring, Real.exp_neg, Real.exp_add]
      field_simp [Real.exp_ne_zero]

/-- The angular derivative of the literal regular residual is unchanged by the radial
logarithmic reparametrization.  This is only an exact coordinate identity, not a flat harmonic
equation or a geometric regular-end transfer. -/
theorem hasDerivAt_logPolarRegularResidual_angular_of_polar
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b t θ : ℝ} {C : ℝ × ℝ} {d : ℝ}
    (hpolar : HasDerivAt (fun φ : ℝ ↦ polarRegularResidual f a b C (Real.exp t) φ) d θ) :
    HasDerivAt (fun φ : ℝ ↦ logPolarRegularResidual f a b C t φ) d θ := by
  have hfun : (fun φ : ℝ ↦ polarRegularResidual f a b C (Real.exp t) φ) =
      fun φ : ℝ ↦ logPolarRegularResidual f a b C t φ := by
    funext φ
    exact polarRegularResidual_exp_eq_logPolarRegularResidual f a b C t φ
  simpa only [hfun] using hpolar

/-- A polar angular derivative estimate of the literal residual of order `r⁻²` is the same
`e⁻²ᵗ` estimate in logarithmic-cylinder coordinates.  It does not construct a conformal chart,
identify a Riemannian gradient, or supply any harmonic/Fourier transfer. -/
theorem abs_deriv_logPolarRegularResidual_angular_le_exp_neg_two_of_polar
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b A t θ : ℝ} {C : ℝ × ℝ}
    (hpolar : HasDerivAt (fun φ : ℝ ↦ polarRegularResidual f a b C (Real.exp t) φ)
      (deriv (fun φ : ℝ ↦ polarRegularResidual f a b C (Real.exp t) φ) θ) θ)
    (hbound : |deriv (fun φ : ℝ ↦ polarRegularResidual f a b C (Real.exp t) φ) θ| ≤
      A / (Real.exp t) ^ 2) :
    |deriv (fun φ : ℝ ↦ logPolarRegularResidual f a b C t φ) θ| ≤
      A * Real.exp (-2 * t) := by
  rw [(hasDerivAt_logPolarRegularResidual_angular_of_polar hpolar).deriv]
  calc
    |deriv (fun φ : ℝ ↦ polarRegularResidual f a b C (Real.exp t) φ) θ| ≤
        A / (Real.exp t) ^ 2 := hbound
    _ = A * Real.exp (-2 * t) := by
      rw [show -2 * t = -(t + t) by ring, Real.exp_neg, Real.exp_add]
      field_simp [Real.exp_ne_zero]

/-- The literal Cartesian residual pulls back to the literal full polar residual. -/
theorem cartesianRegularResidual_polarBase
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (a b : ℝ) (C : ℝ × ℝ) {r θ : ℝ} (hr : 0 < r) :
    cartesianRegularResidual f a b C (polarBase r θ) =
      polarRegularResidual f a b C r θ := by
  rw [cartesianRegularResidual, polarRegularResidual, polarLogResidual, polarHeight,
    polarDipole, norm_polarBase r θ hr]
  simp [polarBase]
  field_simp [hr.ne']

/-- The literal Cartesian residual itself has the polar radial derivative, with no separately
postulated pullback equality: positivity of the radius supplies that equality locally. -/
theorem hasDerivAt_polarRegularResidual_radial_of_literalCartesianResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b r θ : ℝ} {C : ℝ × ℝ}
    {R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 0 < r)
    (hR : HasFDerivAt (cartesianRegularResidual f a b C) R' (polarBase r θ)) :
    HasDerivAt (fun s : ℝ ↦ polarRegularResidual f a b C s θ) (R' (polarRadial θ)) r := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s, θ)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
  have hcart := (hR.comp r
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp r
      ((hasFDerivAt_polarCoord_symm (r, θ)).comp r hline.hasFDerivAt))).hasDerivAt
  change HasDerivAt
    (fun s : ℝ ↦ cartesianRegularResidual f a b C (polarBase s θ)) _ r at hcart
  have hcart' : HasDerivAt
      (fun s : ℝ ↦ cartesianRegularResidual f a b C (polarBase s θ))
      (R' (polarRadial θ)) r := by
    convert hcart using 1
    simp [polarRadial, ContinuousLinearMap.comp_apply, fderivPolarCoordSymm]
  apply hcart'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hr] with s hs
  exact (cartesianRegularResidual_polarBase f a b C hs).symm

/-- The literal Cartesian residual's operator-norm bound yields the radial polar source bound
without a separate pullback-equality premise. -/
theorem abs_deriv_polarRegularResidual_radial_le_of_literalCartesianResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b r θ A : ℝ} {C : ℝ × ℝ}
    {R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 0 < r)
    (hR : HasFDerivAt (cartesianRegularResidual f a b C) R' (polarBase r θ))
    (hRbound : ‖R'‖ ≤ A / r ^ 3) :
    |deriv (fun s : ℝ ↦ polarRegularResidual f a b C s θ) r| ≤ A / r ^ 3 := by
  rw [(hasDerivAt_polarRegularResidual_radial_of_literalCartesianResidual hr hR).deriv]
  have hop := R'.le_opNorm (polarRadial θ)
  rw [norm_polarRadial, mul_one] at hop
  simpa only [Real.norm_eq_abs] using le_trans hop hRbound

/-- The literal Cartesian `O(|X|⁻³)` derivative hypothesis in the regular-end expansion
directly yields cylindrical `O(e⁻²ᵗ)` decay for the full logarithmic residual.  The result still
concerns only the supplied graphical exterior coordinate; no conformal or harmonic transfer to
the paper surface is asserted. -/
theorem abs_deriv_logPolarRegularResidual_le_exp_neg_two_of_literalCartesianResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b A t θ : ℝ} {C : ℝ × ℝ}
    {R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hR : HasFDerivAt (cartesianRegularResidual f a b C) R'
      (polarBase (Real.exp t) θ))
    (hRbound : ‖R'‖ ≤ A / (Real.exp t) ^ 3) :
    |deriv (fun s : ℝ ↦ logPolarRegularResidual f a b C s θ) t| ≤
      A * Real.exp (-2 * t) := by
  have hp := hasDerivAt_polarRegularResidual_radial_of_literalCartesianResidual
    (Real.exp_pos t) hR
  apply abs_deriv_logPolarRegularResidual_le_exp_neg_two_of_polar
  · rw [hp.deriv]
    exact hp
  · exact abs_deriv_polarRegularResidual_radial_le_of_literalCartesianResidual
      (Real.exp_pos t) hR hRbound

/-- A Cartesian residual whose polar pullback is the literal full residual gives its radial
derivative by the actual radial polar direction. -/
theorem hasDerivAt_polarRegularResidual_radial_of_cartesian
    {f R : WithLp 2 (ℝ × ℝ) → ℝ} {a b r θ : ℝ} {C : ℝ × ℝ}
    {R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hsource : (fun s : ℝ ↦ polarRegularResidual f a b C s θ) = fun s ↦
      R ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (s, θ))))
    (hR : HasFDerivAt R R'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ)))) :
    HasDerivAt (fun s : ℝ ↦ polarRegularResidual f a b C s θ) (R' (polarRadial θ)) r := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s, θ)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
  have h := (hR.comp r
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp r
      ((hasFDerivAt_polarCoord_symm (r, θ)).comp r hline.hasFDerivAt))).hasDerivAt
  rw [hsource]
  simpa [polarRadial, Function.comp_def, ContinuousLinearMap.comp_apply,
    fderivPolarCoordSymm] using h

/-- A Cartesian operator-norm derivative estimate gives the exact radial source-order bound on
the polar residual. -/
theorem abs_deriv_polarRegularResidual_radial_le_of_cartesian
    {f R : WithLp 2 (ℝ × ℝ) → ℝ} {a b r θ A : ℝ} {C : ℝ × ℝ}
    {R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hsource : (fun s : ℝ ↦ polarRegularResidual f a b C s θ) = fun s ↦
      R ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (s, θ))))
    (hR : HasFDerivAt R R'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hRbound : ‖R'‖ ≤ A / r ^ 3) :
    |deriv (fun s : ℝ ↦ polarRegularResidual f a b C s θ) r| ≤ A / r ^ 3 := by
  rw [(hasDerivAt_polarRegularResidual_radial_of_cartesian hsource hR).deriv]
  have hop := R'.le_opNorm (polarRadial θ)
  rw [norm_polarRadial, mul_one] at hop
  simpa only [Real.norm_eq_abs] using le_trans hop hRbound

theorem inner_polarRadial_polarAngular (r θ : ℝ) :
    ⟪polarRadial θ, polarAngular r θ⟫_ℝ = 0 := by
  rw [show polarRadial θ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (Real.cos θ, Real.sin θ) by rfl]
  rw [show polarAngular r θ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
        (-r * Real.sin θ, r * Real.cos θ) by rfl]
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.ofLp_toLp]
  rw [Real.inner_apply, Real.inner_apply]
  change Real.cos θ * (-r * Real.sin θ) + Real.sin θ * (r * Real.cos θ) = 0
  ring

theorem inner_polarAngular_self (r θ : ℝ) :
    ⟪polarAngular r θ, polarAngular r θ⟫_ℝ = r ^ 2 := by
  rw [show polarAngular r θ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
        (-r * Real.sin θ, r * Real.cos θ) by rfl]
  rw [WithLp.prod_inner_apply]
  change (-r * Real.sin θ) * (-r * Real.sin θ) +
    (r * Real.cos θ) * (r * Real.cos θ) = r ^ 2
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- At positive radius, the angular polar direction has Euclidean norm `r`. -/
theorem norm_polarAngular (r θ : ℝ) (hr : 0 < r) : ‖polarAngular r θ‖ = r := by
  rw [norm_eq_sqrt_real_inner, inner_polarAngular_self, Real.sqrt_sq_eq_abs, abs_of_pos hr]

/-- The scalar envelope obtained by combining a source-shaped Cartesian residual-Hessian bound
with the literal regular leading term.  It is only a pointwise envelope for the parametrized
graph normal coefficient; the paper's differentiated residual bound remains an explicit input. -/
def cartesianRegularSecondFundamentalEnvelope (a R : ℝ) (C : ℝ × ℝ) (r : ℝ) : ℝ :=
  R / r ^ 4 + 3 * |a| / r ^ 2 + 14 * ‖cartesianDipoleCoefficient C‖ / r ^ 3

/-- Outside the unit disk, the literal residual-plus-leading Hessian envelope has the displayed
inverse-square rate.  This is only scalar rate algebra; it does not supply the nonnegative
residual coefficient or the `O(r⁻⁴)` hypothesis from a geometric regular end. -/
theorem cartesianRegularSecondFundamentalEnvelope_le_inverse_square
    (a R : ℝ) (C : ℝ × ℝ) {r : ℝ} (hr : 1 ≤ r) (hR : 0 ≤ R) :
    cartesianRegularSecondFundamentalEnvelope a R C r ≤
      (R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / r ^ 2 := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr2 : 0 < r ^ 2 := pow_pos hr0 _
  have hr3 : 0 < r ^ 3 := pow_pos hr0 _
  have hr4 : 0 < r ^ 4 := pow_pos hr0 _
  have h24 : r ^ 2 ≤ r ^ 4 := by
    calc
      r ^ 2 ≤ r ^ 2 * r ^ 2 := le_mul_of_one_le_right (sq_nonneg _)
        (show 1 ≤ r ^ 2 from one_le_pow₀ hr)
      _ = r ^ 4 := by ring
  have h23 : r ^ 2 ≤ r ^ 3 := by
    calc
      r ^ 2 ≤ r ^ 2 * r := le_mul_of_one_le_right (sq_nonneg _) hr
      _ = r ^ 3 := by ring
  have hRterm : R / r ^ 4 ≤ R / r ^ 2 := by
    apply (div_le_div_iff₀ hr4 hr2).2
    gcongr
  have hCterm : 14 * ‖cartesianDipoleCoefficient C‖ / r ^ 3 ≤
      14 * ‖cartesianDipoleCoefficient C‖ / r ^ 2 := by
    apply (div_le_div_iff₀ hr3 hr2).2
    gcongr
  calc
    cartesianRegularSecondFundamentalEnvelope a R C r =
        R / r ^ 4 + 3 * |a| / r ^ 2 + 14 * ‖cartesianDipoleCoefficient C‖ / r ^ 3 := rfl
    _ ≤ R / r ^ 2 + 3 * |a| / r ^ 2 + 14 * ‖cartesianDipoleCoefficient C‖ / r ^ 2 := by
      gcongr
    _ = (R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / r ^ 2 := by ring

/- The leading term itself has the corresponding inverse-square estimate once the exterior
radius is at least one.  This is the quantitative source-side consumer needed when the residual
Hessian is supplied separately; it is not an estimate for the geometric end. -/
theorem abs_iteratedFDeriv_two_cartesianRegularLeading_le_inverse_square
    {a b : ℝ} {C : ℝ × ℝ} {x : WithLp 2 (ℝ × ℝ)}
    (hr : 1 ≤ ‖x‖) (m : Fin 2 → WithLp 2 (ℝ × ℝ)) :
    |iteratedFDeriv ℝ 2 (cartesianRegularLeading a b C) x m| ≤
      (3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / ‖x‖ ^ 2 *
        ‖m 0‖ * ‖m 1‖ := by
  have hnorm_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hr
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hnorm_pos)
  have hnorm_ne : ‖x‖ ≠ 0 := ne_of_gt hnorm_pos
  have hnorm_two_pos : 0 < ‖x‖ ^ 2 := pow_pos hnorm_pos _
  have hnorm_three_pos : 0 < ‖x‖ ^ 3 := pow_pos hnorm_pos _
  have htwo_le_three : ‖x‖ ^ 2 ≤ ‖x‖ ^ 3 := by
    calc
      ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖x‖ :=
        le_mul_of_one_le_right (sq_nonneg _) hr
      _ = ‖x‖ ^ 3 := by ring
  have hbase := abs_iteratedFDeriv_two_cartesianRegularLeading_le
    (a := a) (b := b) (C := C) (x := x) m hx
  have hdipole :
      14 * ‖cartesianDipoleCoefficient C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 ≤
        14 * ‖cartesianDipoleCoefficient C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2 := by
    apply (div_le_div_iff₀ hnorm_three_pos hnorm_two_pos).2
    exact mul_le_mul_of_nonneg_left htwo_le_three (by positivity)
  calc
    |iteratedFDeriv ℝ 2 (cartesianRegularLeading a b C) x m| ≤
        |a| * (3 * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2) +
          14 * ‖cartesianDipoleCoefficient C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 3 := hbase
    _ ≤ |a| * (3 * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2) +
          14 * ‖cartesianDipoleCoefficient C‖ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2 := by
      gcongr
    _ = (3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / ‖x‖ ^ 2 *
          ‖m 0‖ * ‖m 1‖ := by
      field_simp [hnorm_ne]

/- The source-side leading estimate now feeds the normal-coefficient consumer directly.  The
residual Hessian rate is still an explicit hypothesis, so this is not a geometric end estimate. -/
theorem abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le_inverse_square_of_cartesianRegularResidual_hessian_bound
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (hr : 1 ≤ ‖x‖) (hR : 0 ≤ R) (hf : ContDiffAt ℝ 2 f x)
    (hresidual : ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) x m| ≤
        R * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 4)
    (m : Fin 2 → WithLp 2 (ℝ × ℝ)) :
    |⟪graphUnitNormal (fderiv ℝ f x), iteratedFDeriv ℝ 2 (graphMap f) x m⟫_ℝ| ≤
      (R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / ‖x‖ ^ 2 *
        ‖m 0‖ * ‖m 1‖ := by
  have hnorm_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hr
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hnorm_pos)
  have hnorm_ne : ‖x‖ ≠ 0 := ne_of_gt hnorm_pos
  have hnorm_two_pos : 0 < ‖x‖ ^ 2 := pow_pos hnorm_pos _
  have hnorm_four_pos : 0 < ‖x‖ ^ 4 := pow_pos hnorm_pos _
  have hnorm_two_ge_one : 1 ≤ ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x]
  have htwo_le_four : ‖x‖ ^ 2 ≤ ‖x‖ ^ 4 := by
    calc
      ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖x‖ ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) hnorm_two_ge_one
      _ = ‖x‖ ^ 4 := by ring
  have hresidual_le :
      R * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 4 ≤
        R * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2 := by
    apply (div_le_div_iff₀ hnorm_four_pos hnorm_two_pos).2
    exact mul_le_mul_of_nonneg_left htwo_le_four (by positivity)
  have hbase := abs_inner_graphUnitNormal_iteratedFDeriv_two_graphMap_le_of_cartesianRegularResidual_of_ne_zero
    hf hx m (hresidual m)
      (abs_iteratedFDeriv_two_cartesianRegularLeading_le_inverse_square
        (a := a) (b := b) (C := C) (x := x) hr m)
  calc
    |⟪graphUnitNormal (fderiv ℝ f x), iteratedFDeriv ℝ 2 (graphMap f) x m⟫_ℝ| ≤
        R * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 4 +
          (3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / ‖x‖ ^ 2 *
            ‖m 0‖ * ‖m 1‖ := hbase
    _ ≤ R * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 2 +
          (3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / ‖x‖ ^ 2 *
            ‖m 0‖ * ‖m 1‖ := by
      exact add_le_add_left hresidual_le _
    _ = (R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / ‖x‖ ^ 2 *
          ‖m 0‖ * ‖m 1‖ := by
      field_simp [hnorm_ne]
      ring

/-- A uniform Cartesian `O(r⁻⁴)` residual-Hessian hypothesis feeds directly into a bilinear
pointwise envelope for the actual parametrized graph second-fundamental form.  This is not a
proof that the regular end has that residual estimate, nor an intrinsic curvature statement. -/
theorem abs_graphParametricSecondFundamentalForm_apply_le_of_cartesianRegularResidual_hessian_envelope
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} {r θ : ℝ}
    (hr : 0 < r) (hf : ContDiffAt ℝ 2 f (polarBase r θ))
    (hresidual : ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4)
    (m : Fin 2 → WithLp 2 (ℝ × ℝ)) :
    |graphParametricSecondFundamentalForm f (polarBase r θ) hf m| ≤
      cartesianRegularSecondFundamentalEnvelope a R C r * ‖m 0‖ * ‖m 1‖ := by
  have hx : polarBase r θ ≠ 0 := by
    intro hzero
    have hnorm : ‖polarBase r θ‖ = 0 := by rw [hzero, norm_zero]
    rw [norm_polarBase r θ hr] at hnorm
    exact (ne_of_gt hr) hnorm
  have h := abs_graphParametricSecondFundamentalForm_apply_le_of_cartesianRegularResidual_leading_bound
    hf hx m (hresidual m)
  rw [norm_polarBase r θ hr] at h
  calc
    |graphParametricSecondFundamentalForm f (polarBase r θ) hf m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4 +
          (|a| * (3 * ‖m 0‖ * ‖m 1‖ / r ^ 2) +
            14 * ‖cartesianDipoleCoefficient C‖ * ‖m 0‖ * ‖m 1‖ / r ^ 3) := h
    _ = cartesianRegularSecondFundamentalEnvelope a R C r * ‖m 0‖ * ‖m 1‖ := by
      rw [cartesianRegularSecondFundamentalEnvelope]
      ring

/-- The same supplied Cartesian residual-Hessian envelope controls the full operator norm of the
parametrized graph second-fundamental form.  The nonnegativity premise on the residual constant
is explicit, and this remains an extrinsic coordinate estimate rather than finite total curvature. -/
theorem norm_graphParametricSecondFundamentalForm_le_of_cartesianRegularResidual_hessian_envelope
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} {r θ : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hf : ContDiffAt ℝ 2 f (polarBase r θ))
    (hresidual : ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4) :
    ‖graphParametricSecondFundamentalForm f (polarBase r θ) hf‖ ≤
      cartesianRegularSecondFundamentalEnvelope a R C r := by
  apply ContinuousMultilinearMap.opNorm_le_bound
    (by
      rw [cartesianRegularSecondFundamentalEnvelope]
      positivity)
  intro m
  calc
    ‖graphParametricSecondFundamentalForm f (polarBase r θ) hf m‖ =
        |graphParametricSecondFundamentalForm f (polarBase r θ) hf m| :=
      Real.norm_eq_abs _
    _ ≤ cartesianRegularSecondFundamentalEnvelope a R C r * ‖m 0‖ * ‖m 1‖ :=
      abs_graphParametricSecondFundamentalForm_apply_le_of_cartesianRegularResidual_hessian_envelope
        hr hf hresidual m
    _ = cartesianRegularSecondFundamentalEnvelope a R C r * ∏ i, ‖m i‖ := by
      rw [Fin.prod_univ_two]
      ring

/-- Outside the unit disk, the supplied Cartesian residual-Hessian estimate yields an explicit
inverse-square operator-norm bound for the full parametrized graph second-fundamental form.  The
rate is the needed extrinsic precursor, but the residual estimate and intrinsic identification
remain separate obligations. -/
theorem norm_graphParametricSecondFundamentalForm_le_inverse_square_of_cartesianRegularResidual_hessian_bound
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} {r θ : ℝ}
    (hr : 1 ≤ r) (hR : 0 ≤ R) (hf : ContDiffAt ℝ 2 f (polarBase r θ))
    (hresidual : ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4) :
    ‖graphParametricSecondFundamentalForm f (polarBase r θ) hf‖ ≤
      (R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / r ^ 2 := by
  calc
    ‖graphParametricSecondFundamentalForm f (polarBase r θ) hf‖ ≤
        cartesianRegularSecondFundamentalEnvelope a R C r :=
      norm_graphParametricSecondFundamentalForm_le_of_cartesianRegularResidual_hessian_envelope
        (lt_of_lt_of_le zero_lt_one hr) hR hf hresidual
    _ ≤ (R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / r ^ 2 :=
      cartesianRegularSecondFundamentalEnvelope_le_inverse_square a R C hr hR

/-- The inverse-square operator bound gives the corresponding bilinear estimate on arbitrary
directions, with the expected product of their norms.  This is a coordinate tensor estimate and
does not identify the parametrized coefficient with an intrinsic or Hilbert--Schmidt `II`. -/
theorem abs_graphParametricSecondFundamentalForm_apply_le_inverse_square_of_cartesianRegularResidual_hessian_bound
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} {r θ : ℝ}
    (hr : 1 ≤ r) (hR : 0 ≤ R) (hf : ContDiffAt ℝ 2 f (polarBase r θ))
    (hresidual : ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4)
    (m : Fin 2 → WithLp 2 (ℝ × ℝ)) :
    |graphParametricSecondFundamentalForm f (polarBase r θ) hf m| ≤
      (R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / r ^ 2 *
        ‖m 0‖ * ‖m 1‖ := by
  have hnorm := (graphParametricSecondFundamentalForm f (polarBase r θ) hf).le_opNorm m
  have hrate := norm_graphParametricSecondFundamentalForm_le_inverse_square_of_cartesianRegularResidual_hessian_bound
    hr hR hf hresidual
  calc
    |graphParametricSecondFundamentalForm f (polarBase r θ) hf m| =
        ‖graphParametricSecondFundamentalForm f (polarBase r θ) hf m‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ‖graphParametricSecondFundamentalForm f (polarBase r θ) hf‖ *
        ‖m 0‖ * ‖m 1‖ := by
      rw [Fin.prod_univ_two] at hnorm
      simpa [mul_assoc] using hnorm
    _ ≤ (R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / r ^ 2 *
        ‖m 0‖ * ‖m 1‖ := by
      gcongr

/-- A Cartesian orthonormal-basis square-sum surrogate for the parametrized graph coefficient.
This is deliberately a coordinate quantity; it is not the intrinsic Hilbert--Schmidt norm of a
second fundamental form on a geometric surface. -/
noncomputable def graphParametricSecondFundamentalFormCartesianBasisHSNorm
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (x : WithLp 2 (ℝ × ℝ))
    (hf : ContDiffAt ℝ 2 f x) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2,
    (graphParametricSecondFundamentalForm f x hf
      ![polarCoordinateOrthonormalBasis i, polarCoordinateOrthonormalBasis j]) ^ 2)

/-- Under the supplied residual-Hessian estimate, the Cartesian basis square-sum surrogate has the
expected inverse-square rate.  The factor `2` is the elementary four-coefficient bound, and no
intrinsic metric or area identification is used. -/
theorem graphParametricSecondFundamentalFormCartesianBasisHSNorm_le_inverse_square_of_cartesianRegularResidual_hessian_bound
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} {r θ : ℝ}
    (hr : 1 ≤ r) (hR : 0 ≤ R) (hf : ContDiffAt ℝ 2 f (polarBase r θ))
    (hresidual : ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4) :
    graphParametricSecondFundamentalFormCartesianBasisHSNorm
        (f := f) (polarBase r θ) hf ≤
      2 * ((R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / r ^ 2) := by
  let K : ℝ := (R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) / r ^ 2
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hcoeff (i j : Fin 2) :
      (graphParametricSecondFundamentalForm f (polarBase r θ) hf
        ![polarCoordinateOrthonormalBasis i, polarCoordinateOrthonormalBasis j]) ^ 2 ≤ K ^ 2 := by
    have h := abs_graphParametricSecondFundamentalForm_apply_le_inverse_square_of_cartesianRegularResidual_hessian_bound
      hr hR hf hresidual
        ![polarCoordinateOrthonormalBasis i, polarCoordinateOrthonormalBasis j]
    have habs : |graphParametricSecondFundamentalForm f (polarBase r θ) hf
        ![polarCoordinateOrthonormalBasis i, polarCoordinateOrthonormalBasis j]| ≤ K := by
      simpa [K, polarCoordinateOrthonormalBasis.norm_eq_one] using h
    exact (sq_le_sq).2 (by simpa [abs_of_nonneg hK] using habs)
  have hsum :
      ∑ i : Fin 2, ∑ j : Fin 2,
        (graphParametricSecondFundamentalForm f (polarBase r θ) hf
          ![polarCoordinateOrthonormalBasis i, polarCoordinateOrthonormalBasis j]) ^ 2 ≤
        4 * K ^ 2 := by
    calc
      ∑ i : Fin 2, ∑ j : Fin 2,
          (graphParametricSecondFundamentalForm f (polarBase r θ) hf
            ![polarCoordinateOrthonormalBasis i, polarCoordinateOrthonormalBasis j]) ^ 2 ≤
          ∑ i : Fin 2, ∑ j : Fin 2, K ^ 2 := by
            refine Finset.sum_le_sum (fun i hi ↦ ?_)
            refine Finset.sum_le_sum (fun j hj ↦ ?_)
            exact hcoeff i j
      _ = 4 * K ^ 2 := by
        simp only [Fin.sum_univ_two]
        ring
  have hsnonneg : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      (graphParametricSecondFundamentalForm f (polarBase r θ) hf
        ![polarCoordinateOrthonormalBasis i, polarCoordinateOrthonormalBasis j]) ^ 2 := by
    positivity
  dsimp [graphParametricSecondFundamentalFormCartesianBasisHSNorm]
  nlinarith [Real.sq_sqrt hsnonneg, Real.sqrt_nonneg
    (∑ i : Fin 2, ∑ j : Fin 2,
      (graphParametricSecondFundamentalForm f (polarBase r θ) hf
        ![polarCoordinateOrthonormalBasis i, polarCoordinateOrthonormalBasis j]) ^ 2)]

/- The following identity is the finite-dimensional Parseval step needed to compare the
explicit graph normal with the Cartesian metric determinant.  It is an inner-product identity
for the supplied `L²` coordinate basis, not an area formula. -/
theorem norm_sq_adjoint_one_eq_sum_fderiv_basis_sq
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :
    ‖(ContinuousLinearMap.adjoint f') 1‖ ^ 2 =
      ∑ i : Fin 2, (f' (polarCoordinateOrthonormalBasis i)) ^ 2 := by
  rw [← polarCoordinateOrthonormalBasis.sum_sq_inner_left
    ((ContinuousLinearMap.adjoint f') 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp

/-- The explicit graph normal length agrees with the Cartesian graph metric determinant.  This
is still a pointwise linear algebra identity; it does not identify a nonlinear graph density with
Hausdorff or induced area. -/
theorem norm_sq_graphNormalCandidate_eq_graphPullbackMetric_cartesian_det
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :
    ‖graphNormalCandidate f'‖ ^ 2 =
      graphPullbackMetric f' (polarCoordinateOrthonormalBasis 0)
          (polarCoordinateOrthonormalBasis 0) *
        graphPullbackMetric f' (polarCoordinateOrthonormalBasis 1)
          (polarCoordinateOrthonormalBasis 1) -
        graphPullbackMetric f' (polarCoordinateOrthonormalBasis 0)
          (polarCoordinateOrthonormalBasis 1) ^ 2 := by
  rw [norm_sq_graphNormalCandidate, norm_sq_adjoint_one_eq_sum_fderiv_basis_sq,
    graphPullbackMetric_cartesian_det]
  simp only [Fin.sum_univ_two]
  ring

/-- The determinant of the normalized parametrized graph coefficient, divided by the explicit
normal-length square, has the expected Hessian-determinant formula.  This is a coordinate
extrinsic candidate identity; it is not an intrinsic Gauss-curvature theorem. -/
noncomputable def graphParametricGaussianCurvatureCandidate
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (x : WithLp 2 (ℝ × ℝ))
    (hf : ContDiffAt ℝ 2 f x) : ℝ :=
  (graphParametricSecondFundamentalForm f x hf
      ![polarCoordinateOrthonormalBasis 0, polarCoordinateOrthonormalBasis 0] *
    graphParametricSecondFundamentalForm f x hf
      ![polarCoordinateOrthonormalBasis 1, polarCoordinateOrthonormalBasis 1] -
    graphParametricSecondFundamentalForm f x hf
      ![polarCoordinateOrthonormalBasis 0, polarCoordinateOrthonormalBasis 1] *
    graphParametricSecondFundamentalForm f x hf
      ![polarCoordinateOrthonormalBasis 1, polarCoordinateOrthonormalBasis 0]) /
    ‖graphNormalCandidate (fderiv ℝ f x)‖ ^ 2

theorem graphParametricGaussianCurvatureCandidate_eq_hessianDet_div_normalNorm_four
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {x : WithLp 2 (ℝ × ℝ)}
    (hf : ContDiffAt ℝ 2 f x) :
    graphParametricGaussianCurvatureCandidate x hf =
      (iteratedFDeriv ℝ 2 f x
          ![polarCoordinateOrthonormalBasis 0, polarCoordinateOrthonormalBasis 0] *
        iteratedFDeriv ℝ 2 f x
          ![polarCoordinateOrthonormalBasis 1, polarCoordinateOrthonormalBasis 1] -
        iteratedFDeriv ℝ 2 f x
          ![polarCoordinateOrthonormalBasis 0, polarCoordinateOrthonormalBasis 1] *
        iteratedFDeriv ℝ 2 f x
          ![polarCoordinateOrthonormalBasis 1, polarCoordinateOrthonormalBasis 0]) /
      ‖graphNormalCandidate (fderiv ℝ f x)‖ ^ 4 := by
  unfold graphParametricGaussianCurvatureCandidate
  rw [graphParametricSecondFundamentalForm_apply,
    graphParametricSecondFundamentalForm_apply,
    graphParametricSecondFundamentalForm_apply,
    graphParametricSecondFundamentalForm_apply]
  rw [inner_graphUnitNormal_iteratedFDeriv_two_graphMap hf,
    inner_graphUnitNormal_iteratedFDeriv_two_graphMap hf,
    inner_graphUnitNormal_iteratedFDeriv_two_graphMap hf,
    inner_graphUnitNormal_iteratedFDeriv_two_graphMap hf]
  have hne : ‖graphNormalCandidate (fderiv ℝ f x)‖ ≠ 0 :=
    ne_of_gt (norm_pos_graphNormalCandidate _)
  field_simp [hne]

/-- A displayed inverse-square bound for the Cartesian Hessian envelope gives all four polar
coefficient bounds required by the graph density candidate.  The separate envelope-rate premise
is retained explicitly: deriving it from a paper regular end is still open. -/
theorem graphParametricSecondFundamentalForm_polar_component_bounds_of_cartesianRegularResidual_hessian_envelope
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R K : ℝ} {C : ℝ × ℝ} {r θ : ℝ}
    (hr : 0 < r) (hf : ContDiffAt ℝ 2 f (polarBase r θ))
    (hresidual : ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4)
    (henvelope : cartesianRegularSecondFundamentalEnvelope a R C r ≤ K / r ^ 2) :
    |graphParametricSecondFundamentalForm f (polarBase r θ) hf
        ![polarRadial θ, polarRadial θ]| ≤ K / r ^ 2 ∧
    |graphParametricSecondFundamentalForm f (polarBase r θ) hf
        ![polarAngular r θ, polarAngular r θ]| ≤ K ∧
    |graphParametricSecondFundamentalForm f (polarBase r θ) hf
        ![polarRadial θ, polarAngular r θ]| ≤ K / r ∧
    |graphParametricSecondFundamentalForm f (polarBase r θ) hf
        ![polarAngular r θ, polarRadial θ]| ≤ K / r := by
  have hrr := abs_graphParametricSecondFundamentalForm_apply_le_of_cartesianRegularResidual_hessian_envelope
    hr hf hresidual ![polarRadial θ, polarRadial θ]
  have hθθ := abs_graphParametricSecondFundamentalForm_apply_le_of_cartesianRegularResidual_hessian_envelope
    hr hf hresidual ![polarAngular r θ, polarAngular r θ]
  have hrθ := abs_graphParametricSecondFundamentalForm_apply_le_of_cartesianRegularResidual_hessian_envelope
    hr hf hresidual ![polarRadial θ, polarAngular r θ]
  have hrr' : |graphParametricSecondFundamentalForm f (polarBase r θ) hf
      ![polarRadial θ, polarRadial θ]| ≤ cartesianRegularSecondFundamentalEnvelope a R C r := by
    simpa [norm_polarRadial] using hrr
  have hθθ' : |graphParametricSecondFundamentalForm f (polarBase r θ) hf
      ![polarAngular r θ, polarAngular r θ]| ≤
        cartesianRegularSecondFundamentalEnvelope a R C r * r * r := by
    simpa [norm_polarAngular r θ hr] using hθθ
  have hrθ' : |graphParametricSecondFundamentalForm f (polarBase r θ) hf
      ![polarRadial θ, polarAngular r θ]| ≤
        cartesianRegularSecondFundamentalEnvelope a R C r * r := by
    simpa [norm_polarRadial, norm_polarAngular r θ hr] using hrθ
  refine ⟨hrr'.trans henvelope, ?_, ?_, ?_⟩
  · calc
      |graphParametricSecondFundamentalForm f (polarBase r θ) hf
          ![polarAngular r θ, polarAngular r θ]| ≤
          cartesianRegularSecondFundamentalEnvelope a R C r * r * r := hθθ'
      _ ≤ (K / r ^ 2) * r * r := by gcongr
      _ = K := by field_simp [ne_of_gt hr]
  · calc
      |graphParametricSecondFundamentalForm f (polarBase r θ) hf
          ![polarRadial θ, polarAngular r θ]| ≤
          cartesianRegularSecondFundamentalEnvelope a R C r * r := hrθ'
      _ ≤ (K / r ^ 2) * r := by gcongr
      _ = K / r := by field_simp [ne_of_gt hr]
  · rw [graphParametricSecondFundamentalForm_apply_swap]
    exact hrθ'.trans <| by
      calc
        cartesianRegularSecondFundamentalEnvelope a R C r * r ≤ (K / r ^ 2) * r := by gcongr
        _ = K / r := by field_simp [ne_of_gt hr]

/-- The literal Cartesian residual itself has the polar angular derivative. -/
theorem hasDerivAt_polarRegularResidual_angular_of_literalCartesianResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b r θ : ℝ} {C : ℝ × ℝ}
    {R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 0 < r)
    (hR : HasFDerivAt (cartesianRegularResidual f a b C) R' (polarBase r θ)) :
    HasDerivAt (fun s : ℝ ↦ polarRegularResidual f a b C r s) (R' (polarAngular r θ)) θ := by
  have hline : HasDerivAt (fun s : ℝ ↦ (r, s)) (0, 1) θ :=
    (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
  have hcart := (hR.comp θ
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp θ
      ((hasFDerivAt_polarCoord_symm (r, θ)).comp θ hline.hasFDerivAt))).hasDerivAt
  change HasDerivAt
    (fun s : ℝ ↦ cartesianRegularResidual f a b C (polarBase r s)) _ θ at hcart
  have hcart' : HasDerivAt
      (fun s : ℝ ↦ cartesianRegularResidual f a b C (polarBase r s))
      (R' (polarAngular r θ)) θ := by
    convert hcart using 1
    simp [polarAngular, ContinuousLinearMap.comp_apply, fderivPolarCoordSymm]
  apply hcart'.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun s ↦
    (cartesianRegularResidual_polarBase f a b C hr).symm

/-- The literal Cartesian residual's operator-norm bound yields the angular polar source bound. -/
theorem abs_deriv_polarRegularResidual_angular_le_of_literalCartesianResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b r θ A : ℝ} {C : ℝ × ℝ}
    {R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 0 < r)
    (hR : HasFDerivAt (cartesianRegularResidual f a b C) R' (polarBase r θ))
    (hRbound : ‖R'‖ ≤ A / r ^ 3) :
    |deriv (fun s : ℝ ↦ polarRegularResidual f a b C r s) θ| ≤ A / r ^ 2 := by
  rw [(hasDerivAt_polarRegularResidual_angular_of_literalCartesianResidual hr hR).deriv]
  have hop := R'.le_opNorm (polarAngular r θ)
  rw [norm_polarAngular r θ hr] at hop
  calc
    |R' (polarAngular r θ)| = ‖R' (polarAngular r θ)‖ := Real.norm_eq_abs _
    _ ≤ ‖R'‖ * r := hop
    _ ≤ (A / r ^ 3) * r := mul_le_mul_of_nonneg_right hRbound (le_of_lt hr)
    _ = A / r ^ 2 := by field_simp [hr.ne']

/-- The literal Cartesian regular-end derivative bound controls the angular derivative of the
full logarithmic residual at the matching cylinder radius.  It remains a supplied exterior-graph
calculation, not a construction of the paper's regular end or its harmonic expansion. -/
theorem abs_deriv_logPolarRegularResidual_angular_le_exp_neg_two_of_literalCartesianResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b A t θ : ℝ} {C : ℝ × ℝ}
    {R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hR : HasFDerivAt (cartesianRegularResidual f a b C) R'
      (polarBase (Real.exp t) θ))
    (hRbound : ‖R'‖ ≤ A / (Real.exp t) ^ 3) :
    |deriv (fun φ : ℝ ↦ logPolarRegularResidual f a b C t φ) θ| ≤
      A * Real.exp (-2 * t) := by
  have hp := hasDerivAt_polarRegularResidual_angular_of_literalCartesianResidual
    (Real.exp_pos t) hR
  apply abs_deriv_logPolarRegularResidual_angular_le_exp_neg_two_of_polar
  · rw [hp.deriv]
    exact hp
  · exact abs_deriv_polarRegularResidual_angular_le_of_literalCartesianResidual
      (Real.exp_pos t) hR hRbound

/-- The supplied Cartesian regular-end derivative bound controls the full coordinate derivative
envelope of the logarithmic residual: both the longitudinal and angular derivatives have the
same `e⁻²ᵗ` rate.  This is still a coordinate envelope on a supplied graph, not the paper's
metric gradient, a conformal end, or a harmonic expansion. -/
theorem abs_deriv_logPolarRegularResidual_coordinateSum_le_two_mul_exp_neg_two_of_literalCartesianResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b A t θ : ℝ} {C : ℝ × ℝ}
    {R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hR : HasFDerivAt (cartesianRegularResidual f a b C) R'
      (polarBase (Real.exp t) θ))
    (hRbound : ‖R'‖ ≤ A / (Real.exp t) ^ 3) :
    |deriv (fun s : ℝ ↦ logPolarRegularResidual f a b C s θ) t| +
        |deriv (fun φ : ℝ ↦ logPolarRegularResidual f a b C t φ) θ| ≤
      (2 * A) * Real.exp (-2 * t) := by
  calc
    |deriv (fun s : ℝ ↦ logPolarRegularResidual f a b C s θ) t| +
        |deriv (fun φ : ℝ ↦ logPolarRegularResidual f a b C t φ) θ| ≤
        A * Real.exp (-2 * t) + A * Real.exp (-2 * t) :=
      add_le_add
        (abs_deriv_logPolarRegularResidual_le_exp_neg_two_of_literalCartesianResidual hR hRbound)
        (abs_deriv_logPolarRegularResidual_angular_le_exp_neg_two_of_literalCartesianResidual
          hR hRbound)
    _ = (2 * A) * Real.exp (-2 * t) := by ring

/-- A Cartesian residual whose polar pullback is the literal full residual gives its angular
derivative by the actual angular polar direction. -/
theorem hasDerivAt_polarRegularResidual_angular_of_cartesian
    {f R : WithLp 2 (ℝ × ℝ) → ℝ} {a b r θ : ℝ} {C : ℝ × ℝ}
    {R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hsource : (fun s : ℝ ↦ polarRegularResidual f a b C r s) = fun s ↦
      R ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, s))))
    (hR : HasFDerivAt R R'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ)))) :
    HasDerivAt (fun s : ℝ ↦ polarRegularResidual f a b C r s) (R' (polarAngular r θ)) θ := by
  have hline : HasDerivAt (fun s : ℝ ↦ (r, s)) (0, 1) θ :=
    (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
  have h := (hR.comp θ
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp θ
      ((hasFDerivAt_polarCoord_symm (r, θ)).comp θ hline.hasFDerivAt))).hasDerivAt
  rw [hsource]
  simpa [polarAngular, Function.comp_def, ContinuousLinearMap.comp_apply,
    fderivPolarCoordSymm] using h

/-- The same Cartesian operator-norm estimate gives the angular source-order `r⁻²` bound. -/
theorem abs_deriv_polarRegularResidual_angular_le_of_cartesian
    {f R : WithLp 2 (ℝ × ℝ) → ℝ} {a b r θ A : ℝ} {C : ℝ × ℝ}
    {R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 0 < r)
    (hsource : (fun s : ℝ ↦ polarRegularResidual f a b C r s) = fun s ↦
      R ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, s))))
    (hR : HasFDerivAt R R'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hRbound : ‖R'‖ ≤ A / r ^ 3) :
    |deriv (fun s : ℝ ↦ polarRegularResidual f a b C r s) θ| ≤ A / r ^ 2 := by
  rw [(hasDerivAt_polarRegularResidual_angular_of_cartesian hsource hR).deriv]
  have hop := R'.le_opNorm (polarAngular r θ)
  rw [norm_polarAngular r θ hr] at hop
  calc
    |R' (polarAngular r θ)| = ‖R' (polarAngular r θ)‖ := Real.norm_eq_abs _
    _ ≤ ‖R'‖ * r := hop
    _ ≤ (A / r ^ 3) * r := mul_le_mul_of_nonneg_right hRbound (le_of_lt hr)
    _ = A / r ^ 2 := by field_simp [hr.ne']

/-- The Cartesian first-derivative remainder estimate in the regular-end hypothesis supplies
the radial graph-metric premise, with the dipole coefficient made explicit. -/
theorem abs_radial_deriv_sub_log_le_of_cartesianRegularResidual
    {f R : WithLp 2 (ℝ × ℝ) → ℝ} {r θ a b A : ℝ} {C : ℝ × ℝ}
    {f' R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 1 ≤ r) (hA : 0 ≤ A)
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hsource : (fun s : ℝ ↦ polarRegularResidual f a b C s θ) = fun s ↦
      R ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (s, θ))))
    (hR : HasFDerivAt R R'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hRbound : ‖R'‖ ≤ A / r ^ 3) :
    |f' (polarRadial θ) - a / r| ≤ (A + |C.1| + |C.2|) / r ^ 2 := by
  apply abs_radial_deriv_sub_log_le_of_polarRegularResidual hr hA hf
  exact abs_deriv_polarRegularResidual_radial_le_of_cartesian hsource hR hRbound

/-- The Cartesian first-derivative remainder estimate also supplies the angular graph-metric
premise, with the same explicit coefficient. -/
theorem abs_angular_deriv_le_of_cartesianRegularResidual
    {f R : WithLp 2 (ℝ × ℝ) → ℝ} {r θ a b A : ℝ} {C : ℝ × ℝ}
    {f' R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 1 ≤ r) (hA : 0 ≤ A)
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hsource : (fun s : ℝ ↦ polarRegularResidual f a b C r s) = fun s ↦
      R ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, s))))
    (hR : HasFDerivAt R R'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hRbound : ‖R'‖ ≤ A / r ^ 3) :
    |f' (polarAngular r θ)| ≤ (A + |C.1| + |C.2|) / r := by
  apply abs_angular_deriv_le_of_polarRegularResidual hr hA hf
  exact abs_deriv_polarRegularResidual_angular_le_of_cartesian (lt_of_lt_of_le zero_lt_one hr)
    hsource hR hRbound

/-- The literal Cartesian regular-end residual and its differentiated source bound directly
supply the radial metric premise; no separate polar pullback equality is retained. -/
theorem abs_radial_deriv_sub_log_le_of_literalCartesianRegularResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ a b A : ℝ} {C : ℝ × ℝ}
    {f' R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 1 ≤ r) (hA : 0 ≤ A)
    (hf : HasFDerivAt f f' (polarBase r θ))
    (hR : HasFDerivAt (cartesianRegularResidual f a b C) R' (polarBase r θ))
    (hRbound : ‖R'‖ ≤ A / r ^ 3) :
    |f' (polarRadial θ) - a / r| ≤ (A + |C.1| + |C.2|) / r ^ 2 := by
  apply abs_radial_deriv_sub_log_le_of_polarRegularResidual hr hA hf
  exact abs_deriv_polarRegularResidual_radial_le_of_literalCartesianResidual
    (lt_of_lt_of_le zero_lt_one hr) hR hRbound

/-- The literal Cartesian regular-end residual and its differentiated source bound directly
supply the angular metric premise. -/
theorem abs_angular_deriv_le_of_literalCartesianRegularResidual
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ a b A : ℝ} {C : ℝ × ℝ}
    {f' R' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 1 ≤ r) (hA : 0 ≤ A)
    (hf : HasFDerivAt f f' (polarBase r θ))
    (hR : HasFDerivAt (cartesianRegularResidual f a b C) R' (polarBase r θ))
    (hRbound : ‖R'‖ ≤ A / r ^ 3) :
    |f' (polarAngular r θ)| ≤ (A + |C.1| + |C.2|) / r := by
  apply abs_angular_deriv_le_of_polarRegularResidual hr hA hf
  exact abs_deriv_polarRegularResidual_angular_le_of_literalCartesianResidual
    (lt_of_lt_of_le zero_lt_one hr) hR hRbound

/-- The `rr` component of the metric induced by a graph in polar coordinates. -/
theorem graphPullbackMetric_polar_rr (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (θ : ℝ) :
    graphPullbackMetric f' (polarRadial θ) (polarRadial θ) =
      1 + (f' (polarRadial θ)) ^ 2 := by
  rw [graphPullbackMetric_apply, inner_polarRadial_self]
  ring

/-- The mixed `rθ` component of the metric induced by a graph in polar coordinates. -/
theorem graphPullbackMetric_polar_rθ (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) =
      f' (polarRadial θ) * f' (polarAngular r θ) := by
  rw [graphPullbackMetric_apply, inner_polarRadial_polarAngular]
  ring

/-- The `θθ` component of the metric induced by a graph in polar coordinates. -/
theorem graphPullbackMetric_polar_θθ (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) =
      r ^ 2 + (f' (polarAngular r θ)) ^ 2 := by
  rw [graphPullbackMetric_apply, inner_polarAngular_self]
  ring

/-- Difference-of-squares estimate used to turn a derivative remainder into a metric remainder. -/
theorem abs_sq_sub_sq_le (x y : ℝ) :
    |x ^ 2 - y ^ 2| ≤ |x - y| * (|x - y| + 2 * |y|) := by
  calc
    |x ^ 2 - y ^ 2| = |(x - y) * (x + y)| := by
      congr 1
      ring
    _ = |x - y| * |x + y| := abs_mul _ _
    _ ≤ |x - y| * (|x - y| + 2 * |y|) :=
      mul_le_mul_of_nonneg_left (by
        calc
          |x + y| = |(x - y) + 2 * y| := by
            congr 1
            ring
          _ ≤ |x - y| + |2 * y| := abs_add_le _ _
          _ = |x - y| + 2 * |y| := by norm_num [abs_mul] )
        (abs_nonneg _)

/-- Quantitative difference-of-squares bound from a supplied absolute remainder. -/
theorem abs_sq_sub_sq_le_of_abs_sub_le {x y e : ℝ} (he : 0 ≤ e) (hxy : |x - y| ≤ e) :
    |x ^ 2 - y ^ 2| ≤ e * (e + 2 * |y|) := by
  calc
    |x ^ 2 - y ^ 2| ≤ |x - y| * (|x - y| + 2 * |y|) := abs_sq_sub_sq_le x y
    _ ≤ e * (e + 2 * |y|) :=
      mul_le_mul hxy (add_le_add_left hxy _) (add_nonneg (abs_nonneg _) (by positivity)) he

/-- Exact radial metric residual around the catenoidal leading derivative `a/r`. -/
theorem graphPullbackMetric_polar_rr_residual
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a r θ : ℝ) :
    graphPullbackMetric f' (polarRadial θ) (polarRadial θ) - (1 + (a / r) ^ 2) =
      (f' (polarRadial θ) - a / r) * (f' (polarRadial θ) + a / r) := by
  rw [graphPullbackMetric_polar_rr]
  ring

/-- A radial derivative remainder yields the corresponding quantitative `rr` metric remainder. -/
theorem abs_graphPullbackMetric_polar_rr_sub_le_of_radial_remainder
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a r θ e : ℝ) (he : 0 ≤ e)
    (hrem : |f' (polarRadial θ) - a / r| ≤ e) :
    |graphPullbackMetric f' (polarRadial θ) (polarRadial θ) - (1 + (a / r) ^ 2)| ≤
      e * (e + 2 * |a / r|) := by
  rw [graphPullbackMetric_polar_rr]
  simpa only [add_sub_add_left_eq_sub] using abs_sq_sub_sq_le_of_abs_sub_le he hrem

/-- The radial metric bound specialized to the `B / r²` remainder in a regular-end expansion. -/
theorem abs_graphPullbackMetric_polar_rr_sub_le_of_radial_remainder_div_sq
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a r θ B : ℝ) (hr : 0 < r) (hB : 0 ≤ B)
    (hrem : |f' (polarRadial θ) - a / r| ≤ B / r ^ 2) :
    |graphPullbackMetric f' (polarRadial θ) (polarRadial θ) - (1 + (a / r) ^ 2)| ≤
      (B / r ^ 2) * (B / r ^ 2 + 2 * |a / r|) := by
  apply abs_graphPullbackMetric_polar_rr_sub_le_of_radial_remainder
  · exact div_nonneg hB (le_of_lt (pow_pos hr _))
  · exact hrem

/-- At radii at least one, the explicit `B / r²` metric remainder has cubic decay. -/
theorem radial_metric_remainder_div_sq_le_div_cu (a B r : ℝ) (hr : 1 ≤ r) :
    (B / r ^ 2) * (B / r ^ 2 + 2 * |a / r|) ≤
      (B ^ 2 + 2 * |a| * B) / r ^ 3 := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rw [abs_div, abs_of_nonneg (le_of_lt hr0)]
  have hpow : r ^ 3 ≤ r ^ 4 := by
    calc
      r ^ 3 = r ^ 3 * 1 := (mul_one _).symm
      _ ≤ r ^ 3 * r := mul_le_mul_of_nonneg_left hr (pow_nonneg (le_of_lt hr0) _)
      _ = r ^ 4 := by ring
  have hBsq : 0 ≤ B ^ 2 := sq_nonneg B
  have hfirst : B ^ 2 / r ^ 4 ≤ B ^ 2 / r ^ 3 := by
    exact div_le_div_of_nonneg_left hBsq (pow_pos hr0 _) hpow
  calc
    (B / r ^ 2) * (B / r ^ 2 + 2 * (|a| / r)) =
        B ^ 2 / r ^ 4 + (2 * |a| * B) / r ^ 3 := by
      field_simp
    _ ≤ B ^ 2 / r ^ 3 + (2 * |a| * B) / r ^ 3 := by
      gcongr
    _ = (B ^ 2 + 2 * |a| * B) / r ^ 3 := by ring

/-- A catenoidal radial derivative remainder `B / r²` gives an explicit cubic metric decay. -/
theorem abs_graphPullbackMetric_polar_rr_sub_le_of_radial_remainder_div_sq_cu
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a r θ B : ℝ) (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hrem : |f' (polarRadial θ) - a / r| ≤ B / r ^ 2) :
    |graphPullbackMetric f' (polarRadial θ) (polarRadial θ) - (1 + (a / r) ^ 2)| ≤
      (B ^ 2 + 2 * |a| * B) / r ^ 3 := by
  calc
    |graphPullbackMetric f' (polarRadial θ) (polarRadial θ) - (1 + (a / r) ^ 2)| ≤
        (B / r ^ 2) * (B / r ^ 2 + 2 * |a / r|) :=
      abs_graphPullbackMetric_polar_rr_sub_le_of_radial_remainder_div_sq f' a r θ B
        (lt_of_lt_of_le zero_lt_one hr) hB hrem
    _ ≤ (B ^ 2 + 2 * |a| * B) / r ^ 3 := radial_metric_remainder_div_sq_le_div_cu a B r hr

/-- Exact angular metric residual; the paper's `O(r⁻²)` follows once `f_φ = O(r⁻¹)` is supplied. -/
theorem graphPullbackMetric_polar_θθ_residual
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) - r ^ 2 =
      (f' (polarAngular r θ)) ^ 2 := by
  rw [graphPullbackMetric_polar_θθ]
  ring

/-- A supplied `B / r` angular derivative remainder gives the paper's quadratic angular metric decay. -/
theorem abs_graphPullbackMetric_polar_θθ_sub_le_of_angular_remainder_div
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ B : ℝ) (hr : 0 < r)
    (hrem : |f' (polarAngular r θ)| ≤ B / r) :
    |graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) - r ^ 2| ≤ B ^ 2 / r ^ 2 := by
  rw [graphPullbackMetric_polar_θθ]
  simp only [add_sub_cancel_left]
  calc
    |(f' (polarAngular r θ)) ^ 2| = |f' (polarAngular r θ)| ^ 2 := by
      rw [abs_pow]
    _ ≤ (B / r) ^ 2 := by nlinarith [abs_nonneg (f' (polarAngular r θ))]
    _ = B ^ 2 / r ^ 2 := by field_simp

/-- A supplied angular derivative remainder bounds the actual angular speed of the local polar
graph chart.  This is a pointwise precursor to a cut-length estimate, not an integral formula for
a geometric end. -/
theorem sqrt_polarGraphPullbackMetric_θθ_le_of_angular_remainder_div
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ B : ℝ)
    (hang : |f' (polarAngular r θ)| ≤ B / r) :
    Real.sqrt (polarGraphPullbackMetric f' (r, θ) (0, 1) (0, 1)) ≤
      Real.sqrt (r ^ 2 + (B / r) ^ 2) := by
  rw [polarGraphPullbackMetric_θθ]
  apply Real.sqrt_le_sqrt
  rw [graphPullbackMetric_polar_θθ]
  have hBdiv : 0 ≤ B / r := le_trans (abs_nonneg _) hang
  have hsq : (f' (polarAngular r θ)) ^ 2 ≤ (B / r) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hBdiv]
    exact hang
  linarith

/-- The interval integral of the actual speed of the fixed-radius angular local-graph
parametrization.  This is only a parametrized local-speed integral, not a paper cut length. -/
noncomputable def polarGraphAngularSpeedIntegral
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 - Real.pi)..Real.pi, ‖deriv (fun u : ℝ ↦ polarGraphMap f (r, u)) θ‖

/-- The corresponding induced-metric speed integral for an explicitly supplied angular field of
derivatives. -/
noncomputable def polarGraphMetricAngularSpeedIntegral
    (f' : ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 - Real.pi)..Real.pi,
    Real.sqrt (polarGraphPullbackMetric (f' θ) (r, θ) (0, 1) (0, 1))

/-- Continuity of a varying derivative field makes its induced angular metric speed continuous. -/
theorem continuous_polarGraphMetricAngularSpeed
    {f' : ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ} (hf' : Continuous f') (r : ℝ) :
    Continuous fun θ ↦
      Real.sqrt (polarGraphPullbackMetric (f' θ) (r, θ) (0, 1) (0, 1)) := by
  simp_rw [polarGraphPullbackMetric_θθ, graphPullbackMetric_polar_θθ]
  fun_prop [polarAngular]

/-- The actual local angular speed integral equals the induced-metric speed integral when the
supplied derivative field differentiates the graph height along that circle.  It does not say
that either integral is the length of a geometric end cut. -/
theorem polarGraphAngularSpeedIntegral_eq_metric
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r : ℝ}
    {f' : ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : ∀ u, HasFDerivAt f (f' u)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, u)))) :
    polarGraphAngularSpeedIntegral f r = polarGraphMetricAngularSpeedIntegral f' r := by
  unfold polarGraphAngularSpeedIntegral polarGraphMetricAngularSpeedIntegral
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  exact norm_deriv_polarGraphMap_angular hf

/-- A uniform supplied angular derivative remainder bounds the induced-metric speed integral of
a local polar graph, provided that displayed speed is interval-integrable. -/
theorem polarGraphMetricAngularSpeedIntegral_le_of_angular_remainder_div
    (f' : ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r B : ℝ)
    (hint : IntervalIntegrable
      (fun θ ↦ Real.sqrt (polarGraphPullbackMetric (f' θ) (r, θ) (0, 1) (0, 1)))
      MeasureTheory.volume (0 - Real.pi) Real.pi)
    (hang : ∀ θ, |f' θ (polarAngular r θ)| ≤ B / r) :
    polarGraphMetricAngularSpeedIntegral f' r ≤
      2 * Real.pi * Real.sqrt (r ^ 2 + (B / r) ^ 2) := by
  unfold polarGraphMetricAngularSpeedIntegral
  calc
    (∫ θ in (0 - Real.pi)..Real.pi,
        Real.sqrt (polarGraphPullbackMetric (f' θ) (r, θ) (0, 1) (0, 1))) ≤
        ∫ _θ in (0 - Real.pi)..Real.pi, Real.sqrt (r ^ 2 + (B / r) ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint
        (continuous_const.intervalIntegrable _ _)
        (fun θ _ ↦ sqrt_polarGraphPullbackMetric_θθ_le_of_angular_remainder_div
          (f' θ) r θ B (hang θ))
    _ = 2 * Real.pi * Real.sqrt (r ^ 2 + (B / r) ^ 2) := by
      rw [intervalIntegral.integral_const]
      ring

/-- Under the same explicit derivative, integrability, and remainder hypotheses, the actual
local angular parametrized-speed integral has the induced-metric upper bound.  This is not a
geometric-cut-length or exhaustion theorem. -/
theorem polarGraphAngularSpeedIntegral_le_of_angular_remainder_div
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r B : ℝ}
    {f' : ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : ∀ u, HasFDerivAt f (f' u)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, u))))
    (hint : IntervalIntegrable
      (fun θ ↦ Real.sqrt (polarGraphPullbackMetric (f' θ) (r, θ) (0, 1) (0, 1)))
      MeasureTheory.volume (0 - Real.pi) Real.pi)
    (hang : ∀ θ, |f' θ (polarAngular r θ)| ≤ B / r) :
    polarGraphAngularSpeedIntegral f r ≤
      2 * Real.pi * Real.sqrt (r ^ 2 + (B / r) ^ 2) := by
  rw [polarGraphAngularSpeedIntegral_eq_metric hf]
  exact polarGraphMetricAngularSpeedIntegral_le_of_angular_remainder_div f' r B hint hang

/-- Continuity of the supplied derivative field discharges the interval-integrability premise in
the local actual-speed estimate.  This remains local graph calculus, not a regular-end cut or an
exhaustion result. -/
theorem polarGraphAngularSpeedIntegral_le_of_continuous_angular_remainder_div
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r B : ℝ}
    {f' : ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : ∀ u, HasFDerivAt f (f' u)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, u))))
    (hf' : Continuous f')
    (hang : ∀ θ, |f' θ (polarAngular r θ)| ≤ B / r) :
    polarGraphAngularSpeedIntegral f r ≤
      2 * Real.pi * Real.sqrt (r ^ 2 + (B / r) ^ 2) := by
  exact polarGraphAngularSpeedIntegral_le_of_angular_remainder_div hf
    ((continuous_polarGraphMetricAngularSpeed hf' r).intervalIntegrable _ _) hang

/-- The interval-integral length candidate of one angular traversal of the local polar graph
chart.  It is not identified with a geometric cut until an actual regular end is constructed. -/
noncomputable def polarGraphCutLengthCandidate
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 - Real.pi)..Real.pi,
    Real.sqrt (polarGraphPullbackMetric f' (r, θ) (0, 1) (0, 1))

theorem continuous_polarAngular (r : ℝ) : Continuous fun θ ↦ polarAngular r θ := by
  unfold polarAngular
  fun_prop

theorem continuous_polarGraphAngularSpeed
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r : ℝ) :
    Continuous fun θ ↦ Real.sqrt (polarGraphPullbackMetric f' (r, θ) (0, 1) (0, 1)) := by
  simp_rw [polarGraphPullbackMetric_θθ, graphPullbackMetric_polar_θθ]
  exact Real.continuous_sqrt.comp
    (continuous_const.add ((f'.continuous.comp (continuous_polarAngular r)).pow 2))

/-- A uniform angular derivative remainder gives a linear-in-radius upper bound for the local
polar graph cut-length candidate.  This is still not the paper's geometric `cutLen` field. -/
theorem polarGraphCutLengthCandidate_le_of_angular_remainder_div
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r B : ℝ)
    (hang : ∀ θ, |f' (polarAngular r θ)| ≤ B / r) :
    polarGraphCutLengthCandidate f' r ≤
      2 * Real.pi * Real.sqrt (r ^ 2 + (B / r) ^ 2) := by
  have hcont := continuous_polarGraphAngularSpeed f' r
  have hbound : ∀ θ ∈ Set.Icc (0 - Real.pi) Real.pi,
      Real.sqrt (polarGraphPullbackMetric f' (r, θ) (0, 1) (0, 1)) ≤
        Real.sqrt (r ^ 2 + (B / r) ^ 2) := fun θ _ ↦
    sqrt_polarGraphPullbackMetric_θθ_le_of_angular_remainder_div f' r θ B (hang θ)
  unfold polarGraphCutLengthCandidate
  calc
    (∫ θ in (0 - Real.pi)..Real.pi,
        Real.sqrt (polarGraphPullbackMetric f' (r, θ) (0, 1) (0, 1))) ≤
        ∫ _θ in (0 - Real.pi)..Real.pi, Real.sqrt (r ^ 2 + (B / r) ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hbound
    _ = 2 * Real.pi * Real.sqrt (r ^ 2 + (B / r) ^ 2) := by
      rw [intervalIntegral.integral_const]
      ring

/-- Supplied inverse-radius radial and angular derivative bounds give quadratic mixed metric decay. -/
theorem abs_graphPullbackMetric_polar_rθ_le_of_derivative_bounds_div
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ A B : ℝ) (hr : 0 < r)
    (hrad : |f' (polarRadial θ)| ≤ A / r)
    (hang : |f' (polarAngular r θ)| ≤ B / r) :
    |graphPullbackMetric f' (polarRadial θ) (polarAngular r θ)| ≤ A * B / r ^ 2 := by
  rw [graphPullbackMetric_polar_rθ, abs_mul]
  have hA : 0 ≤ A / r := le_trans (abs_nonneg _) hrad
  calc
    |f' (polarRadial θ)| * |f' (polarAngular r θ)| ≤ (A / r) * (B / r) :=
      mul_le_mul hrad hang (abs_nonneg _) hA
    _ = A * B / r ^ 2 := by field_simp

/-- The catenoidal radial derivative remainder controls the radial derivative itself at large radius. -/
theorem abs_radial_deriv_le_of_remainder_div_sq
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a r θ B : ℝ) (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hrem : |f' (polarRadial θ) - a / r| ≤ B / r ^ 2) :
    |f' (polarRadial θ)| ≤ (|a| + B) / r := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hrpow : r ≤ r ^ 2 := by
    calc
      r = r * 1 := (mul_one _).symm
      _ ≤ r * r := mul_le_mul_of_nonneg_left hr (le_of_lt hr0)
      _ = r ^ 2 := by ring
  have hBdiv : B / r ^ 2 ≤ B / r := by
    exact div_le_div_of_nonneg_left hB hr0 hrpow
  calc
    |f' (polarRadial θ)| = |(f' (polarRadial θ) - a / r) + a / r| := by
      congr 1
      ring
    _ ≤ |f' (polarRadial θ) - a / r| + |a / r| := abs_add_le _ _
    _ ≤ B / r ^ 2 + |a / r| := add_le_add_left hrem _
    _ ≤ B / r + |a / r| := add_le_add_left hBdiv _
    _ = (|a| + B) / r := by
      rw [abs_div, abs_of_nonneg (le_of_lt hr0)]
      field_simp
      ring

/-- The catenoidal radial and angular derivative remainders give the mixed `rθ` metric decay. -/
theorem abs_graphPullbackMetric_polar_rθ_le_of_remainders_div_sq_div
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a r θ B C : ℝ) (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hrad : |f' (polarRadial θ) - a / r| ≤ B / r ^ 2)
    (hang : |f' (polarAngular r θ)| ≤ C / r) :
    |graphPullbackMetric f' (polarRadial θ) (polarAngular r θ)| ≤ (|a| + B) * C / r ^ 2 := by
  exact abs_graphPullbackMetric_polar_rθ_le_of_derivative_bounds_div f' r θ (|a| + B) C
    (lt_of_lt_of_le zero_lt_one hr)
    (abs_radial_deriv_le_of_remainder_div_sq f' a r θ B hr hB hrad) hang

/-- The differentiated regular-end remainder bounds from the paper give all three displayed
polar graph-metric asymptotics uniformly in the angular variable.  The `Df` field is deliberately
an explicit varying derivative field: this theorem does not construct a graph map, show that it
is the derivative of a global end function, or uniformize the resulting metric conformally. -/
theorem eventually_graphPullbackMetric_polar_asymptotics_of_remainders
    (Df : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a B C : ℝ) (hB : 0 ≤ B)
    (hrad : ∀ᶠ r in Filter.atTop, ∀ θ,
      |Df r θ (polarRadial θ) - a / r| ≤ B / r ^ 2)
    (hang : ∀ᶠ r in Filter.atTop, ∀ θ,
      |Df r θ (polarAngular r θ)| ≤ C / r) :
    ∀ᶠ r in Filter.atTop, 1 ≤ r ∧ ∀ θ,
      |graphPullbackMetric (Df r θ) (polarRadial θ) (polarRadial θ) - (1 + (a / r) ^ 2)| ≤
          (B ^ 2 + 2 * |a| * B) / r ^ 3 ∧
      |graphPullbackMetric (Df r θ) (polarAngular r θ) (polarAngular r θ) - r ^ 2| ≤
          C ^ 2 / r ^ 2 ∧
      |graphPullbackMetric (Df r θ) (polarRadial θ) (polarAngular r θ)| ≤
          (|a| + B) * C / r ^ 2 := by
  filter_upwards [hrad, hang, Filter.eventually_ge_atTop (1 : ℝ)] with r hrad_r hang_r hr
  refine ⟨hr, fun θ ↦ ?_⟩
  exact ⟨abs_graphPullbackMetric_polar_rr_sub_le_of_radial_remainder_div_sq_cu
      (Df r θ) a r θ B hr hB (hrad_r θ),
    abs_graphPullbackMetric_polar_θθ_sub_le_of_angular_remainder_div
      (Df r θ) r θ C (lt_of_lt_of_le zero_lt_one hr) (hang_r θ),
    abs_graphPullbackMetric_polar_rθ_le_of_remainders_div_sq_div
      (Df r θ) a r θ B C hr hB (hrad_r θ) (hang_r θ)⟩

/-- The differentiated bounds on the literal polar logarithmic residual of a graphical end give
the three paper-order graph-metric asymptotics on one angular-uniform tail.  Unlike the preceding
theorem, its hypotheses are stated on the actual polar residual and actual Fréchet derivative.
It still does not construct the exterior graph/end or prove the residual bounds from minimal
surface theory, and it does not produce a conformal chart. -/
theorem eventually_graphPullbackMetric_polar_asymptotics_of_polarLogResidual
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (Df : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a b B C : ℝ) (hB : 0 ≤ B)
    (hDf : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt f (Df r θ)
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hrad : ∀ᶠ r in Filter.atTop, ∀ θ,
      |deriv (fun s : ℝ ↦ polarLogResidual f a b s θ) r| ≤ B / r ^ 2)
    (hang : ∀ᶠ r in Filter.atTop, ∀ θ,
      |deriv (fun s : ℝ ↦ polarLogResidual f a b r s) θ| ≤ C / r) :
    ∀ᶠ r in Filter.atTop, 1 ≤ r ∧ ∀ θ,
      |graphPullbackMetric (Df r θ) (polarRadial θ) (polarRadial θ) - (1 + (a / r) ^ 2)| ≤
          (B ^ 2 + 2 * |a| * B) / r ^ 3 ∧
      |graphPullbackMetric (Df r θ) (polarAngular r θ) (polarAngular r θ) - r ^ 2| ≤
          C ^ 2 / r ^ 2 ∧
      |graphPullbackMetric (Df r θ) (polarRadial θ) (polarAngular r θ)| ≤
          (|a| + B) * C / r ^ 2 := by
  apply eventually_graphPullbackMetric_polar_asymptotics_of_remainders Df a B C hB
  filter_upwards [hDf, hrad, Filter.eventually_gt_atTop (0 : ℝ)] with r hDf_r hrad_r hr
  intro θ
  exact abs_radial_deriv_sub_log_le_of_polarLogResidual
    hr (hDf_r θ) (hrad_r θ)
  filter_upwards [hDf, hang] with r hDf_r hang_r
  intro θ
  exact abs_angular_deriv_le_of_polarLogResidual (hDf_r θ) (hang_r θ)

/-- The differentiated Cartesian regular-end residual hypothesis directly supplies the complete
angular-uniform tail of first-order polar graph-metric asymptotics.  This is a reduction from
the stated graph/residual data only: it does not construct an exterior end or conformal chart. -/
theorem eventually_graphPullbackMetric_polar_asymptotics_of_literalCartesianRegularResidual
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (Df DR : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a b A : ℝ) (C : ℝ × ℝ)
    (hA : 0 ≤ A)
    (hDf : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt f (Df r θ) (polarBase r θ))
    (hDR : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt (cartesianRegularResidual f a b C) (DR r θ) (polarBase r θ))
    (hDRbound : ∀ᶠ r in Filter.atTop, ∀ θ, ‖DR r θ‖ ≤ A / r ^ 3) :
    ∀ᶠ r in Filter.atTop, 1 ≤ r ∧ ∀ θ,
      |graphPullbackMetric (Df r θ) (polarRadial θ) (polarRadial θ) - (1 + (a / r) ^ 2)| ≤
          ((A + |C.1| + |C.2|) ^ 2 + 2 * |a| * (A + |C.1| + |C.2|)) / r ^ 3 ∧
      |graphPullbackMetric (Df r θ) (polarAngular r θ) (polarAngular r θ) - r ^ 2| ≤
          (A + |C.1| + |C.2|) ^ 2 / r ^ 2 ∧
      |graphPullbackMetric (Df r θ) (polarRadial θ) (polarAngular r θ)| ≤
          (|a| + (A + |C.1| + |C.2|)) * (A + |C.1| + |C.2|) / r ^ 2 := by
  apply eventually_graphPullbackMetric_polar_asymptotics_of_remainders Df a
    (A + |C.1| + |C.2|) (A + |C.1| + |C.2|)
  · positivity
  · filter_upwards [hDf, hDR, hDRbound, Filter.eventually_ge_atTop (1 : ℝ)] with
      r hDf_r hDR_r hDRbound_r hr
    intro θ
    exact abs_radial_deriv_sub_log_le_of_literalCartesianRegularResidual hr hA
      (hDf_r θ) (hDR_r θ) (hDRbound_r θ)
  · filter_upwards [hDf, hDR, hDRbound, Filter.eventually_ge_atTop (1 : ℝ)] with
      r hDf_r hDR_r hDRbound_r hr
    intro θ
    exact abs_angular_deriv_le_of_literalCartesianRegularResidual hr hA
      (hDf_r θ) (hDR_r θ) (hDRbound_r θ)

/-- On an eventual tail, a continuous actual graph derivative and the literal angular
logarithmic-residual bound control the actual local polar graph speed integral.  This is a
parametrized local-graph statement, not an identification with a closed paper end cut or with
`ExhaustionSetup.cutLen`. -/
theorem eventually_polarGraphAngularSpeedIntegral_le_of_polarLogResidual
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (Df : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a b C : ℝ)
    (hDf : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt f (Df r θ)
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hcont : ∀ᶠ r in Filter.atTop, Continuous (Df r))
    (hang : ∀ᶠ r in Filter.atTop, ∀ θ,
      |deriv (fun s : ℝ ↦ polarLogResidual f a b r s) θ| ≤ C / r) :
    ∀ᶠ r in Filter.atTop,
      polarGraphAngularSpeedIntegral f r ≤ 2 * Real.pi * Real.sqrt (r ^ 2 + (C / r) ^ 2) := by
  filter_upwards [hDf, hcont, hang] with r hDf_r hcont_r hang_r
  apply polarGraphAngularSpeedIntegral_le_of_continuous_angular_remainder_div
  · exact hDf_r
  · exact hcont_r
  · intro θ
    exact abs_angular_deriv_le_of_polarLogResidual (hDf_r θ) (hang_r θ)

/-- The explicit local-speed bound from an inverse-radius angular remainder is linear in the
radius on `r ≥ 1`.  This is the numerical shape needed for an end-cut estimate, but it neither
identifies the local polar traversal with a geometric cut nor constructs `ExhaustionSetup.cutLen`.
-/
theorem sqrt_polar_speed_bound_le_linear (C r : ℝ) (hr : 1 ≤ r) :
    Real.sqrt (r ^ 2 + (C / r) ^ 2) ≤ r * Real.sqrt (1 + C ^ 2) := by
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr2pos : 0 < r ^ 2 := pow_pos hrpos _
  have hr4 : 1 ≤ r ^ 4 := one_le_pow₀ hr
  have hdiv : (C / r) ^ 2 ≤ C ^ 2 * r ^ 2 := by
    rw [div_pow]
    apply (div_le_iff₀ hr2pos).2
    calc
      C ^ 2 ≤ C ^ 2 * r ^ 4 := by
        simpa using mul_le_mul_of_nonneg_left hr4 (sq_nonneg C)
      _ = (C ^ 2 * r ^ 2) * r ^ 2 := by ring
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg hr0 (Real.sqrt_nonneg _), ?_⟩
  calc
    r ^ 2 + (C / r) ^ 2 ≤ r ^ 2 + C ^ 2 * r ^ 2 := by linarith
    _ = (r * Real.sqrt (1 + C ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring

/-- A source-shaped angular residual gives an eventual linear-radius bound for the actual local
polar graph speed integral.  This has the same *numerical form* as a cut-length hypothesis, but
does not prove a geometric cut-length statement or any part of `ExhaustionSetup.decay`.
-/
theorem eventually_polarGraphAngularSpeedIntegral_le_linear_of_polarLogResidual
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (Df : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a b C : ℝ)
    (hDf : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt f (Df r θ)
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hcont : ∀ᶠ r in Filter.atTop, Continuous (Df r))
    (hang : ∀ᶠ r in Filter.atTop, ∀ θ,
      |deriv (fun s : ℝ ↦ polarLogResidual f a b r s) θ| ≤ C / r) :
    ∀ᶠ r in Filter.atTop,
      polarGraphAngularSpeedIntegral f r ≤ (2 * Real.pi * Real.sqrt (1 + C ^ 2)) * r := by
  filter_upwards [eventually_polarGraphAngularSpeedIntegral_le_of_polarLogResidual
    f Df a b C hDf hcont hang, Filter.eventually_ge_atTop 1] with r hspeed hr
  calc
    polarGraphAngularSpeedIntegral f r ≤ 2 * Real.pi * Real.sqrt (r ^ 2 + (C / r) ^ 2) := hspeed
    _ ≤ 2 * Real.pi * (r * Real.sqrt (1 + C ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (sqrt_polar_speed_bound_le_linear C r hr) (by positivity)
    _ = (2 * Real.pi * Real.sqrt (1 + C ^ 2)) * r := by ring

/-- The local graph polar-speed estimate has the explicit eventual-constant form used by an
exhaustion length bound.  The function here is still the parametrized graph traversal integral:
no identification with a closed geometric end cut or with `ExhaustionSetup.cutLen` is made. -/
theorem exists_polarGraphAngularSpeedIntegral_le_linear_of_polarLogResidual
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (Df : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a b C : ℝ)
    (hDf : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt f (Df r θ)
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hcont : ∀ᶠ r in Filter.atTop, Continuous (Df r))
    (hang : ∀ᶠ r in Filter.atTop, ∀ θ,
      |deriv (fun s : ℝ ↦ polarLogResidual f a b r s) θ| ≤ C / r) :
    ∃ K R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      polarGraphAngularSpeedIntegral f r ≤ K * r := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    (eventually_polarGraphAngularSpeedIntegral_le_linear_of_polarLogResidual
      f Df a b C hDf hcont hang)
  refine ⟨2 * Real.pi * Real.sqrt (1 + C ^ 2), max 1 T, le_max_left _ _, ?_⟩
  intro r hr
  exact hT r (le_trans (le_max_right _ _) hr)

/-- The literal Cartesian `O(|X|⁻³)` derivative remainder in the regular-end graph expansion
directly gives the linear tail bound for the actual parametrized polar graph speed.  Thus this
local speed estimate no longer needs a separately postulated angular polar-residual bound.
It is still only the length of a parametrized graph traversal: no actual paper end, geometric
cut length, conformal coordinate, field-5 map, or `ExhaustionSetup.decay` is constructed. -/
theorem exists_polarGraphAngularSpeedIntegral_le_linear_of_literalCartesianRegularResidual
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (Df DR : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a b A : ℝ) (C : ℝ × ℝ)
    (hA : 0 ≤ A)
    (hDf : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt f (Df r θ) (polarBase r θ))
    (hcont : ∀ᶠ r in Filter.atTop, Continuous (Df r))
    (hDR : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt (cartesianRegularResidual f a b C) (DR r θ) (polarBase r θ))
    (hDRbound : ∀ᶠ r in Filter.atTop, ∀ θ, ‖DR r θ‖ ≤ A / r ^ 3) :
    ∃ K R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      polarGraphAngularSpeedIntegral f r ≤ K * r := by
  apply exists_polarGraphAngularSpeedIntegral_le_linear_of_polarLogResidual f Df a b
    (A + |C.1| + |C.2|)
  · simpa only [polarBase] using hDf
  · exact hcont
  · filter_upwards [hDf, hDR, hDRbound, Filter.eventually_ge_atTop (1 : ℝ)] with
      r hDf_r hDR_r hDRbound_r hr
    intro θ
    rw [(hasDerivAt_polarLogResidual_angular (hDf_r θ)).deriv]
    exact abs_angular_deriv_le_of_literalCartesianRegularResidual hr hA
      (hDf_r θ) (hDR_r θ) (hDRbound_r θ)

/-- The induced local polar graph metric-speed integral itself has the finite-radius linear bound
under the supplied angular residual.  It is an interval integral in a parametrized graph chart,
not yet the length of a closed cross-section of the paper's end. -/
theorem exists_polarGraphMetricAngularSpeedIntegral_le_linear_of_polarLogResidual
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (Df : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a b C : ℝ)
    (hDf : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt f (Df r θ)
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hcont : ∀ᶠ r in Filter.atTop, Continuous (Df r))
    (hang : ∀ᶠ r in Filter.atTop, ∀ θ,
      |deriv (fun s : ℝ ↦ polarLogResidual f a b r s) θ| ≤ C / r) :
    ∃ K R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      polarGraphMetricAngularSpeedIntegral (Df r) r ≤ K * r := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    (hDf.and (hcont.and (hang.and (Filter.eventually_ge_atTop (1 : ℝ)))))
  refine ⟨2 * Real.pi * Real.sqrt (1 + C ^ 2), max 1 T, le_max_left _ _, ?_⟩
  intro r hr
  obtain ⟨hDf_r, hcont_r, hang_r, hrone⟩ := hT r (le_trans (le_max_right _ _) hr)
  have hangular : ∀ θ, |Df r θ (polarAngular r θ)| ≤ C / r := fun θ ↦
    abs_angular_deriv_le_of_polarLogResidual (hDf_r θ) (hang_r θ)
  calc
    polarGraphMetricAngularSpeedIntegral (Df r) r ≤
        2 * Real.pi * Real.sqrt (r ^ 2 + (C / r) ^ 2) :=
      polarGraphMetricAngularSpeedIntegral_le_of_angular_remainder_div (Df r) r C
        ((continuous_polarGraphMetricAngularSpeed hcont_r r).intervalIntegrable _ _) hangular
    _ ≤ 2 * Real.pi * (r * Real.sqrt (1 + C ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (sqrt_polar_speed_bound_le_linear C r hrone) (by positivity)
    _ = (2 * Real.pi * Real.sqrt (1 + C ^ 2)) * r := by ring

/-- The polar graph-metric determinant has an exact positive decomposition: the mixed term
cancels, leaving the radial Euclidean factor and the two squared graph derivatives.  This is an
algebraic precursor to, but not a proof of, the paper's volume-form asymptotic. -/
theorem graphPullbackMetric_polar_det
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
        graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
      graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2 =
        r ^ 2 * (1 + (f' (polarRadial θ)) ^ 2) + (f' (polarAngular r θ)) ^ 2 := by
  rw [graphPullbackMetric_polar_rr, graphPullbackMetric_polar_θθ,
    graphPullbackMetric_polar_rθ]
  ring

/-- The determinant of the actual polar graph metric, named only to state the inverse-coefficient
calculation below. It is a pointwise metric quantity, not an induced measure density or a
Laplace--Beltrami operator. -/
def polarGraphMetricDet (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) : ℝ :=
  graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
      graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
    graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2

/- The actual polar graph-metric determinant scales by `r²` relative to the Cartesian
orthonormal basis.  This is an exact finite-dimensional coordinate identity, not an induced
area formula or an intrinsic curvature statement. -/
theorem polarGraphMetricDet_eq_sq_mul_cartesianDet
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    polarGraphMetricDet f' r θ =
      r ^ 2 * (graphPullbackMetric f' (polarCoordinateOrthonormalBasis 0)
          (polarCoordinateOrthonormalBasis 0) *
    graphPullbackMetric f' (polarCoordinateOrthonormalBasis 1)
          (polarCoordinateOrthonormalBasis 1) -
        graphPullbackMetric f' (polarCoordinateOrthonormalBasis 0)
          (polarCoordinateOrthonormalBasis 1) ^ 2) := by
  have hrad : f' (polarRadial θ) =
      Real.cos θ * f' (polarCoordinateOrthonormalBasis 0) +
        Real.sin θ * f' (polarCoordinateOrthonormalBasis 1) := by
    rw [polarRadial_eq_cos_smul_basis_add_sin_smul_basis]
    simp
  have hang : f' (polarAngular r θ) =
      r * (-Real.sin θ * f' (polarCoordinateOrthonormalBasis 0) +
        Real.cos θ * f' (polarCoordinateOrthonormalBasis 1)) := by
    rw [polarAngular_eq_neg_r_sin_smul_basis_add_r_cos_smul_basis]
    simp
    ring
  rw [polarGraphMetricDet, graphPullbackMetric_polar_det, hrad, hang]
  rw [graphPullbackMetric_cartesian_det]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  calc
    _ = r ^ 2 * (1 + (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
        ((f' (polarCoordinateOrthonormalBasis 0)) ^ 2 +
          (f' (polarCoordinateOrthonormalBasis 1)) ^ 2)) := by ring
    _ = _ := by rw [htrig]; ring

/-- The square of the norm determinant of the genuine `L²`-source polar graph differential is
exactly the determinant of its already-proved polar pullback metric.  This is a pointwise linear
calculation only: it does not turn the coordinate density into an induced area measure or assert
a nonlinear area formula for the graph. -/
theorem polarGraphDifferentialL2_normDet_sq
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    ↑((polarGraphDifferentialL2 f' (r, θ)).toLinearMap.normDet ^ 2) =
      polarGraphMetricDet f' r θ := by
  calc
    ↑((polarGraphDifferentialL2 f' (r, θ)).toLinearMap.normDet ^ 2) =
        (Matrix.gram ℝ (polarGraphDifferentialL2 f' (r, θ) <|
          polarCoordinateOrthonormalBasis ·)).det := by
      simpa using LinearMap.normDet_sq_eq_det_gram
        (polarGraphDifferentialL2 f' (r, θ)).toLinearMap polarCoordinateOrthonormalBasis
    _ = polarGraphMetricDet f' r θ := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.gram, Matrix.of_apply]
      rw [polarCoordinateOrthonormalBasis_zero, polarCoordinateOrthonormalBasis_one]
      simp only [polarGraphDifferentialL2_apply_toLp]
      rw [polarGraphDifferential_apply_fst, polarGraphDifferential_apply_snd]
      rw [polarGraphMetricDet]
      simp only [graphPullbackMetric]
      rw [real_inner_comm (graphDifferential f' (polarAngular r θ))
        (graphDifferential f' (polarRadial θ))]
      ring

/-- A globally `C¹` graph height gives a continuous actual polar metric determinant.  This is
only a pointwise coordinate metric quantity, not yet an induced area measure. -/
theorem continuous_polarGraphMetricDet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × ℝ ↦
      polarGraphMetricDet (fderiv ℝ f (polarBase p.1 p.2)) p.1 p.2) := by
  have hderiv : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ f (polarBase p.1 p.2)) :=
    (hf.continuous_fderiv (by norm_num)).comp continuous_uncurried_polarBase
  have hrad := hderiv.clm_apply continuous_uncurried_polarRadial
  have hang := hderiv.clm_apply continuous_uncurried_polarAngular
  have hformula : Continuous (fun p : ℝ × ℝ ↦
      p.1 ^ 2 * (1 + (fderiv ℝ f (polarBase p.1 p.2) (polarRadial p.2)) ^ 2) +
        (fderiv ℝ f (polarBase p.1 p.2) (polarAngular p.1 p.2)) ^ 2) :=
    ((continuous_fst.pow 2).mul
      ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ (1 : ℝ)).add (hrad.pow 2))).add
        (hang.pow 2)
  refine hformula.congr ?_
  intro p
  symm
  exact graphPullbackMetric_polar_det (fderiv ℝ f (polarBase p.1 p.2)) p.1 p.2

/-- The actual polar graph-metric determinant respects the same angular quotient as the graph
chart.  This is still a pointwise metric identity, not an induced measure statement. -/
theorem polarGraphMetricDet_add_two_pi
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ) :
    polarGraphMetricDet (fderiv ℝ f (polarBase r (θ + 2 * Real.pi))) r
      (θ + 2 * Real.pi) =
      polarGraphMetricDet (fderiv ℝ f (polarBase r θ)) r θ := by
  rw [polarBase_add_two_pi]
  simp only [polarGraphMetricDet, polarRadial_add_two_pi, polarAngular_add_two_pi]

/-- The exact determinant decomposition gives a nondegenerate polar graph metric away from the
polar origin.  This is only a pointwise lower bound, not the measure-theoretic volume comparison
required by the weighted Sobolev construction. -/
theorem sq_le_graphPullbackMetric_polar_det
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    r ^ 2 ≤ graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
        graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
      graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2 := by
  rw [graphPullbackMetric_polar_det]
  nlinarith [sq_nonneg (f' (polarRadial θ)), sq_nonneg (f' (polarAngular r θ))]

/-- Away from the polar origin the named polar graph-metric determinant is strictly positive.
This is the nondegeneracy needed for the literal inverse-metric coefficients; it does not
construct an area measure, a chart on the paper end, or a differential operator. -/
theorem polarGraphMetricDet_pos
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    0 < polarGraphMetricDet f' r θ := by
  change 0 < graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
      graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
    graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2
  exact lt_of_lt_of_le (sq_pos_of_pos hr) (sq_le_graphPullbackMetric_polar_det f' r θ)

/-- The displayed coefficients are the literal inverse of the actual two-by-two polar graph
metric away from the origin. This is an exact pointwise matrix calculation required before a
coordinate Laplace--Beltrami formula can be derived; it does not yet derive that formula, prove
conformality, or transfer harmonicity. -/
theorem polarGraphPullbackMetric_inverse_coefficients
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
        (graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) /
          polarGraphMetricDet f' r θ) +
      graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) *
        (-graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) /
          polarGraphMetricDet f' r θ) = 1 ∧
    graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
        (-graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) /
          polarGraphMetricDet f' r θ) +
      graphPullbackMetric f' (polarRadial θ) (polarRadial θ) /
        polarGraphMetricDet f' r θ *
        graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) = 0 ∧
    graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) *
        (graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) /
          polarGraphMetricDet f' r θ) +
      graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) *
        (-graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) /
          polarGraphMetricDet f' r θ) = 0 ∧
    graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) *
        (-graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) /
          polarGraphMetricDet f' r θ) +
      graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) *
        (graphPullbackMetric f' (polarRadial θ) (polarRadial θ) /
          polarGraphMetricDet f' r θ) = 1 := by
  have hdet : polarGraphMetricDet f' r θ ≠ 0 := ne_of_gt (polarGraphMetricDet_pos f' hr θ)
  have hdet' : graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
      graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
    graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2 ≠ 0 := by
    simpa [polarGraphMetricDet] using hdet
  constructor
  · rw [polarGraphMetricDet]
    field_simp [hdet']
    ring
  constructor
  · rw [polarGraphMetricDet]
    field_simp [hdet']
    ring
  constructor
  · rw [polarGraphMetricDet]
    field_simp [hdet']
    ring
  · rw [polarGraphMetricDet]
    field_simp [hdet']
    ring

/-- The differentiated regular-end bounds give an explicit upper estimate for the polar graph
metric determinant.  Together with the lower bound this is a pointwise comparison precursor for
the polar volume density, but does not yet define or compare an induced measure. -/
theorem graphPullbackMetric_polar_det_le_of_remainders_div_sq_div
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a r θ B C : ℝ) (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hrad : |f' (polarRadial θ) - a / r| ≤ B / r ^ 2)
    (hang : |f' (polarAngular r θ)| ≤ C / r) :
    graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
        graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
      graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2 ≤
        r ^ 2 * (1 + ((|a| + B) / r) ^ 2) + (C / r) ^ 2 := by
  have hrad' := abs_radial_deriv_le_of_remainder_div_sq f' a r θ B hr hB hrad
  have hrad_nonneg : 0 ≤ (|a| + B) / r := le_trans (abs_nonneg _) hrad'
  have hrad_sq : (f' (polarRadial θ)) ^ 2 ≤ ((|a| + B) / r) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_nonneg hrad_nonneg] using hrad'
  have hang_nonneg : 0 ≤ C / r := le_trans (abs_nonneg _) hang
  have hang_sq : (f' (polarAngular r θ)) ^ 2 ≤ (C / r) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_nonneg hang_nonneg] using hang
  rw [graphPullbackMetric_polar_det]
  gcongr

/-- Normalized form of the determinant estimate.  The last term is explicitly order `r⁻⁴`;
turning this pointwise statement into a volume-density asymptotic still requires a genuine
graph/end chart and induced-measure construction. -/
theorem graphPullbackMetric_polar_det_div_sq_le_of_remainders_div_sq_div
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a r θ B C : ℝ) (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hrad : |f' (polarRadial θ) - a / r| ≤ B / r ^ 2)
    (hang : |f' (polarAngular r θ)| ≤ C / r) :
    (graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
        graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
      graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2) / r ^ 2 ≤
        1 + ((|a| + B) / r) ^ 2 + (C / r) ^ 2 / r ^ 2 := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h := graphPullbackMetric_polar_det_le_of_remainders_div_sq_div f' a r θ B C hr hB hrad hang
  calc
    _ ≤ (r ^ 2 * (1 + ((|a| + B) / r) ^ 2) + (C / r) ^ 2) / r ^ 2 :=
      div_le_div_of_nonneg_right h (le_of_lt (sq_pos_of_pos hr0))
    _ = 1 + ((|a| + B) / r) ^ 2 + (C / r) ^ 2 / r ^ 2 := by
      field_simp

/-- Literal regular-end residual bounds also control the normalized determinant of the actual
graph pullback metric.  This is the pointwise area-density precursor to a polar measure
comparison; no induced measure or change-of-variables theorem is asserted here. -/
theorem eventually_graphPullbackMetric_polar_det_div_sq_le_of_polarLogResidual
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (Df : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a b B C : ℝ) (hB : 0 ≤ B)
    (hDf : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt f (Df r θ)
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))))
    (hrad : ∀ᶠ r in Filter.atTop, ∀ θ,
      |deriv (fun s : ℝ ↦ polarLogResidual f a b s θ) r| ≤ B / r ^ 2)
    (hang : ∀ᶠ r in Filter.atTop, ∀ θ,
      |deriv (fun s : ℝ ↦ polarLogResidual f a b r s) θ| ≤ C / r) :
    ∀ᶠ r in Filter.atTop, 1 ≤ r ∧ ∀ θ,
      (graphPullbackMetric (Df r θ) (polarRadial θ) (polarRadial θ) *
          graphPullbackMetric (Df r θ) (polarAngular r θ) (polarAngular r θ) -
        graphPullbackMetric (Df r θ) (polarRadial θ) (polarAngular r θ) ^ 2) / r ^ 2 ≤
        1 + ((|a| + B) / r) ^ 2 + (C / r) ^ 2 / r ^ 2 := by
  filter_upwards [hDf, hrad, hang, Filter.eventually_ge_atTop (1 : ℝ)]
    with r hDf_r hrad_r hang_r hr
  refine ⟨hr, fun θ ↦ ?_⟩
  exact graphPullbackMetric_polar_det_div_sq_le_of_remainders_div_sq_div
    (Df r θ) a r θ B C hr hB
    (abs_radial_deriv_sub_log_le_of_polarLogResidual
      (lt_of_lt_of_le zero_lt_one hr) (hDf_r θ) (hrad_r θ))
    (abs_angular_deriv_le_of_polarLogResidual (hDf_r θ) (hang_r θ))

/-- The literal Cartesian regular-end residual derivative bound also controls the normalized
determinant of the polar graph metric on one angular-uniform tail.  This remains a pointwise
area-density precursor: it constructs neither an induced measure nor a conformal chart. -/
theorem eventually_graphPullbackMetric_polar_det_div_sq_le_of_literalCartesianRegularResidual
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (Df DR : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a b A : ℝ) (C : ℝ × ℝ)
    (hA : 0 ≤ A)
    (hDf : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt f (Df r θ) (polarBase r θ))
    (hDR : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt (cartesianRegularResidual f a b C) (DR r θ) (polarBase r θ))
    (hDRbound : ∀ᶠ r in Filter.atTop, ∀ θ, ‖DR r θ‖ ≤ A / r ^ 3) :
    ∀ᶠ r in Filter.atTop, 1 ≤ r ∧ ∀ θ,
      (graphPullbackMetric (Df r θ) (polarRadial θ) (polarRadial θ) *
          graphPullbackMetric (Df r θ) (polarAngular r θ) (polarAngular r θ) -
        graphPullbackMetric (Df r θ) (polarRadial θ) (polarAngular r θ) ^ 2) / r ^ 2 ≤
        1 + ((|a| + (A + |C.1| + |C.2|)) / r) ^ 2 +
          ((A + |C.1| + |C.2|) / r) ^ 2 / r ^ 2 := by
  filter_upwards [hDf, hDR, hDRbound, Filter.eventually_ge_atTop (1 : ℝ)] with
      r hDf_r hDR_r hDRbound_r hr
  refine ⟨hr, fun θ ↦ ?_⟩
  exact graphPullbackMetric_polar_det_div_sq_le_of_remainders_div_sq_div
    (Df r θ) a r θ (A + |C.1| + |C.2|) (A + |C.1| + |C.2|) hr (by positivity)
    (abs_radial_deriv_sub_log_le_of_literalCartesianRegularResidual hr hA
      (hDf_r θ) (hDR_r θ) (hDRbound_r θ))
    (abs_angular_deriv_le_of_literalCartesianRegularResidual hr hA
      (hDf_r θ) (hDR_r θ) (hDRbound_r θ))

/-- The polar graph area-density candidate is at least the Euclidean polar density.  This follows
from the exact determinant identity and is a pointwise statement only: no induced area measure is
constructed here. -/
theorem le_sqrt_graphPullbackMetric_polar_det
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) (hr : 0 ≤ r) :
    r ≤ Real.sqrt (graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
        graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
      graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2) := by
  have hsq : r = Real.sqrt (r ^ 2) := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hr]
  calc
    r = Real.sqrt (r ^ 2) := hsq
    _ ≤ Real.sqrt (graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
        graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
      graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2) :=
      Real.sqrt_le_sqrt (sq_le_graphPullbackMetric_polar_det f' r θ)

/-- The determinant of the actual parametrized second-fundamental coefficients in the polar
directions.  This is an exact coordinate determinant formed from the proved graph `C²` data; it
is not yet identified with an intrinsic Gauss curvature. -/
def polarGraphSecondFundamentalDet (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ)
    (hf : ContDiffAt ℝ 2 f (polarBase r θ)) : ℝ :=
  graphParametricSecondFundamentalForm f (polarBase r θ) hf
      ![polarRadial θ, polarRadial θ] *
    graphParametricSecondFundamentalForm f (polarBase r θ) hf
      ![polarAngular r θ, polarAngular r θ] -
    graphParametricSecondFundamentalForm f (polarBase r θ) hf
      ![polarRadial θ, polarAngular r θ] *
    graphParametricSecondFundamentalForm f (polarBase r θ) hf
      ![polarAngular r θ, polarRadial θ]

/-- The polar coefficient determinant scales by `r²` relative to the same parametrized
coefficient in the Cartesian orthonormal basis.  This is a change-of-basis identity for the
explicit bilinear coefficient, not a nonlinear area formula or an intrinsic curvature theorem. -/
theorem polarGraphSecondFundamentalDet_eq_sq_mul_cartesianDet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ : ℝ} {hf : ContDiffAt ℝ 2 f (polarBase r θ)} :
    polarGraphSecondFundamentalDet f r θ hf =
      r ^ 2 * (graphParametricSecondFundamentalForm f (polarBase r θ) hf
          ![polarCoordinateOrthonormalBasis 0, polarCoordinateOrthonormalBasis 0] *
        graphParametricSecondFundamentalForm f (polarBase r θ) hf
          ![polarCoordinateOrthonormalBasis 1, polarCoordinateOrthonormalBasis 1] -
        graphParametricSecondFundamentalForm f (polarBase r θ) hf
          ![polarCoordinateOrthonormalBasis 0, polarCoordinateOrthonormalBasis 1] *
    graphParametricSecondFundamentalForm f (polarBase r θ) hf
          ![polarCoordinateOrthonormalBasis 1, polarCoordinateOrthonormalBasis 0]) := by
  rw [polarGraphSecondFundamentalDet,
    polarRadial_eq_cos_smul_basis_add_sin_smul_basis,
    polarAngular_eq_neg_r_sin_smul_basis_add_r_cos_smul_basis]
  let B := graphParametricSecondFundamentalForm f (polarBase r θ) hf
  have hbilin (u v x y : WithLp 2 (ℝ × ℝ)) :
      B ![u + v, x + y] =
        B ![u, x] + B ![u, y] + B ![v, x] + B ![v, y] := by
    have h0 : ![u + v, x + y] = Function.update ![u, x + y] 0 (u + v) := by
      ext i
      fin_cases i <;> rfl
    have h1 : ![u, x + y] = Function.update ![u, x] 1 (x + y) := by
      ext i
      fin_cases i <;> rfl
    have h2 : ![v, x + y] = Function.update ![v, x] 1 (x + y) := by
      ext i
      fin_cases i <;> rfl
    have hu : Function.update ![u, x + y] 0 u = ![u, x + y] := by
      ext i
      fin_cases i <;> simp
    have hv : Function.update ![u, x + y] 0 v = ![v, x + y] := by
      ext i
      fin_cases i <;> simp
    have hupdate (z q q' : WithLp 2 (ℝ × ℝ)) :
        Function.update ![z, q] 1 q' = ![z, q'] := by
      ext i
      fin_cases i <;> simp
    rw [h0, B.map_update_add, hu, hv, h1, B.map_update_add,
      hupdate, hupdate, h2, B.map_update_add, hupdate, hupdate]
    ring
  have hsmul_left (c : ℝ) (u v : WithLp 2 (ℝ × ℝ)) :
      B ![c • u, v] = c * B ![u, v] := by
    have h0 : ![c • u, v] = Function.update ![0, v] 0 (c • u) := by
      ext i
      fin_cases i <;> rfl
    have hcu : Function.update ![0, v] 0 (c • u) = ![c • u, v] := by
      ext i
      fin_cases i <;> simp
    have hu : Function.update ![0, v] 0 u = ![u, v] := by
      ext i
      fin_cases i <;> simp
    rw [h0, B.map_update_smul, hu]
    simp [smul_eq_mul]
  have hsmul_right (c : ℝ) (u v : WithLp 2 (ℝ × ℝ)) :
      B ![u, c • v] = c * B ![u, v] := by
    have h0 : ![u, c • v] = Function.update ![u, 0] 1 (c • v) := by
      ext i
      fin_cases i <;> rfl
    have hcv : Function.update ![u, 0] 1 (c • v) = ![u, c • v] := by
      ext i
      fin_cases i <;> simp
    have hv : Function.update ![u, 0] 1 v = ![u, v] := by
      ext i
      fin_cases i <;> simp
    rw [h0, B.map_update_smul, hv]
    simp [smul_eq_mul]
  change B _ * B _ - B _ * B _ = _
  simp only [hbilin, hsmul_left, hsmul_right, neg_smul, smul_smul]
  calc
    _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 *
        (B ![polarCoordinateOrthonormalBasis 0, polarCoordinateOrthonormalBasis 0] *
          B ![polarCoordinateOrthonormalBasis 1, polarCoordinateOrthonormalBasis 1] -
        B ![polarCoordinateOrthonormalBasis 0, polarCoordinateOrthonormalBasis 1] *
          B ![polarCoordinateOrthonormalBasis 1, polarCoordinateOrthonormalBasis 0]) := by
      ring
    _ = _ := by
      have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [htrig]
      ring

/-- A globally `C²` height gives a continuous determinant of the actual polar parametrized
second-normal coefficients.  It remains a coordinate determinant, not an intrinsic Gauss
curvature function. -/
theorem continuous_polarGraphSecondFundamentalDet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : ℝ × ℝ ↦ polarGraphSecondFundamentalDet f p.1 p.2 (hf.contDiffAt)) := by
  have hrr := continuous_polar_graphParametricSecondFundamentalForm_apply hf
    continuous_uncurried_polarRadial continuous_uncurried_polarRadial
  have hθθ := continuous_polar_graphParametricSecondFundamentalForm_apply hf
    continuous_uncurried_polarAngular continuous_uncurried_polarAngular
  have hrθ := continuous_polar_graphParametricSecondFundamentalForm_apply hf
    continuous_uncurried_polarRadial continuous_uncurried_polarAngular
  have hθr := continuous_polar_graphParametricSecondFundamentalForm_apply hf
    continuous_uncurried_polarAngular continuous_uncurried_polarRadial
  refine (hrr.mul hθθ).sub (hrθ.mul hθr) |>.congr ?_
  intro p
  rfl

/-- The actual determinant of polar second-normal coefficients respects the angular quotient
for every globally `C²` graph height.  It is still only a coordinate determinant. -/
theorem polarGraphSecondFundamentalDet_add_two_pi
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (r θ : ℝ) :
    polarGraphSecondFundamentalDet f r (θ + 2 * Real.pi) (hf.contDiffAt) =
      polarGraphSecondFundamentalDet f r θ (hf.contDiffAt) := by
  rw [polarGraphSecondFundamentalDet, polarBase_add_two_pi]
  simp only [polarRadial_add_two_pi, polarAngular_add_two_pi]
  rfl

/-- The absolute polar-coordinate curvature-density candidate built from the actual normal
coefficient determinant and actual graph metric determinant.  It is only the exact coordinate
expression which a future intrinsic curvature-and-area theorem must match. -/
def polarGraphAbsSecondFundamentalDensityCandidate
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ) (hf : ContDiffAt ℝ 2 f (polarBase r θ)) : ℝ :=
  |polarGraphSecondFundamentalDet f r θ hf| /
    Real.sqrt (polarGraphMetricDet (fderiv ℝ f (polarBase r θ)) r θ)

/-- The coordinate Gaussian-curvature candidate obtained from the actual polar graph metric and
normal-coefficient determinants.  It is an explicit determinant quotient only: no intrinsic
Gauss-curvature identification is asserted by this definition. -/
def polarGraphCoordinateGaussianCurvatureCandidate
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ)
    (hf : ContDiffAt ℝ 2 f (polarBase r θ)) : ℝ :=
  polarGraphSecondFundamentalDet f r θ hf /
    polarGraphMetricDet (fderiv ℝ f (polarBase r θ)) r θ

/- The signed coordinate Gaussian-curvature candidate respects the angular quotient.  This is
an exact coordinate identity only; it is not an intrinsic curvature periodicity theorem. -/
theorem polarGraphCoordinateGaussianCurvatureCandidate_add_two_pi
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (r θ : ℝ) :
    polarGraphCoordinateGaussianCurvatureCandidate f r (θ + 2 * Real.pi) (hf.contDiffAt) =
      polarGraphCoordinateGaussianCurvatureCandidate f r θ (hf.contDiffAt) := by
  unfold polarGraphCoordinateGaussianCurvatureCandidate
  rw [
    polarGraphSecondFundamentalDet_add_two_pi hf r θ,
    polarGraphMetricDet_add_two_pi f r θ]

/- The signed coordinate Gaussian-curvature candidate descends pointwise through the angular
quotient.  This is a coordinate representative only; it is not an intrinsic curvature function. -/
noncomputable def polarGraphCoordinateGaussianCurvatureCandidateCircle
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (r : ℝ) :
    AddCircle (2 * Real.pi) → ℝ :=
  (show Function.Periodic (fun θ ↦
      polarGraphCoordinateGaussianCurvatureCandidate f r θ (hf.contDiffAt)) (2 * Real.pi) by
    intro θ
    exact polarGraphCoordinateGaussianCurvatureCandidate_add_two_pi hf r θ).lift

/- Pullback along the quotient map recovers the signed coordinate candidate exactly. -/
theorem polarGraphCoordinateGaussianCurvatureCandidateCircle_coe
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (r θ : ℝ) :
    polarGraphCoordinateGaussianCurvatureCandidateCircle f hf r (θ : AddCircle (2 * Real.pi)) =
      polarGraphCoordinateGaussianCurvatureCandidate f r θ (hf.contDiffAt) := by
  exact (show Function.Periodic (fun φ ↦
      polarGraphCoordinateGaussianCurvatureCandidate f r φ (hf.contDiffAt)) (2 * Real.pi) by
    intro φ
    exact polarGraphCoordinateGaussianCurvatureCandidate_add_two_pi hf r φ).lift_coe θ

/- The signed coordinate curvature candidate is continuous away from the polar origin.  The
denominator is nonzero by the exact pointwise metric nondegeneracy theorem; no intrinsic
curvature interpretation is used. -/
theorem continuousOn_polarGraphCoordinateGaussianCurvatureCandidate
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      polarGraphCoordinateGaussianCurvatureCandidate f p.1 p.2 (hf.contDiffAt))
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦
      polarGraphSecondFundamentalDet f p.1 p.2 (hf.contDiffAt))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_polarGraphSecondFundamentalDet hf).continuousOn
  have hden : ContinuousOn (fun p : ℝ × ℝ ↦
      polarGraphMetricDet (fderiv ℝ f (polarBase p.1 p.2)) p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_polarGraphMetricDet (hf.of_le (by norm_num))).continuousOn
  refine hnum.div hden ?_ |>.congr ?_
  · intro p hp
    exact ne_of_gt (polarGraphMetricDet_pos
      (fderiv ℝ f (polarBase p.1 p.2)) hp.1 p.2)
  · intro p hp
    rfl

/- The descended signed coordinate curvature candidate is continuous on every positive-radius
circle.  This is continuity of a quotient representative, not a surface-curvature theorem. -/
theorem continuous_polarGraphCoordinateGaussianCurvatureCandidateCircle
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    Continuous (polarGraphCoordinateGaussianCurvatureCandidateCircle f hf r) := by
  apply continuous_coinduced_dom.mpr
  have hcont : Continuous (fun θ : ℝ ↦
      polarGraphCoordinateGaussianCurvatureCandidate f r θ (hf.contDiffAt)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hmem : (r, θ) ∈ Set.Ioi 0 ×ˢ (Set.univ : Set ℝ) := ⟨hr, Set.mem_univ θ⟩
    have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
      isOpen_Ioi.prod isOpen_univ
    have hpoint := (continuousOn_polarGraphCoordinateGaussianCurvatureCandidate hf).continuousAt
      (hopen.mem_nhds hmem)
    exact hpoint.comp (continuousAt_const.prodMk continuousAt_id)
  have hpull : polarGraphCoordinateGaussianCurvatureCandidateCircle f hf r ∘
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
        ℝ → AddCircle (2 * Real.pi)) = fun θ ↦
      polarGraphCoordinateGaussianCurvatureCandidate f r θ (hf.contDiffAt) := by
    funext θ
    change polarGraphCoordinateGaussianCurvatureCandidateCircle f hf r
      (θ : AddCircle (2 * Real.pi)) = _
    exact polarGraphCoordinateGaussianCurvatureCandidateCircle_coe hf r θ
  change Continuous (polarGraphCoordinateGaussianCurvatureCandidateCircle f hf r ∘
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
      ℝ → AddCircle (2 * Real.pi)))
  rw [hpull]
  exact hcont

/- Compactness of the quotient circle gives integrability of the descended signed coordinate
curvature candidate.  This is only Haar-circle integrability, not an intrinsic curvature claim. -/
theorem integrable_polarGraphCoordinateGaussianCurvatureCandidateCircle
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    Integrable (polarGraphCoordinateGaussianCurvatureCandidateCircle f hf r)
      (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  (continuous_polarGraphCoordinateGaussianCurvatureCandidateCircle hf hr).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/- The angular integral of the descended signed coordinate curvature candidate is exactly its
one-period real-coordinate integral.  This is quotient transport only. -/
theorem intervalIntegral_polarGraphCoordinateGaussianCurvatureCandidateCircle_preimage
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (r t : ℝ) :
    ∫ θ in t..t + 2 * Real.pi,
      polarGraphCoordinateGaussianCurvatureCandidate f r θ (hf.contDiffAt) =
      ∫ θ : AddCircle (2 * Real.pi),
        polarGraphCoordinateGaussianCurvatureCandidateCircle f hf r θ := by
  simpa only [polarGraphCoordinateGaussianCurvatureCandidateCircle_coe] using
    AddCircle.intervalIntegral_preimage (2 * Real.pi) t
      (polarGraphCoordinateGaussianCurvatureCandidateCircle f hf r)

/- Haar integration on the quotient is the normalized one-period integral of the signed
coordinate curvature candidate.  No radial integration or intrinsic curvature identity is used. -/
theorem integral_haar_polarGraphCoordinateGaussianCurvatureCandidateCircle_eq
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (r t : ℝ) :
    ∫ θ : AddCircle (2 * Real.pi),
      polarGraphCoordinateGaussianCurvatureCandidateCircle f hf r θ
        ∂@AddCircle.haarAddCircle (2 * Real.pi) inferInstance =
      (2 * Real.pi)⁻¹ • ∫ θ in t..t + 2 * Real.pi,
        polarGraphCoordinateGaussianCurvatureCandidate f r θ (hf.contDiffAt) := by
  rw [AddCircle.integral_haarAddCircle,
    ← intervalIntegral_polarGraphCoordinateGaussianCurvatureCandidateCircle_preimage hf r t]

/- On positive-radius points, the polar and Cartesian coordinate curvature candidates are the
same quotient.  This uses only the two exact determinant change-of-basis identities above; it is
not an intrinsic Gauss-curvature identification. -/
theorem polarGraphCoordinateGaussianCurvatureCandidate_eq_graphParametricGaussianCurvatureCandidate
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ : ℝ}
    (hr : 0 < r) (hf : ContDiffAt ℝ 2 f (polarBase r θ)) :
    polarGraphCoordinateGaussianCurvatureCandidate f r θ hf =
      graphParametricGaussianCurvatureCandidate (polarBase r θ) hf := by
  unfold polarGraphCoordinateGaussianCurvatureCandidate graphParametricGaussianCurvatureCandidate
  rw [polarGraphSecondFundamentalDet_eq_sq_mul_cartesianDet,
    polarGraphMetricDet_eq_sq_mul_cartesianDet,
    norm_sq_graphNormalCandidate_eq_graphPullbackMetric_cartesian_det]
  field_simp [ne_of_gt hr]

/-- The positive coordinate area density from the actual polar graph metric determinant.  This
is not yet a measure on the paper surface or a graph change-of-variables theorem. -/
def polarGraphCoordinateAreaDensity (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ) : ℝ :=
  Real.sqrt (polarGraphMetricDet (fderiv ℝ f (polarBase r θ)) r θ)

/- The named polar area-density candidate also descends through the angular quotient.  It remains
the square root of a coordinate determinant, not an induced area density. -/
theorem polarGraphCoordinateAreaDensity_add_two_pi
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ) :
    polarGraphCoordinateAreaDensity f r (θ + 2 * Real.pi) =
      polarGraphCoordinateAreaDensity f r θ := by
  unfold polarGraphCoordinateAreaDensity
  rw [polarGraphMetricDet_add_two_pi]

/- The positive coordinate area-density candidate descends pointwise through the angular quotient.
It remains a coordinate density and is not identified with induced graph area. -/
noncomputable def polarGraphCoordinateAreaDensityCircle
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (r : ℝ) : AddCircle (2 * Real.pi) → ℝ :=
  (show Function.Periodic (fun θ ↦ polarGraphCoordinateAreaDensity f r θ) (2 * Real.pi) by
    intro θ
    exact polarGraphCoordinateAreaDensity_add_two_pi f r θ).lift

/- Pullback along the quotient map recovers the positive coordinate area density exactly. -/
theorem polarGraphCoordinateAreaDensityCircle_coe
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ) :
    polarGraphCoordinateAreaDensityCircle f r (θ : AddCircle (2 * Real.pi)) =
      polarGraphCoordinateAreaDensity f r θ := by
  exact (show Function.Periodic (fun φ ↦ polarGraphCoordinateAreaDensity f r φ) (2 * Real.pi) by
    intro φ
    exact polarGraphCoordinateAreaDensity_add_two_pi f r φ).lift_coe θ

/- The positive coordinate area density is continuous on the positive-radius coordinate domain.
This is still the square root of a coordinate determinant, not induced area. -/
theorem continuousOn_polarGraphCoordinateAreaDensity
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    ContinuousOn (fun p : ℝ × ℝ ↦ polarGraphCoordinateAreaDensity f p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  exact (continuous_polarGraphMetricDet hf).sqrt.continuousOn

/- The descended positive coordinate area density is continuous on every positive-radius circle.
No area-formula or graph-measure identification is involved. -/
theorem continuous_polarGraphCoordinateAreaDensityCircle
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 < r) :
    Continuous (polarGraphCoordinateAreaDensityCircle f r) := by
  apply continuous_coinduced_dom.mpr
  have hcont : Continuous (fun θ : ℝ ↦ polarGraphCoordinateAreaDensity f r θ) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hmem : (r, θ) ∈ Set.Ioi 0 ×ˢ (Set.univ : Set ℝ) := ⟨hr, Set.mem_univ θ⟩
    have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
      isOpen_Ioi.prod isOpen_univ
    have hpoint := (continuousOn_polarGraphCoordinateAreaDensity hf).continuousAt
      (hopen.mem_nhds hmem)
    exact hpoint.comp (continuousAt_const.prodMk continuousAt_id)
  have hpull : polarGraphCoordinateAreaDensityCircle f r ∘
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
        ℝ → AddCircle (2 * Real.pi)) = fun θ ↦ polarGraphCoordinateAreaDensity f r θ := by
    funext θ
    change polarGraphCoordinateAreaDensityCircle f r (θ : AddCircle (2 * Real.pi)) = _
    exact polarGraphCoordinateAreaDensityCircle_coe f r θ
  change Continuous (polarGraphCoordinateAreaDensityCircle f r ∘
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
      ℝ → AddCircle (2 * Real.pi)))
  rw [hpull]
  exact hcont

/- Compactness of the quotient circle gives integrability of the descended positive coordinate
area density.  This does not identify it with graph Hausdorff area. -/
theorem integrable_polarGraphCoordinateAreaDensityCircle
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 < r) :
    Integrable (polarGraphCoordinateAreaDensityCircle f r)
      (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  (continuous_polarGraphCoordinateAreaDensityCircle hf hr).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/- The angular integral of the descended positive coordinate area density is exactly its
one-period real-coordinate integral.  This is only a quotient fundamental-domain identity. -/
theorem intervalIntegral_polarGraphCoordinateAreaDensityCircle_preimage
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (r t : ℝ) :
    ∫ θ in t..t + 2 * Real.pi, polarGraphCoordinateAreaDensity f r θ =
      ∫ θ : AddCircle (2 * Real.pi), polarGraphCoordinateAreaDensityCircle f r θ := by
  simpa only [polarGraphCoordinateAreaDensityCircle_coe] using
    AddCircle.intervalIntegral_preimage (2 * Real.pi) t
      (polarGraphCoordinateAreaDensityCircle f r)

/- Haar integration on the quotient is the normalized one-period integral of the positive
coordinate area density.  This is not a graph area formula. -/
theorem integral_haar_polarGraphCoordinateAreaDensityCircle_eq
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (r t : ℝ) :
    ∫ θ : AddCircle (2 * Real.pi), polarGraphCoordinateAreaDensityCircle f r θ
        ∂@AddCircle.haarAddCircle (2 * Real.pi) inferInstance =
      (2 * Real.pi)⁻¹ • ∫ θ in t..t + 2 * Real.pi,
        polarGraphCoordinateAreaDensity f r θ := by
  rw [AddCircle.integral_haarAddCircle,
    ← intervalIntegral_polarGraphCoordinateAreaDensityCircle_preimage f r t]

/- At nonnegative radius, the polar coordinate density is exactly the Euclidean polar Jacobian
`r` times the Cartesian graph coordinate density.  This is still a pointwise coordinate identity;
it is not the nonlinear graph area formula. -/
theorem polarGraphCoordinateAreaDensity_eq_r_mul_graphCartesianCoordinateAreaDensity
    (f : WithLp 2 (ℝ × ℝ) → ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    polarGraphCoordinateAreaDensity f r θ =
      r * graphCartesianCoordinateAreaDensity f (polarBase r θ) := by
  unfold polarGraphCoordinateAreaDensity graphCartesianCoordinateAreaDensity
  rw [polarGraphMetricDet_eq_sq_mul_cartesianDet,
    graphPullbackMetric_cartesian_det, Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq_eq_abs, abs_of_nonneg hr]

/- The polar coordinate density therefore dominates the ordinary polar Jacobian.  This is a
   source-coordinate nondegeneracy estimate only; it does not identify the density with graph
   Hausdorff measure or an induced surface measure. -/
theorem le_polarGraphCoordinateAreaDensity
    (f : WithLp 2 (ℝ × ℝ) → ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    r ≤ polarGraphCoordinateAreaDensity f r θ := by
  rw [polarGraphCoordinateAreaDensity_eq_r_mul_graphCartesianCoordinateAreaDensity f hr θ]
  calc
    r = r * 1 := by ring
    _ ≤ r * graphCartesianCoordinateAreaDensity f (polarBase r θ) := by
      exact mul_le_mul_of_nonneg_left
        (one_le_graphCartesianCoordinateAreaDensity f (polarBase r θ)) hr

/- The preceding pointwise density relation also transports the full nonnegative integral through
the standard polar Jacobian.  The graph map remains only a coordinate parametrization here: this
does not identify either side with Hausdorff or induced surface measure. -/
theorem lintegral_polarGraphCoordinateAreaDensity_comp_polarGraphMap
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (g : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ENNReal) :
    ∫⁻ p in polarCoord.target,
      ENNReal.ofReal (polarGraphCoordinateAreaDensity f p.1 p.2) *
        g (polarGraphMap f p) =
      ∫⁻ x : ℝ × ℝ,
        ENNReal.ofReal (graphCartesianCoordinateAreaDensity f
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm x)) *
          g (graphMap f ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm x)) := by
  have hpolar := lintegral_comp_polarCoord_symm
    (fun x : ℝ × ℝ ↦
      ENNReal.ofReal (graphCartesianCoordinateAreaDensity f
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm x)) *
        g (graphMap f ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm x)))
  calc
    ∫⁻ p in polarCoord.target,
        ENNReal.ofReal (polarGraphCoordinateAreaDensity f p.1 p.2) *
          g (polarGraphMap f p) =
      ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 *
          (ENNReal.ofReal (graphCartesianCoordinateAreaDensity f
            ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p))) *
            g (graphMap f ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
              (polarCoord.symm p)))) := by
        apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
          (fun p hp ↦ ?_)
        have hdensity := polarGraphCoordinateAreaDensity_eq_r_mul_graphCartesianCoordinateAreaDensity
          f hp.1.le p.2
        rw [hdensity]
        simp only [polarGraphMap, polarBase]
        rw [ENNReal.ofReal_mul hp.1.le]
        ring
    _ = _ := by simpa [smul_eq_mul] using hpolar

/- The compact graph transport also carries the actual polar tangent density.  This is the local
   restricted form of the global density identity below, with the ambient test pulled back through
   the graph base projection; it remains a coordinate graph statement and does not identify either
   side with induced or Hausdorff area on a geometric end. -/
theorem lintegral_polarGraphCoordinateAreaDensity_restrict_eq_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (ℝ × ℝ)} (hs : IsCompact s)
    (htarget : s ⊆ polarCoord.target)
    (g : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ENNReal) :
    ∫⁻ p in s, ENNReal.ofReal (polarGraphCoordinateAreaDensity f p.1 p.2) *
        g (polarGraphMap f p) =
      ∫⁻ x in (fun p : ℝ × ℝ ↦
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p)) '' s,
        ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) * g (graphMap f x) := by
  let G : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ENNReal := fun z ↦
    ENNReal.ofReal (graphCartesianCoordinateAreaDensity f (graphBaseProjection z)) * g z
  have htransport := lintegral_polarGraphMap_restrict_eq_of_isCompact (f := f) hs htarget G
  calc
    ∫⁻ p in s, ENNReal.ofReal (polarGraphCoordinateAreaDensity f p.1 p.2) *
        g (polarGraphMap f p) =
      ∫⁻ p in s, ENNReal.ofReal p.1 * G (polarGraphMap f p) := by
        apply setLIntegral_congr_fun hs.measurableSet
        intro p hp
        change ENNReal.ofReal (polarGraphCoordinateAreaDensity f p.1 p.2) *
            g (polarGraphMap f p) =
          ENNReal.ofReal p.1 *
            (ENNReal.ofReal (graphCartesianCoordinateAreaDensity f
              (graphBaseProjection (polarGraphMap f p))) * g (polarGraphMap f p))
        have hbase : graphBaseProjection (polarGraphMap f p) = polarBase p.1 p.2 := by
          change graphBaseProjection (graphMap f
              ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p))) =
            (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (p.1, p.2))
          rw [graphBaseProjection_graphMap]
        rw [hbase]
        rw [polarGraphCoordinateAreaDensity_eq_r_mul_graphCartesianCoordinateAreaDensity
          f (htarget hp).1.le p.2, ENNReal.ofReal_mul (htarget hp).1.le]
        rw [mul_assoc]
    _ = ∫⁻ x in (fun p : ℝ × ℝ ↦
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p)) '' s,
        G (graphMap f x) := by
      simpa only [G] using htransport
    _ = ∫⁻ x in (fun p : ℝ × ℝ ↦
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p)) '' s,
        ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) * g (graphMap f x) := by
      apply setLIntegral_congr_fun
      · exact (hs.image ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp
          (continuous_polarCoord_symm.comp
            (continuous_fst.prodMk continuous_snd)))).measurableSet
      · intro x hx
        simp only [G, graphBaseProjection_graphMap]

/- The compact polar transport extends to arbitrary measurable sources.  The proof uses the
   measurable polar change-of-variables theorem and the volume-preserving `WithLp` equivalence;
   no compactness or intrinsic-area identification is hidden in this statement. -/
theorem lintegral_polarGraphCoordinateAreaDensity_restrict_eq_of_measurableSet
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hsub : s ⊆ polarCoord.target)
    (g : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ENNReal) :
    ∫⁻ p in s, ENNReal.ofReal (polarGraphCoordinateAreaDensity f p.1 p.2) *
        g (polarGraphMap f p) =
      ∫⁻ x in (fun p : ℝ × ℝ ↦
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p)) '' s,
        ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) * g (graphMap f x) := by
  let e : WithLp 2 (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have hem : MeasurableEmbedding (e.symm : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) :=
    e.symm.continuous.measurableEmbedding e.symm.injective
  let G : ℝ × ℝ → ENNReal := fun x ↦
    ENNReal.ofReal (graphCartesianCoordinateAreaDensity f (e.symm x)) *
      g (graphMap f (e.symm x))
  have hpolar :
      ∫⁻ x in polarCoord.symm '' s, G x =
        ∫⁻ p in s, ENNReal.ofReal p.1 * G (polarCoord.symm p) := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      (by
        intro p hp q hq hpq
        exact polarCoord.symm.injOn (hsub hp) (hsub hq) hpq) G]
    apply setLIntegral_congr_fun hs
    intro p hp
    change ENNReal.ofReal |(fderivPolarCoordSymm p).det| * G (polarCoord.symm p) =
      ENNReal.ofReal p.1 * G (polarCoord.symm p)
    rw [det_fderivPolarCoordSymm, abs_of_pos (hsub hp).1]
  have hcart := (WithLp.volume_preserving_toLp ℝ ℝ).setLIntegral_comp_emb hem
    (fun x : WithLp 2 (ℝ × ℝ) ↦
      ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) * g (graphMap f x))
    (polarCoord.symm '' s)
  calc
    ∫⁻ p in s, ENNReal.ofReal (polarGraphCoordinateAreaDensity f p.1 p.2) *
        g (polarGraphMap f p) =
      ∫⁻ p in s, ENNReal.ofReal p.1 * G (polarCoord.symm p) := by
        apply setLIntegral_congr_fun hs
        intro p hp
        change ENNReal.ofReal (polarGraphCoordinateAreaDensity f p.1 p.2) *
            g (polarGraphMap f p) =
          ENNReal.ofReal p.1 * G (polarCoord.symm p)
        have hdensity := polarGraphCoordinateAreaDensity_eq_r_mul_graphCartesianCoordinateAreaDensity
          f (hsub hp).1.le p.2
        rw [hdensity]
        simp only [G, e, polarGraphMap, polarBase]
        rw [ENNReal.ofReal_mul (hsub hp).1.le]
        ring
    _ = ∫⁻ x in polarCoord.symm '' s, G x := hpolar.symm
    _ = ∫⁻ x in (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) ''
        (polarCoord.symm '' s),
        ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) * g (graphMap f x) := by
      change (∫⁻ x in polarCoord.symm '' s,
          ENNReal.ofReal (graphCartesianCoordinateAreaDensity f (WithLp.toLp 2 x)) *
            g (graphMap f (WithLp.toLp 2 x)) ∂volume) =
        ∫⁻ x in (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) '' (polarCoord.symm '' s),
          ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) * g (graphMap f x) ∂volume
      exact hcart
    _ = ∫⁻ x in (fun p : ℝ × ℝ ↦
        WithLp.toLp 2 (polarCoord.symm p)) '' s,
        ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) * g (graphMap f x) := by
      rw [Set.image_image]
    _ = ∫⁻ x in (fun p : ℝ × ℝ ↦
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p)) '' s,
        ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) * g (graphMap f x) := by
      rfl

/- Combining the compact Cartesian graph-area theorem with the restricted density transport gives
   an exact ENNReal polar-coordinate formula.  This is the strongest local area consumer available
   on the explicit graph carrier; it still makes no identification with a geometric end or an
   intrinsic surface measure. -/
theorem euclideanHausdorffMeasure_polarGraphMap_image_eq_lintegral_polarGraphCoordinateAreaDensity_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {s : Set (ℝ × ℝ)} (hs : IsCompact s)
    (htarget : s ⊆ polarCoord.target) :
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (polarGraphMap f '' s) =
      ∫⁻ p in s, ENNReal.ofReal (polarGraphCoordinateAreaDensity f p.1 p.2) := by
  let K : Set (WithLp 2 (ℝ × ℝ)) :=
    (fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s
  have hK : IsCompact K := by
    exact hs.image continuous_uncurried_polarBase
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hfi : Integrable (graphCartesianCoordinateAreaDensity f) (volume.restrict K) :=
    integrableOn_graphCartesianCoordinateAreaDensity_of_isCompact hf hK
  have hnonneg : 0 ≤ᵐ[volume.restrict K] graphCartesianCoordinateAreaDensity f :=
    Filter.Eventually.of_forall (fun x ↦ by
      unfold graphCartesianCoordinateAreaDensity
      exact Real.sqrt_nonneg _)
  have hofreal : ENNReal.ofReal (∫ x in K, graphCartesianCoordinateAreaDensity f x ∂volume) =
      ∫⁻ x in K, ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) ∂volume :=
    ofReal_integral_eq_lintegral_ofReal hfi hnonneg
  rw [euclideanHausdorffMeasure_polarGraphMap_image_eq_coordinateAreaMeasure_of_isCompact
    hf hs htarget]
  rw [hofreal]
  have htransport := lintegral_polarGraphCoordinateAreaDensity_restrict_eq_of_isCompact
    (f := f) hs htarget (fun _ ↦ 1)
  have himage : (fun p : ℝ × ℝ ↦
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p)) '' s = K := by
    rfl
  rw [himage] at htransport
  simpa only [mul_one] using htransport.symm

/- With explicit integrability of the Cartesian base density, the noncompact polar carrier has the
   expected Jacobian-weighted ENNReal area formula.  This is the faithful coordinate endpoint of
   the present graph package; it is not yet an induced-area theorem for a geometric regular end. -/
theorem euclideanHausdorffMeasure_polarGraphMap_image_eq_lintegral_polarGraphCoordinateAreaDensity_of_integrableOn
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ polarCoord.target)
    (hint : IntegrableOn (graphCartesianCoordinateAreaDensity f)
      ((fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s) volume) :
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (polarGraphMap f '' s) =
      ∫⁻ p in s, ENNReal.ofReal (polarGraphCoordinateAreaDensity f p.1 p.2) := by
  let K : Set (WithLp 2 (ℝ × ℝ)) :=
    (fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s
  have hK : MeasurableSet K := measurableSet_polarBase_image_of_measurableSet hs hsub
  have hfi : Integrable (graphCartesianCoordinateAreaDensity f) (volume.restrict K) := hint
  have hnonneg : 0 ≤ᵐ[volume.restrict K] graphCartesianCoordinateAreaDensity f :=
    Filter.Eventually.of_forall (fun x ↦ by
      unfold graphCartesianCoordinateAreaDensity
      exact Real.sqrt_nonneg _)
  have hofreal : ENNReal.ofReal (∫ x in K, graphCartesianCoordinateAreaDensity f x ∂volume) =
      ∫⁻ x in K, ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) ∂volume :=
    ofReal_integral_eq_lintegral_ofReal hfi hnonneg
  rw [euclideanHausdorffMeasure_polarGraphMap_image_eq_coordinateAreaMeasure_of_integrableOn
    hf hs hsub hint, hofreal]
  have htransport := lintegral_polarGraphCoordinateAreaDensity_restrict_eq_of_measurableSet
    (f := f) hs hsub (fun _ ↦ 1)
  have himage : (fun p : ℝ × ℝ ↦
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p)) '' s = K := by
    rfl
  rw [himage] at htransport
  simpa only [mul_one] using htransport.symm

/- The compact polar area formula also gives local finiteness of the actual Hausdorff carrier.
   This is a genuine measure prerequisite for later finite-curvature work on graph patches; it
   remains an explicit Euclidean graph statement and makes no geometric-end identification. -/
theorem euclideanHausdorffMeasure_polarGraphMap_image_lt_top_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {s : Set (ℝ × ℝ)} (hs : IsCompact s)
    (htarget : s ⊆ polarCoord.target) :
    μHE[Module.finrank ℝ (WithLp 2 (ℝ × ℝ))] (polarGraphMap f '' s) < ⊤ := by
  rw [euclideanHausdorffMeasure_polarGraphMap_image_eq_lintegral_polarGraphCoordinateAreaDensity_of_isCompact
    hf hs htarget]
  let K : Set (WithLp 2 (ℝ × ℝ)) :=
    (fun p : ℝ × ℝ ↦ polarBase p.1 p.2) '' s
  have hK : IsCompact K := by
    exact hs.image continuous_uncurried_polarBase
  have hfi : Integrable (graphCartesianCoordinateAreaDensity f) (volume.restrict K) :=
    integrableOn_graphCartesianCoordinateAreaDensity_of_isCompact hf hK
  have hnonneg : 0 ≤ᵐ[volume.restrict K] graphCartesianCoordinateAreaDensity f :=
    Filter.Eventually.of_forall (fun x ↦ by
      unfold graphCartesianCoordinateAreaDensity
      exact Real.sqrt_nonneg _)
  have hofreal : ENNReal.ofReal (∫ x in K, graphCartesianCoordinateAreaDensity f x ∂volume) =
      ∫⁻ x in K, ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) ∂volume :=
    ofReal_integral_eq_lintegral_ofReal hfi hnonneg
  have htransport := lintegral_polarGraphCoordinateAreaDensity_restrict_eq_of_isCompact
    (f := f) hs htarget (fun _ ↦ 1)
  have himage : (fun p : ℝ × ℝ ↦
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm p)) '' s = K := by
    rfl
  rw [himage] at htransport
  have hfinite : ∫⁻ x in K, ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) ∂volume < ⊤ := by
    rw [← hofreal]
    exact ENNReal.ofReal_lt_top
  calc
    ∫⁻ p in s, ENNReal.ofReal (polarGraphCoordinateAreaDensity f p.1 p.2) =
        ∫⁻ x in K, ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) ∂volume := by
      simpa only [mul_one] using htransport
    _ < ⊤ := hfinite

/-- The linear norm determinant of the actual `L²`-source tangent map is the positive square
root of the actual polar metric determinant.  This remains a pointwise tangent identity, not a
nonlinear area formula or an identification of a graph measure. -/
theorem polarGraphDifferentialL2_normDet_eq_sqrtMetricDet
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    (polarGraphDifferentialL2 f' (r, θ)).toLinearMap.normDet =
      Real.sqrt (polarGraphMetricDet f' r θ) := by
  rw [← polarGraphDifferentialL2_normDet_sq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (LinearMap.normDet_nonneg _)]

/-- For a differentiable graph height, the named coordinate density agrees pointwise with the
norm determinant of its actual tangent map.  It does not supply a graph change-of-variables or
an induced surface measure. -/
theorem polarGraphDifferentialL2_normDet_eq_coordinateAreaDensity
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ) :
    (polarGraphDifferentialL2 (fderiv ℝ f (polarBase r θ)) (r, θ)).toLinearMap.normDet =
      polarGraphCoordinateAreaDensity f r θ :=
  polarGraphDifferentialL2_normDet_eq_sqrtMetricDet _ _ _

/- Mathlib's linear Hausdorff-image formula applies to each frozen tangent map.  This records the
exact tangent-level area factor and is deliberately not promoted to the nonlinear graph area
formula for `polarGraphMap`. -/
theorem polarGraphDifferentialL2_euclideanHausdorffMeasure_image_eq_coordinateAreaDensity_mul_volume
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ)
    (s : Set (WithLp 2 (ℝ × ℝ))) :
    μHE[2] ((polarGraphDifferentialL2 (fderiv ℝ f (polarBase r θ)) (r, θ)).toLinearMap '' s) =
      ENNReal.ofReal (polarGraphCoordinateAreaDensity f r θ) * volume s := by
  simpa only [finrank_cartesianGraphSource,
    polarGraphDifferentialL2_normDet_eq_coordinateAreaDensity] using
    LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume
      (polarGraphDifferentialL2 (fderiv ℝ f (polarBase r θ)) (r, θ)).toLinearMap s

/-- The nonnegative version of the coordinate area density, suitable as a `withDensity` weight.
It remains a density in the chosen polar graph coordinates, not a definition of an induced surface
measure. -/
def polarGraphCoordinateAreaDensityNNReal (f : WithLp 2 (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : NNReal :=
  Real.toNNReal (polarGraphCoordinateAreaDensity f p.1 p.2)

/-- The coordinate area measure on a fixed exterior polar strip.  Its definition is explicit
`withDensity sqrt(det g)` over the coordinate product measure; no theorem here identifies it
with the area measure of a graph surface. -/
noncomputable def polarGraphCoordinateAreaMeasureOn
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (θ₀ θ₁ : ℝ) : Measure (ℝ × ℝ) :=
  ((volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁))).withDensity
    (fun p ↦ (polarGraphCoordinateAreaDensityNNReal f p : ENNReal))

/- On an exterior polar strip, the explicit coordinate-area candidate dominates its raw product
   coordinate measure.  This is a genuine nondegeneracy comparison for the named source measure;
   it does not identify that measure with Hausdorff or induced graph area. -/
theorem polarStripMeasure_le_polarGraphCoordinateAreaMeasureOn
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (θ₀ θ₁ : ℝ) :
    (volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁)) ≤
      polarGraphCoordinateAreaMeasureOn f θ₀ θ₁ := by
  unfold polarGraphCoordinateAreaMeasureOn
  rw [Measure.prod_restrict]
  calc
    (volume.prod volume).restrict (Set.Ioi 1 ×ˢ Set.Icc θ₀ θ₁) =
        ((volume.prod volume).restrict (Set.Ioi 1 ×ˢ Set.Icc θ₀ θ₁)).withDensity
          (fun _ ↦ (1 : ENNReal)) := by
      have hfun : (fun _ : ℝ × ℝ ↦ (1 : ENNReal)) =
          (1 : (ℝ × ℝ) → ENNReal) := by
        funext p
        simp
      rw [hfun]
      exact (withDensity_one (μ :=
        (volume.prod volume).restrict (Set.Ioi 1 ×ˢ Set.Icc θ₀ θ₁))).symm
    _ ≤ ((volume.prod volume).restrict (Set.Ioi 1 ×ˢ Set.Icc θ₀ θ₁)).withDensity
        (fun p ↦ (polarGraphCoordinateAreaDensityNNReal f p : ENNReal)) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem
        (measurableSet_Ioi.prod measurableSet_Icc)] with p hp
      have hpolar : p.1 ≤ polarGraphCoordinateAreaDensity f p.1 p.2 :=
        le_polarGraphCoordinateAreaDensity f
          (le_trans zero_le_one (le_of_lt hp.1)) p.2
      have hone : (1 : ℝ) ≤ polarGraphCoordinateAreaDensity f p.1 p.2 :=
        le_trans (le_of_lt hp.1) hpolar
      exact ENNReal.coe_le_coe.mpr (by
        rw [← NNReal.coe_le_coe]
        change (1 : ℝ) ≤ Real.toNNReal (polarGraphCoordinateAreaDensity f p.1 p.2)
        rw [Real.coe_toNNReal (polarGraphCoordinateAreaDensity f p.1 p.2)
          (Real.sqrt_nonneg _)]
        exact hone)

/- The polar coordinate candidate and raw strip measure therefore have the same null sets.  This
   remains a source-coordinate measure-class fact and does not identify either measure with graph
   area. -/
theorem polarGraphCoordinateAreaMeasureOn_mutuallyAbsolutelyContinuous
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (θ₀ θ₁ : ℝ) :
    polarGraphCoordinateAreaMeasureOn f θ₀ θ₁ ≪
        (volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁)) ∧
      (volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁)) ≪
        polarGraphCoordinateAreaMeasureOn f θ₀ θ₁ := by
  constructor
  · unfold polarGraphCoordinateAreaMeasureOn
    exact withDensity_absolutelyContinuous _ _
  · exact Measure.absolutelyContinuous_of_le
      (polarStripMeasure_le_polarGraphCoordinateAreaMeasureOn f θ₀ θ₁)

/-- The explicitly defined polar coordinate-area candidate, transported to the ambient graph
carrier by the actual polar graph parametrization.  This is a definition by pushforward of the
coordinate `withDensity` measure, not an induced surface measure and not an assertion that it
equals two-dimensional Hausdorff measure. -/
noncomputable def polarGraphCoordinateAreaMeasureOnAmbient
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (θ₀ θ₁ : ℝ) :
    Measure (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :=
  Measure.map (polarGraphMap f) (polarGraphCoordinateAreaMeasureOn f θ₀ θ₁)

/-- The ambient coordinate-area candidate evaluates a measurable ambient set by its actual
polar graph preimage.  This is the defining pushforward computation only; it does not identify
the result with graph Hausdorff measure or an intrinsic area measure. -/
theorem polarGraphCoordinateAreaMeasureOnAmbient_apply
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f) (θ₀ θ₁ : ℝ)
    {s : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))} (hs : MeasurableSet s) :
    (polarGraphCoordinateAreaMeasureOnAmbient f θ₀ θ₁) s =
      (polarGraphCoordinateAreaMeasureOn f θ₀ θ₁) ((polarGraphMap f) ⁻¹' s) := by
  rw [polarGraphCoordinateAreaMeasureOnAmbient,
    Measure.map_apply (continuous_polarGraphMap hf).measurable hs]

/-- Integrating a measurable ambient test against the transported coordinate-area candidate is
exactly integration of its pullback in the polar graph coordinates.  This is a pushforward
identity for the named coordinate candidate only, and remains strictly weaker than the missing
nonlinear codimension-one area formula. -/
theorem lintegral_polarGraphCoordinateAreaMeasureOnAmbient
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f) (θ₀ θ₁ : ℝ)
    {g : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ y, g y ∂(polarGraphCoordinateAreaMeasureOnAmbient f θ₀ θ₁) =
      ∫⁻ p, g (polarGraphMap f p) ∂(polarGraphCoordinateAreaMeasureOn f θ₀ θ₁) := by
  rw [polarGraphCoordinateAreaMeasureOnAmbient,
    lintegral_map hg (continuous_polarGraphMap hf).measurable]

/- The exact missing nonlinear area formula has a direct, separately checkable consumer.  This
conditional theorem assumes only the measure equality itself and transports integrability of an
ambient test across the actual polar graph map.  It does not package the equality as a definition,
prove it from C¹ regularity, or identify any particular curvature representative. -/
theorem integrable_euclideanHausdorff_restrict_range_iff_of_polarGraphAreaFormula
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f) (θ₀ θ₁ : ℝ)
    {g : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ℝ} (hg : Measurable g)
    (harea : polarGraphCoordinateAreaMeasureOnAmbient f θ₀ θ₁ =
      μHE[2].restrict (Set.range (polarGraphMap f))) :
    Integrable g (μHE[2].restrict (Set.range (polarGraphMap f))) ↔
      Integrable (g ∘ polarGraphMap f) (polarGraphCoordinateAreaMeasureOn f θ₀ θ₁) := by
  rw [← harea]
  exact integrable_map_measure hg.aestronglyMeasurable
    (continuous_polarGraphMap hf).measurable.aemeasurable

/-- The named coordinate density candidate is exactly the absolute coordinate-curvature
candidate times the named coordinate area density at positive radius.  This is determinant
algebra for the graph parametrization, not an assertion about intrinsic curvature or induced
surface area. -/
theorem polarGraphAbsSecondFundamentalDensityCandidate_eq_abs_coordinateGaussian_mul_areaDensity
    (f : WithLp 2 (ℝ × ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (hf : ContDiffAt ℝ 2 f (polarBase r θ)) :
    polarGraphAbsSecondFundamentalDensityCandidate f r θ hf =
      |polarGraphCoordinateGaussianCurvatureCandidate f r θ hf| *
        polarGraphCoordinateAreaDensity f r θ := by
  have hdet : 0 < polarGraphMetricDet (fderiv ℝ f (polarBase r θ)) r θ :=
    polarGraphMetricDet_pos _ hr θ
  have hsqrt : 0 < Real.sqrt (polarGraphMetricDet (fderiv ℝ f (polarBase r θ)) r θ) :=
    Real.sqrt_pos.2 hdet
  rw [polarGraphAbsSecondFundamentalDensityCandidate,
    polarGraphCoordinateGaussianCurvatureCandidate, polarGraphCoordinateAreaDensity, abs_div]
  rw [abs_of_pos hdet]
  field_simp [ne_of_gt hdet, ne_of_gt hsqrt]
  rw [Real.sq_sqrt hdet.le]

/-- For a globally `C²` height, the coordinate density candidate is continuous on the positive
polar-radius domain.  The origin is deliberately excluded because this is a polar-coordinate
statement; continuity does not identify the candidate with curvature or an induced measure. -/
theorem continuousOn_polarGraphAbsSecondFundamentalDensityCandidate
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      polarGraphAbsSecondFundamentalDensityCandidate f p.1 p.2 (hf.contDiffAt))
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦
      |polarGraphSecondFundamentalDet f p.1 p.2 (hf.contDiffAt)|) (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_polarGraphSecondFundamentalDet hf).abs.continuousOn
  have hden : ContinuousOn (fun p : ℝ × ℝ ↦
      Real.sqrt (polarGraphMetricDet (fderiv ℝ f (polarBase p.1 p.2)) p.1 p.2))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_polarGraphMetricDet (hf.of_le (by norm_num))).sqrt.continuousOn
  refine hnum.div hden ?_ |>.congr ?_
  · intro p hp
    exact Real.sqrt_ne_zero'.mpr
      (polarGraphMetricDet_pos (fderiv ℝ f (polarBase p.1 p.2)) hp.1 p.2)
  · intro p
    simp [polarGraphAbsSecondFundamentalDensityCandidate]

/-- The nonnegative coordinate area density is strongly measurable on every exterior polar
strip.  This is a property of the explicit coordinate `withDensity` weight only, not a graph
area-measure construction. -/
theorem aestronglyMeasurable_polarGraphCoordinateAreaDensityNNReal_polarStrip
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (θ₀ θ₁ : ℝ) :
    AEStronglyMeasurable (polarGraphCoordinateAreaDensityNNReal f)
      ((volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁))) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      polarGraphCoordinateAreaDensity f p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_polarGraphMetricDet (hf.of_le (by norm_num))).sqrt.continuousOn
  have hnn : ContinuousOn (polarGraphCoordinateAreaDensityNNReal f)
      (Set.Ioi 0 ×ˢ Set.univ) := by
    exact continuous_real_toNNReal.continuousOn.comp hcont (by
      intro p hp
      exact Set.mem_univ _)
  have hmeas : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hstrong := hnn.aestronglyMeasurable hmeas (μ := volume.prod volume)
  rw [Measure.prod_restrict]
  exact hstrong.mono_measure
    (Measure.restrict_mono
      (Set.prod_mono (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
        (show Set.Icc θ₀ θ₁ ⊆ (Set.univ : Set ℝ) from Set.subset_univ _)) le_rfl)

/-- The explicitly defined coordinate `withDensity` measure has finite mass on every compact
coordinate set.  This is local finiteness of the *coordinate* candidate, obtained from global
continuity of its density and finiteness on compacts of restricted product volume; it neither
transports that measure to the graph nor identifies it with induced area. -/
theorem measure_polarGraphCoordinateAreaMeasureOn_lt_top_of_isCompact
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (θ₀ θ₁ : ℝ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    (polarGraphCoordinateAreaMeasureOn f θ₀ θ₁) K < ⊤ := by
  let μ : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁))
  have hμK : μ K ≠ ⊤ := hK.measure_ne_top
  have hdensity : Continuous (polarGraphCoordinateAreaDensityNNReal f) := by
    exact continuous_real_toNNReal.comp ((continuous_polarGraphMetricDet hf).sqrt)
  rw [polarGraphCoordinateAreaMeasureOn, withDensity_apply _ hK.measurableSet]
  exact MeasureTheory.setLIntegral_lt_top_of_bddAbove hμK
    (hK.bddAbove_image hdensity.continuousOn)

/-- The polar coordinate-area candidate is locally finite on its restricted coordinate domain.
This is a genuine `IsFiniteMeasureOnCompacts` instance for the named coordinate measure only; it
does not identify that measure with Hausdorff or induced graph area. -/
theorem isFiniteMeasureOnCompacts_polarGraphCoordinateAreaMeasureOn
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (θ₀ θ₁ : ℝ) :
    IsFiniteMeasureOnCompacts (polarGraphCoordinateAreaMeasureOn f θ₀ θ₁) where
  lt_top_of_isCompact K hK :=
    measure_polarGraphCoordinateAreaMeasureOn_lt_top_of_isCompact hf θ₀ θ₁ hK

/-- The continuous polar density candidate itself descends pointwise through the angular
quotient for globally `C²` graph heights.  This is still not an intrinsic curvature or measure. -/
theorem polarGraphAbsSecondFundamentalDensityCandidate_add_two_pi
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (r θ : ℝ) :
    polarGraphAbsSecondFundamentalDensityCandidate f r (θ + 2 * Real.pi) (hf.contDiffAt) =
      polarGraphAbsSecondFundamentalDensityCandidate f r θ (hf.contDiffAt) := by
  simp only [polarGraphAbsSecondFundamentalDensityCandidate,
    polarGraphSecondFundamentalDet_add_two_pi hf r θ,
    polarGraphMetricDet_add_two_pi f r θ]

/-- The polar coordinate density candidate, descended to the actual angular quotient at a fixed
radius.  This is a pointwise coordinate function on `AddCircle`; it neither constructs an
intrinsic curvature density nor relates Haar measure to the graph area measure. -/
noncomputable def polarGraphAbsSecondFundamentalDensityCandidateCircle
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (r : ℝ) :
    AddCircle (2 * Real.pi) → ℝ :=
  (show Function.Periodic (fun θ ↦
      polarGraphAbsSecondFundamentalDensityCandidate f r θ (hf.contDiffAt)) (2 * Real.pi) by
    intro θ
    exact polarGraphAbsSecondFundamentalDensityCandidate_add_two_pi hf r θ).lift

/-- Pulling the descended candidate back to a real angular representative recovers the exact
coordinate expression.  No curvature or measure identification is used here. -/
theorem polarGraphAbsSecondFundamentalDensityCandidateCircle_coe
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (r θ : ℝ) :
    polarGraphAbsSecondFundamentalDensityCandidateCircle f hf r (θ : AddCircle (2 * Real.pi)) =
      polarGraphAbsSecondFundamentalDensityCandidate f r θ (hf.contDiffAt) := by
  exact (show Function.Periodic (fun θ ↦
      polarGraphAbsSecondFundamentalDensityCandidate f r θ (hf.contDiffAt)) (2 * Real.pi) by
    intro φ
    exact polarGraphAbsSecondFundamentalDensityCandidate_add_two_pi hf r φ).lift_coe θ

/-- The jointly radial/angular version of the descended coordinate density candidate.  It is
only a function on the coordinate product with the actual angular quotient, not a surface
curvature density or induced-area integrand. -/
noncomputable def polarGraphAbsSecondFundamentalDensityCandidateCircleUncurried
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ℝ × AddCircle (2 * Real.pi) → ℝ :=
  fun p ↦ polarGraphAbsSecondFundamentalDensityCandidateCircle f hf p.1 p.2

/-- The jointly descended coordinate density candidate is continuous on positive radius.  The
proof uses only the open angular quotient map and the already-proved continuity of its real
periodic lift; it does not construct a graph area measure or identify intrinsic curvature. -/
theorem continuousOn_polarGraphAbsSecondFundamentalDensityCandidateCircleUncurried
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContinuousOn (polarGraphAbsSecondFundamentalDensityCandidateCircleUncurried f hf)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  let q : ℝ × ℝ → ℝ × AddCircle (2 * Real.pi) :=
    Prod.map (id : ℝ → ℝ) (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi))
  have hq : Topology.IsQuotientMap q :=
    (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    isOpen_Ioi.prod isOpen_univ
  rw [hq.continuousOn_isOpen_iff hopen]
  have hcont := continuousOn_polarGraphAbsSecondFundamentalDensityCandidate hf
  convert hcont using 1
  · ext p
    simp only [q, Function.comp_apply,
      polarGraphAbsSecondFundamentalDensityCandidateCircleUncurried]
    exact polarGraphAbsSecondFundamentalDensityCandidateCircle_coe hf p.1 p.2
  · ext p
    change (0 < p.1 ∧ (p.2 : AddCircle (2 * Real.pi)) ∈ Set.univ) ↔
      (0 < p.1 ∧ p.2 ∈ Set.univ)
    simp

/-- The jointly descended candidate is strongly measurable for exterior radial coordinate
measure times the standard circle volume.  This is still a coordinate-product measure, not an
induced graph-area measure. -/
theorem aestronglyMeasurable_polarGraphAbsSecondFundamentalDensityCandidateCircleUncurried
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    AEStronglyMeasurable (polarGraphAbsSecondFundamentalDensityCandidateCircleUncurried f hf)
      ((volume.restrict (Set.Ioi 1)).prod volume) := by
  have hmeas : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hstrong := continuousOn_polarGraphAbsSecondFundamentalDensityCandidateCircleUncurried hf
    |>.aestronglyMeasurable hmeas (μ := volume.prod volume)
  rw [← Measure.prod_restrict] at hstrong
  simpa only [Measure.restrict_univ] using hstrong.mono_measure
    (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1)) le_rfl) le_rfl)

/-- At every positive radius, the descended coordinate density candidate is continuous on the
actual compact angular quotient.  This remains a coordinate-level statement, not an induced-area
or finite-total-curvature result. -/
theorem continuous_polarGraphAbsSecondFundamentalDensityCandidateCircle
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    Continuous (polarGraphAbsSecondFundamentalDensityCandidateCircle f hf r) := by
  apply continuous_coinduced_dom.mpr
  have hcont : Continuous (fun θ : ℝ ↦
      polarGraphAbsSecondFundamentalDensityCandidate f r θ (hf.contDiffAt)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hmem : (r, θ) ∈ Set.Ioi 0 ×ˢ (Set.univ : Set ℝ) := ⟨hr, Set.mem_univ θ⟩
    have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
      isOpen_Ioi.prod isOpen_univ
    have hpoint := (continuousOn_polarGraphAbsSecondFundamentalDensityCandidate hf).continuousAt
      (hopen.mem_nhds hmem)
    exact hpoint.comp (continuousAt_const.prodMk continuousAt_id)
  have hpull : polarGraphAbsSecondFundamentalDensityCandidateCircle f hf r ∘
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
        ℝ → AddCircle (2 * Real.pi)) = fun θ ↦
      polarGraphAbsSecondFundamentalDensityCandidate f r θ (hf.contDiffAt) := by
    funext θ
    change polarGraphAbsSecondFundamentalDensityCandidateCircle f hf r
      (θ : AddCircle (2 * Real.pi)) = _
    exact polarGraphAbsSecondFundamentalDensityCandidateCircle_coe hf r θ
  change Continuous (polarGraphAbsSecondFundamentalDensityCandidateCircle f hf r ∘
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
      ℝ → AddCircle (2 * Real.pi)))
  rw [hpull]
  exact hcont

/-- The continuous-map carrier of the descended coordinate density candidate at a positive
radius.  It is a Haar-circle function only; it does not identify Haar measure with graph area. -/
noncomputable def polarGraphAbsSecondFundamentalDensityCandidateCircleContinuous
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨polarGraphAbsSecondFundamentalDensityCandidateCircle f hf r,
    continuous_polarGraphAbsSecondFundamentalDensityCandidateCircle hf hr⟩

/-- The Haar-`L²` carrier of the descended coordinate density candidate at a fixed positive
radius.  Compact-circle integrability here remains separate from the polar coordinate-product
integral and from any induced graph area measure. -/
noncomputable def polarGraphAbsSecondFundamentalDensityCandidateCircleLp
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    Lp ℝ 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) ℝ
    (polarGraphAbsSecondFundamentalDensityCandidateCircleContinuous f hf hr)

/-- The Haar-`L²` carrier has the descended coordinate density as its almost-everywhere
representative.  This is not a curvature-density or graph-area assertion. -/
theorem coeFn_polarGraphAbsSecondFundamentalDensityCandidateCircleLp
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    (polarGraphAbsSecondFundamentalDensityCandidateCircleLp f hf hr :
      AddCircle (2 * Real.pi) → ℝ) =ᵐ[
        @AddCircle.haarAddCircle (2 * Real.pi) inferInstance]
      polarGraphAbsSecondFundamentalDensityCandidateCircle f hf r := by
  simpa only [polarGraphAbsSecondFundamentalDensityCandidateCircleLp,
    polarGraphAbsSecondFundamentalDensityCandidateCircleContinuous, ContinuousMap.coe_mk] using
    ContinuousMap.coeFn_toLp (p := 2)
      (μ := @AddCircle.haarAddCircle (2 * Real.pi) inferInstance) (𝕜 := ℝ)
      (polarGraphAbsSecondFundamentalDensityCandidateCircleContinuous f hf hr)

/-- At a positive radius, the descended coordinate density candidate is Haar-integrable on the
compact angular circle.  This does not relate that Haar integral to the polar coordinate-product
integral or to an induced graph-area integral. -/
theorem integrable_polarGraphAbsSecondFundamentalDensityCandidateCircle
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    Integrable (polarGraphAbsSecondFundamentalDensityCandidateCircle f hf r)
      (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance) :=
  (continuous_polarGraphAbsSecondFundamentalDensityCandidateCircle hf hr).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The angular coordinate integral on any one period is exactly the integral of the descended
candidate against the standard (unnormalized) circle volume.  This is only the quotient
fundamental-domain identity; it does not identify either measure with graph area. -/
theorem intervalIntegral_polarGraphAbsSecondFundamentalDensityCandidateCircle_preimage
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (r t : ℝ) :
    ∫ θ in t..t + 2 * Real.pi,
      polarGraphAbsSecondFundamentalDensityCandidate f r θ (hf.contDiffAt) =
      ∫ θ : AddCircle (2 * Real.pi),
        polarGraphAbsSecondFundamentalDensityCandidateCircle f hf r θ := by
  simpa only [polarGraphAbsSecondFundamentalDensityCandidateCircle_coe] using
    AddCircle.intervalIntegral_preimage (2 * Real.pi) t
      (polarGraphAbsSecondFundamentalDensityCandidateCircle f hf r)

/-- Haar measure on the actual angular quotient is the normalized one-period coordinate
integral of the descended candidate.  The normalization is `1 / (2π)`; this theorem does not
perform a radial integration or construct an induced graph-area measure. -/
theorem integral_haar_polarGraphAbsSecondFundamentalDensityCandidateCircle_eq
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (r t : ℝ) :
    ∫ θ : AddCircle (2 * Real.pi),
      polarGraphAbsSecondFundamentalDensityCandidateCircle f hf r θ
        ∂@AddCircle.haarAddCircle (2 * Real.pi) inferInstance =
      (2 * Real.pi)⁻¹ • ∫ θ in t..t + 2 * Real.pi,
        polarGraphAbsSecondFundamentalDensityCandidate f r θ (hf.contDiffAt) := by
  rw [AddCircle.integral_haarAddCircle,
    ← intervalIntegral_polarGraphAbsSecondFundamentalDensityCandidateCircle_preimage hf r t]

/-- The product of an exterior radial coordinate measure with one angular fundamental domain
is carried measure-preservingly to the radial-coordinate times standard circle-volume measure.
This is solely a polar-coordinate quotient transport: the target is not an induced graph-area
measure, and this theorem says nothing about Gaussian curvature. -/
theorem measurePreserving_polarAngleQuotient (t : ℝ) :
    MeasurePreserving
      (Prod.map (id : ℝ → ℝ) (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)))
      ((volume.restrict (Set.Ioi 1)).prod
        (volume.restrict (Set.Ioc t (t + 2 * Real.pi))))
      ((volume.restrict (Set.Ioi 1)).prod volume) := by
  simpa only [Prod.map_apply, id_eq] using
    (MeasurePreserving.id (volume.restrict (Set.Ioi 1))).prod
      (AddCircle.measurePreserving_mk (2 * Real.pi) t)

/-- On every exterior polar strip, the continuous coordinate density candidate is strongly
measurable for the actual restricted product Lebesgue measure.  This uses only the coordinate
product measure and the proved continuity on positive radii; it does not identify the candidate
with curvature, construct an induced graph measure, or prove finite total curvature. -/
theorem aestronglyMeasurable_polarGraphAbsSecondFundamentalDensityCandidate_polarStrip
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (θ₀ θ₁ : ℝ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      polarGraphAbsSecondFundamentalDensityCandidate f p.1 p.2 (hf.contDiffAt))
      ((volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁))) := by
  have hmeas : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hcont := continuousOn_polarGraphAbsSecondFundamentalDensityCandidate hf
  have hstrong := hcont.aestronglyMeasurable hmeas (μ := volume.prod volume)
  rw [Measure.prod_restrict]
  exact hstrong.mono_measure
    (Measure.restrict_mono
      (Set.prod_mono (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
        (show Set.Icc θ₀ θ₁ ⊆ (Set.univ : Set ℝ) from Set.subset_univ _)) le_rfl)

/-- The polar density candidate is nonnegative wherever the polar radius is positive. -/
theorem polarGraphAbsSecondFundamentalDensityCandidate_nonneg
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ)
    (hf : ContDiffAt ℝ 2 f (polarBase r θ)) :
    0 ≤ polarGraphAbsSecondFundamentalDensityCandidate f r θ hf := by
  exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Four source-shaped polar component bounds give the exact inverse-cubic determinant rate.
This is scalar algebra only; the next specialized theorem feeds it the actual parametrized graph
second-fundamental coefficients. -/
theorem abs_sub_mul_mul_le_div_sq
    {a b c d A B C D r : ℝ} (hr : 0 < r)
    (ha : |a| ≤ A / r ^ 2) (hb : |b| ≤ C)
    (hc : |c| ≤ B / r) (hd : |d| ≤ D / r) :
    |a * b - c * d| ≤ (A * C + B * D) / r ^ 2 := by
  have hA : 0 ≤ A / r ^ 2 := (abs_nonneg a).trans ha
  have hB : 0 ≤ B / r := (abs_nonneg c).trans hc
  have hC : 0 ≤ C := (abs_nonneg b).trans hb
  have hD : 0 ≤ D / r := (abs_nonneg d).trans hd
  calc
    |a * b - c * d| = |a * b + -(c * d)| := by rw [sub_eq_add_neg]
    _ ≤ |a * b| + |-(c * d)| := abs_add_le _ _
    _ = |a| * |b| + |c| * |d| := by rw [abs_neg, abs_mul, abs_mul]
    _ ≤ (A / r ^ 2) * C + (B / r) * (D / r) := by
      gcongr
    _ = (A * C + B * D) / r ^ 2 := by field_simp [ne_of_gt hr]

/-- The exact polar graph density candidate has inverse-cubic decay from four displayed bounds
on the actual parametrized second-fundamental coefficients.  This consumes neither a curvature
identity nor an induced area measure, so it is not yet a finite-total-curvature theorem. -/
theorem polarGraphAbsSecondFundamentalDensityCandidate_le_of_component_bounds
    (f : WithLp 2 (ℝ × ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (hf : ContDiffAt ℝ 2 f (polarBase r θ)) {A B C D : ℝ}
    (hrr : |graphParametricSecondFundamentalForm f (polarBase r θ) hf
        ![polarRadial θ, polarRadial θ]| ≤ A / r ^ 2)
    (hθθ : |graphParametricSecondFundamentalForm f (polarBase r θ) hf
        ![polarAngular r θ, polarAngular r θ]| ≤ C)
    (hrθ : |graphParametricSecondFundamentalForm f (polarBase r θ) hf
        ![polarRadial θ, polarAngular r θ]| ≤ B / r)
    (hθr : |graphParametricSecondFundamentalForm f (polarBase r θ) hf
        ![polarAngular r θ, polarRadial θ]| ≤ D / r) :
    polarGraphAbsSecondFundamentalDensityCandidate f r θ hf ≤
      (A * C + B * D) / r ^ 3 := by
  have hnum : |polarGraphSecondFundamentalDet f r θ hf| ≤ (A * C + B * D) / r ^ 2 := by
    simpa [polarGraphSecondFundamentalDet] using
      abs_sub_mul_mul_le_div_sq hr hrr hθθ hrθ hθr
  have hden : r ≤ Real.sqrt (polarGraphMetricDet (fderiv ℝ f (polarBase r θ)) r θ) := by
    change r ≤ Real.sqrt (graphPullbackMetric (fderiv ℝ f (polarBase r θ))
        (polarRadial θ) (polarRadial θ) *
      graphPullbackMetric (fderiv ℝ f (polarBase r θ))
        (polarAngular r θ) (polarAngular r θ) -
      graphPullbackMetric (fderiv ℝ f (polarBase r θ))
        (polarRadial θ) (polarAngular r θ) ^ 2)
    exact le_sqrt_graphPullbackMetric_polar_det (fderiv ℝ f (polarBase r θ)) r θ hr.le
  calc
    polarGraphAbsSecondFundamentalDensityCandidate f r θ hf =
        |polarGraphSecondFundamentalDet f r θ hf| /
          Real.sqrt (polarGraphMetricDet (fderiv ℝ f (polarBase r θ)) r θ) := rfl
    _ ≤ |polarGraphSecondFundamentalDet f r θ hf| / r :=
      div_le_div_of_nonneg_left (abs_nonneg _) hr hden
    _ ≤ ((A * C + B * D) / r ^ 2) / r :=
      div_le_div_of_nonneg_right hnum hr.le
    _ = (A * C + B * D) / r ^ 3 := by field_simp [ne_of_gt hr]

/-- The literal Cartesian residual-Hessian envelope reaches the exact polar density candidate
once its displayed inverse-square rate is supplied.  This is still only a conditional coordinate
density estimate: it neither proves the source residual rate nor identifies the candidate with
Gauss curvature times an induced area measure. -/
theorem polarGraphAbsSecondFundamentalDensityCandidate_le_of_cartesianRegularResidual_hessian_envelope
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R K : ℝ} {C : ℝ × ℝ} {r θ : ℝ}
    (hr : 0 < r) (hf : ContDiffAt ℝ 2 f (polarBase r θ))
    (hresidual : ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4)
    (henvelope : cartesianRegularSecondFundamentalEnvelope a R C r ≤ K / r ^ 2) :
    polarGraphAbsSecondFundamentalDensityCandidate f r θ hf ≤ 2 * K ^ 2 / r ^ 3 := by
  rcases graphParametricSecondFundamentalForm_polar_component_bounds_of_cartesianRegularResidual_hessian_envelope
    hr hf hresidual henvelope with ⟨hrr, hθθ, hrθ, hθr⟩
  calc
    polarGraphAbsSecondFundamentalDensityCandidate f r θ hf ≤
        (K * K + K * K) / r ^ 3 :=
      polarGraphAbsSecondFundamentalDensityCandidate_le_of_component_bounds f hr θ hf hrr hθθ hrθ hθr
    _ = 2 * K ^ 2 / r ^ 3 := by ring

/-- On the exterior `r ≥ 1`, a nonnegative uniform Cartesian `O(r⁻⁴)` residual-Hessian
hypothesis yields the exact inverse-cubic bound for the graph coordinate density candidate.
This is a fully compiled pointwise consequence of that *supplied* analytic premise, but remains
neither a proof of the premise nor a Gauss-curvature, induced-measure, or finite-total-curvature
theorem. -/
theorem polarGraphAbsSecondFundamentalDensityCandidate_le_of_cartesianRegularResidual_hessian_bound
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} {r θ : ℝ}
    (hr : 1 ≤ r) (hR : 0 ≤ R) (hf : ContDiffAt ℝ 2 f (polarBase r θ))
    (hresidual : ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4) :
    polarGraphAbsSecondFundamentalDensityCandidate f r θ hf ≤
      2 * (R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) ^ 2 / r ^ 3 := by
  exact polarGraphAbsSecondFundamentalDensityCandidate_le_of_cartesianRegularResidual_hessian_envelope
    (lt_of_lt_of_le zero_lt_one hr) hf hresidual
      (cartesianRegularSecondFundamentalEnvelope_le_inverse_square a R C hr hR)

/-- An operator-norm estimate for the Cartesian residual Hessian supplies the directional estimate
required by the graph curvature consumer.  This is the natural finite-dimensional reading of a
differentiated `O(r⁻⁴)` remainder; it remains an explicit hypothesis and does not prove the
regular-end estimate from minimal-surface theory. -/
theorem polarGraphAbsSecondFundamentalDensityCandidate_le_of_cartesianRegularResidual_hessian_opNorm_bound
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} {r θ : ℝ}
    (hr : 1 ≤ r) (hR : 0 ≤ R) (hf : ContDiffAt ℝ 2 f (polarBase r θ))
    (hresidual : ‖iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C)
        (polarBase r θ)‖ ≤ R / r ^ 4) :
    polarGraphAbsSecondFundamentalDensityCandidate f r θ hf ≤
      2 * (R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) ^ 2 / r ^ 3 := by
  apply polarGraphAbsSecondFundamentalDensityCandidate_le_of_cartesianRegularResidual_hessian_bound
    hr hR hf
  intro m
  have hm := (iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C)
    (polarBase r θ)).le_opNorm m
  rw [Real.norm_eq_abs] at hm
  rw [Fin.prod_univ_two] at hm
  have hRnonneg : 0 ≤ R / r ^ 4 := by positivity
  calc
    |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        ‖iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ)‖ *
          ‖m 0‖ * ‖m 1‖ := by simpa [mul_assoc] using hm
    _ ≤ (R / r ^ 4) * ‖m 0‖ * ‖m 1‖ := by
      gcongr
    _ = R * ‖m 0‖ * ‖m 1‖ / r ^ 4 := by ring

/-- Under the explicit uniform Cartesian residual-Hessian estimate, the named coordinate density
candidate is integrable on every exterior polar strip.  This is an ordinary coordinate-product
integral only: it does not turn the candidate into `|K| dA`, supply a graph area formula, or
prove finite total curvature. -/
theorem integrable_polarGraphAbsSecondFundamentalDensityCandidate_polarStrip
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} (hf : ContDiff ℝ 2 f)
    (hR : 0 ≤ R) (θ₀ θ₁ : ℝ)
    (hresidual : ∀ {r θ : ℝ}, 1 ≤ r → ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4) :
    Integrable (fun p : ℝ × ℝ ↦
      polarGraphAbsSecondFundamentalDensityCandidate f p.1 p.2 (hf.contDiffAt))
      ((volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁))) := by
  let K : ℝ := 2 * (R + 3 * |a| + 14 * ‖cartesianDipoleCoefficient C‖) ^ 2
  have henv := integrable_rpow_neg_three_fst_polarStrip θ₀ θ₁
  have hmeas := aestronglyMeasurable_polarGraphAbsSecondFundamentalDensityCandidate_polarStrip hf θ₀ θ₁
  rw [Measure.prod_restrict] at henv hmeas ⊢
  refine henv.const_mul K |>.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Icc)] with p hp
  have hbound := polarGraphAbsSecondFundamentalDensityCandidate_le_of_cartesianRegularResidual_hessian_bound
    (a := a) (b := b) (C := C) (θ := p.2) hp.1.le hR
      (hf.contDiffAt) (hresidual (θ := p.2) hp.1.le)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (polarGraphAbsSecondFundamentalDensityCandidate_nonneg f p.1 p.2 (hf.contDiffAt))]
  calc
    polarGraphAbsSecondFundamentalDensityCandidate f p.1 p.2 (hf.contDiffAt) ≤ K / p.1 ^ 3 := hbound
    _ = K * p.1 ^ (-3 : ℝ) := by
      rw [Real.rpow_neg (le_of_lt (lt_of_lt_of_le zero_lt_one hp.1.le)), div_eq_mul_inv]
      rw [show p.1 ^ (3 : ℝ) = p.1 ^ (3 : ℕ) by exact Real.rpow_natCast p.1 3]

/-- The same polar-strip integrability follows directly from an operator-norm estimate on the
Cartesian residual Hessian.  This is the integral-level consumer of the natural differentiated
remainder hypothesis; it remains a coordinate candidate result and not intrinsic total curvature.
-/
theorem integrable_polarGraphAbsSecondFundamentalDensityCandidate_polarStrip_of_hessian_opNorm_bound
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} (hf : ContDiff ℝ 2 f)
    (hR : 0 ≤ R) (θ₀ θ₁ : ℝ)
    (hresidual : ∀ {r θ : ℝ}, 1 ≤ r →
      ‖iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ)‖ ≤
        R / r ^ 4) :
    Integrable (fun p : ℝ × ℝ ↦
      polarGraphAbsSecondFundamentalDensityCandidate f p.1 p.2 (hf.contDiffAt))
      ((volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁))) := by
  apply integrable_polarGraphAbsSecondFundamentalDensityCandidate_polarStrip
    (a := a) (b := b) (C := C) hf hR θ₀ θ₁
  intro r θ hr m
  have hm := (iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C)
    (polarBase r θ)).le_opNorm m
  rw [Real.norm_eq_abs] at hm
  rw [Fin.prod_univ_two] at hm
  calc
    |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        ‖iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ)‖ *
          ‖m 0‖ * ‖m 1‖ := by simpa [mul_assoc] using hm
    _ ≤ (R / r ^ 4) * ‖m 0‖ * ‖m 1‖ := by
      gcongr
      exact hresidual hr
    _ = R * ‖m 0‖ * ‖m 1‖ / r ^ 4 := by ring

/-- The explicit residual-Hessian premise makes the coordinate curvature-area integrand
`|K_coord| * area_coord` integrable on every exterior polar strip.  This is an exact coordinate
determinant consequence, not an intrinsic curvature or induced-area measure theorem. -/
theorem integrable_abs_coordinateGaussian_mul_areaDensity_polarStrip
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} (hf : ContDiff ℝ 2 f)
    (hR : 0 ≤ R) (θ₀ θ₁ : ℝ)
    (hresidual : ∀ {r θ : ℝ}, 1 ≤ r → ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4) :
    Integrable (fun p : ℝ × ℝ ↦
      |polarGraphCoordinateGaussianCurvatureCandidate f p.1 p.2 (hf.contDiffAt)| *
        polarGraphCoordinateAreaDensity f p.1 p.2)
      ((volume.restrict (Set.Ioi 1)).prod (volume.restrict (Set.Icc θ₀ θ₁))) := by
  have hstrip := integrable_polarGraphAbsSecondFundamentalDensityCandidate_polarStrip
    (a := a) (b := b) (C := C) hf hR θ₀ θ₁ hresidual
  rw [Measure.prod_restrict] at hstrip ⊢
  refine hstrip.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Icc)] with p hp
  exact polarGraphAbsSecondFundamentalDensityCandidate_eq_abs_coordinateGaussian_mul_areaDensity
    f (lt_of_lt_of_le zero_lt_one hp.1.le) p.2 (hf.contDiffAt)

/-- Under the explicit residual-Hessian premise, the absolute coordinate curvature candidate is
integrable for the explicitly defined coordinate area measure on an exterior polar strip.  This
is a `withDensity` reformulation of the proved coordinate determinant integral only; it does not
identify the measure or curvature candidate with intrinsic graph geometry. -/
theorem integrable_abs_coordinateGaussian_for_coordinateAreaMeasureOn
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} (hf : ContDiff ℝ 2 f)
    (hR : 0 ≤ R) (θ₀ θ₁ : ℝ)
    (hresidual : ∀ {r θ : ℝ}, 1 ≤ r → ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4) :
    Integrable (fun p : ℝ × ℝ ↦
      |polarGraphCoordinateGaussianCurvatureCandidate f p.1 p.2 (hf.contDiffAt)|)
      (polarGraphCoordinateAreaMeasureOn f θ₀ θ₁) := by
  unfold polarGraphCoordinateAreaMeasureOn
  rw [integrable_withDensity_iff_integrable_smul₀
    (aestronglyMeasurable_polarGraphCoordinateAreaDensityNNReal_polarStrip hf θ₀ θ₁).aemeasurable]
  have hcurv := integrable_abs_coordinateGaussian_mul_areaDensity_polarStrip
    (a := a) (b := b) (C := C) hf hR θ₀ θ₁ hresidual
  refine hcurv.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [polarGraphCoordinateAreaDensityNNReal, NNReal.smul_def]
  have hdens : 0 ≤ polarGraphCoordinateAreaDensity f p.1 p.2 := by
    unfold polarGraphCoordinateAreaDensity
    exact Real.sqrt_nonneg _
  rw [Real.coe_toNNReal _ hdens]
  simp [mul_comm]

/- This is the first finite-total-curvature-shaped consumer of the missing area formula.  The
ambient representative and its exact pullback to the coordinate Gaussian-curvature candidate are
kept as explicit inputs; neither intrinsic curvature nor the nonlinear area formula is inferred. -/
theorem integrable_ambient_curvature_of_polarGraphAreaFormula_of_pullback_eq_coordinateCandidate
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} (hf : ContDiff ℝ 2 f)
    (hR : 0 ≤ R) (θ₀ θ₁ : ℝ)
    (hresidual : ∀ {r θ : ℝ}, 1 ≤ r → ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4)
    {g : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) → ℝ} (hg : Measurable g)
    (hpullback : ∀ p : ℝ × ℝ,
      g (polarGraphMap f p) =
        |polarGraphCoordinateGaussianCurvatureCandidate f p.1 p.2 (hf.contDiffAt)|)
    (harea : polarGraphCoordinateAreaMeasureOnAmbient f θ₀ θ₁ =
      μHE[2].restrict (Set.range (polarGraphMap f))) :
    Integrable g (μHE[2].restrict (Set.range (polarGraphMap f))) := by
  have hcoord : Integrable
      (fun p : ℝ × ℝ ↦
        |polarGraphCoordinateGaussianCurvatureCandidate f p.1 p.2 (hf.contDiffAt)|)
      (polarGraphCoordinateAreaMeasureOn f θ₀ θ₁) :=
    integrable_abs_coordinateGaussian_for_coordinateAreaMeasureOn
      (a := a) (b := b) (C := C) hf hR θ₀ θ₁ hresidual
  have hcomp : Integrable (g ∘ polarGraphMap f)
      (polarGraphCoordinateAreaMeasureOn f θ₀ θ₁) := by
    refine hcoord.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    simpa only [Function.comp_apply] using (hpullback p).symm
  exact (integrable_euclideanHausdorff_restrict_range_iff_of_polarGraphAreaFormula
    (f := f) hf.continuous θ₀ θ₁ hg harea).2 hcomp

/-- Under the explicit Cartesian residual-Hessian premise, the descended coordinate density
candidate is integrable for exterior radial coordinate measure times standard circle volume.
This transfers only the already-proved coordinate-product integral through the angular quotient;
it neither constructs an induced graph-area measure nor proves finite total curvature. -/
theorem integrable_polarGraphAbsSecondFundamentalDensityCandidateCircleUncurried_polarStrip
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b R : ℝ} {C : ℝ × ℝ} (hf : ContDiff ℝ 2 f)
    (hR : 0 ≤ R) (t : ℝ)
    (hresidual : ∀ {r θ : ℝ}, 1 ≤ r → ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) (polarBase r θ) m| ≤
        R * ‖m 0‖ * ‖m 1‖ / r ^ 4) :
    Integrable (polarGraphAbsSecondFundamentalDensityCandidateCircleUncurried f hf)
      ((volume.restrict (Set.Ioi 1)).prod volume) := by
  have hstrip := integrable_polarGraphAbsSecondFundamentalDensityCandidate_polarStrip
    (a := a) (b := b) (C := C) hf hR t (t + 2 * Real.pi) hresidual
  have hsource : Integrable (fun p : ℝ × ℝ ↦
      polarGraphAbsSecondFundamentalDensityCandidate f p.1 p.2 (hf.contDiffAt))
      ((volume.restrict (Set.Ioi 1)).prod
        (volume.restrict (Set.Ioc t (t + 2 * Real.pi)))) :=
    hstrip.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (by
        intro θ hθ
        exact ⟨hθ.1.le, hθ.2⟩) le_rfl))
  have hcomp : polarGraphAbsSecondFundamentalDensityCandidateCircleUncurried f hf ∘
      (Prod.map (id : ℝ → ℝ) (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi))) =
      fun p : ℝ × ℝ ↦
        polarGraphAbsSecondFundamentalDensityCandidate f p.1 p.2 (hf.contDiffAt) := by
    funext p
    change polarGraphAbsSecondFundamentalDensityCandidateCircle f hf p.1
      (p.2 : AddCircle (2 * Real.pi)) = _
    exact polarGraphAbsSecondFundamentalDensityCandidateCircle_coe hf p.1 p.2
  apply (measurePreserving_polarAngleQuotient t).integrable_comp
    (aestronglyMeasurable_polarGraphAbsSecondFundamentalDensityCandidateCircleUncurried hf) |>.mp
  rw [hcomp]
  exact hsource

/-- The differentiated regular-end bounds also give an explicit upper bound for the polar graph
area-density candidate.  This is a square-root of a pointwise determinant estimate, not an
induced area-measure or weighted-integrability statement. -/
theorem sqrt_graphPullbackMetric_polar_det_le_of_remainders_div_sq_div
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a r θ B C : ℝ) (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hrad : |f' (polarRadial θ) - a / r| ≤ B / r ^ 2)
    (hang : |f' (polarAngular r θ)| ≤ C / r) :
    Real.sqrt (graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
        graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
      graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2) ≤
      Real.sqrt (r ^ 2 * (1 + ((|a| + B) / r) ^ 2) + (C / r) ^ 2) := by
  exact Real.sqrt_le_sqrt
    (graphPullbackMetric_polar_det_le_of_remainders_div_sq_div f' a r θ B C hr hB hrad hang)

/-- The differentiated graph-end remainders give a linear upper bound for the actual polar
coordinate-density candidate.  This is the quantitative density comparison needed before one
can attempt a measure construction; it is not itself an induced measure, a conformal chart, or a
Laplace/harmonicity transfer. -/
theorem sqrt_graphPullbackMetric_polar_det_le_linear_of_remainders_div_sq_div
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a r θ B C : ℝ) (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hrad : |f' (polarRadial θ) - a / r| ≤ B / r ^ 2)
    (hang : |f' (polarAngular r θ)| ≤ C / r) :
    Real.sqrt (graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
        graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
      graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2) ≤
        r * Real.sqrt (1 + (|a| + B) ^ 2 + C ^ 2) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hab0 : 0 ≤ |a| + B := by positivity
  have hab : ((|a| + B) / r) ^ 2 ≤ (|a| + B) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_div, abs_of_nonneg hab0, abs_of_pos hr0] using
      div_le_self hab0 hr
  have hC : (C / r) ^ 2 ≤ C ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_div, abs_of_pos hr0] using div_le_self (abs_nonneg C) hr
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hdet := graphPullbackMetric_polar_det_le_of_remainders_div_sq_div
    f' a r θ B C hr hB hrad hang
  have hbound : graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
        graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
      graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2 ≤
        r ^ 2 * (1 + (|a| + B) ^ 2 + C ^ 2) := by
    nlinarith [sq_nonneg C, sq_nonneg (|a| + B)]
  have hnonneg : 0 ≤ graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
        graphPullbackMetric f' (polarAngular r θ) (polarAngular r θ) -
      graphPullbackMetric f' (polarRadial θ) (polarAngular r θ) ^ 2 := by
    exact le_trans (sq_nonneg r) (sq_le_graphPullbackMetric_polar_det f' r θ)
  have hq : 0 ≤ 1 + (|a| + B) ^ 2 + C ^ 2 := by positivity
  have hsquare : (r * Real.sqrt (1 + (|a| + B) ^ 2 + C ^ 2)) ^ 2 =
      r ^ 2 * (1 + (|a| + B) ^ 2 + C ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hq]
  have hright : 0 ≤ r * Real.sqrt (1 + (|a| + B) ^ 2 + C ^ 2) :=
    mul_nonneg hr0.le (Real.sqrt_nonneg _)
  nlinarith [Real.sq_sqrt hnonneg, Real.sqrt_nonneg
    (1 + (|a| + B) ^ 2 + C ^ 2)]

/-- The polar graph density has the sharp radial normalization in the regular-end regime.
The proof squeezes the exact determinant density between the Euclidean polar density and the
explicit square-root upper bound, whose error tends to zero.  This is still a coordinate metric
asymptotic: it does not identify the density with Hausdorff or induced area and does not construct
a conformal geometric end. -/
theorem tendsto_sqrt_polarGraphMetricDet_div_r_atTop_of_remainders_div_sq_div
    (Df : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a B C : ℝ) (hB : 0 ≤ B)
    (hrad : ∀ᶠ r in Filter.atTop, ∀ θ,
      |Df r θ (polarRadial θ) - a / r| ≤ B / r ^ 2)
    (hang : ∀ᶠ r in Filter.atTop, ∀ θ,
      |Df r θ (polarAngular r θ)| ≤ C / r) :
    ∀ θ, Filter.Tendsto
      (fun r ↦ Real.sqrt (polarGraphMetricDet (Df r θ) r θ) / r)
      Filter.atTop (nhds 1) := by
  have hAdiv : Filter.Tendsto (fun r : ℝ ↦ (|a| + B) / r)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hCdiv : Filter.Tendsto (fun r : ℝ ↦ C / r)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hrpow : Filter.Tendsto (fun r : ℝ ↦ r ^ 2) Filter.atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have herror : Filter.Tendsto (fun r : ℝ ↦ (C / r) ^ 2 / r ^ 2)
      Filter.atTop (nhds 0) :=
    (hCdiv.pow 2).div_atTop hrpow
  have hq : Filter.Tendsto
      (fun r : ℝ ↦ 1 + ((|a| + B) / r) ^ 2 + (C / r) ^ 2 / r ^ 2)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.add (hAdiv.pow 2)).add herror
  have hupper_lim : Filter.Tendsto
      (fun r : ℝ ↦ Real.sqrt (1 + ((|a| + B) / r) ^ 2 + (C / r) ^ 2 / r ^ 2))
      Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hq
  intro θ
  let d : ℝ → ℝ := fun r ↦ Real.sqrt (polarGraphMetricDet (Df r θ) r θ) / r
  let q : ℝ → ℝ := fun r ↦ 1 + ((|a| + B) / r) ^ 2 + (C / r) ^ 2 / r ^ 2
  have hlow : ∀ᶠ r in Filter.atTop, 1 ≤ d r := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hdet := le_sqrt_graphPullbackMetric_polar_det (Df r θ) r θ hr0.le
    dsimp [d]
    exact (le_div_iff₀ hr0).2 (by simpa [polarGraphMetricDet] using hdet)
  have hupp : ∀ᶠ r in Filter.atTop, d r ≤ Real.sqrt (q r) := by
    filter_upwards [hrad, hang, Filter.eventually_ge_atTop (1 : ℝ)] with r hrad_r hang_r hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hupper := sqrt_graphPullbackMetric_polar_det_le_of_remainders_div_sq_div
      (Df r θ) a r θ B C hr hB (hrad_r θ) (hang_r θ)
    have hq_eq : r ^ 2 * q r =
        r ^ 2 * (1 + ((|a| + B) / r) ^ 2) + (C / r) ^ 2 := by
      dsimp [q]
      field_simp [ne_of_gt hr0]
    have hsqrt : Real.sqrt (r ^ 2 * q r) = r * Real.sqrt (q r) := by
      rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
    have hquot : Real.sqrt (polarGraphMetricDet (Df r θ) r θ) / r ≤
        Real.sqrt (q r) := by
      apply (div_le_iff₀ hr0).2
      calc
        Real.sqrt (polarGraphMetricDet (Df r θ) r θ) ≤ Real.sqrt (r ^ 2 * q r) := by
          rw [hq_eq]
          simpa [polarGraphMetricDet] using hupper
        _ = r * Real.sqrt (q r) := hsqrt
        _ = Real.sqrt (q r) * r := by ring
    simpa [d] using hquot
  exact (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ))
    Filter.atTop (nhds 1)).squeeze' hupper_lim hlow hupp

/-- The preceding density limit is uniform in the angular parameter at the level needed for an
eventual tail estimate.  This remains a coordinate metric statement and does not identify the
density with an induced or Hausdorff area measure. -/
theorem eventually_uniform_sqrt_polarGraphMetricDet_div_r_sub_one_lt_of_remainders_div_sq_div
    (Df : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a B C : ℝ) (hB : 0 ≤ B)
    (hrad : ∀ᶠ r in Filter.atTop, ∀ θ,
      |Df r θ (polarRadial θ) - a / r| ≤ B / r ^ 2)
    (hang : ∀ᶠ r in Filter.atTop, ∀ θ,
      |Df r θ (polarAngular r θ)| ≤ C / r) :
    ∀ ε > 0, ∀ᶠ r in Filter.atTop, ∀ θ,
      |Real.sqrt (polarGraphMetricDet (Df r θ) r θ) / r - 1| < ε := by
  have hAdiv : Filter.Tendsto (fun r : ℝ ↦ (|a| + B) / r)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hCdiv : Filter.Tendsto (fun r : ℝ ↦ C / r)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hrpow : Filter.Tendsto (fun r : ℝ ↦ r ^ 2) Filter.atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have herror : Filter.Tendsto (fun r : ℝ ↦ (C / r) ^ 2 / r ^ 2)
      Filter.atTop (nhds 0) :=
    (hCdiv.pow 2).div_atTop hrpow
  let q : ℝ → ℝ := fun r ↦ 1 + ((|a| + B) / r) ^ 2 + (C / r) ^ 2 / r ^ 2
  have hq : Filter.Tendsto q Filter.atTop (nhds 1) := by
    dsimp [q]
    simpa using (tendsto_const_nhds.add (hAdiv.pow 2)).add herror
  have hupper_lim : Filter.Tendsto (fun r : ℝ ↦ Real.sqrt (q r))
      Filter.atTop (nhds 1) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hq
    simpa only [Function.comp_def, Real.sqrt_one] using hsqrt
  intro ε hε
  have hupper_eps : ∀ᶠ r in Filter.atTop, dist (Real.sqrt (q r)) 1 < ε :=
    (Metric.tendsto_nhds.1 hupper_lim) ε hε
  filter_upwards [hrad, hang, hupper_eps, Filter.eventually_ge_atTop (1 : ℝ)] with
      r hrad_r hang_r hupper_r hr θ
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlow : 1 ≤ Real.sqrt (polarGraphMetricDet (Df r θ) r θ) / r := by
    have hdet := le_sqrt_graphPullbackMetric_polar_det (Df r θ) r θ hr0.le
    exact (le_div_iff₀ hr0).2 (by simpa [polarGraphMetricDet] using hdet)
  have hupper := sqrt_graphPullbackMetric_polar_det_le_of_remainders_div_sq_div
    (Df r θ) a r θ B C hr hB (hrad_r θ) (hang_r θ)
  have hq_eq : r ^ 2 * q r =
      r ^ 2 * (1 + ((|a| + B) / r) ^ 2) + (C / r) ^ 2 := by
    dsimp [q]
    field_simp [ne_of_gt hr0]
  have hsqrt : Real.sqrt (r ^ 2 * q r) = r * Real.sqrt (q r) := by
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
  have hratio : Real.sqrt (polarGraphMetricDet (Df r θ) r θ) / r ≤
      Real.sqrt (q r) := by
    apply (div_le_iff₀ hr0).2
    calc
      Real.sqrt (polarGraphMetricDet (Df r θ) r θ) ≤ Real.sqrt (r ^ 2 * q r) := by
        rw [hq_eq]
        simpa [polarGraphMetricDet] using hupper
      _ = r * Real.sqrt (q r) := hsqrt
      _ = Real.sqrt (q r) * r := by ring
  have hnonneg : 0 ≤ Real.sqrt (polarGraphMetricDet (Df r θ) r θ) / r - 1 :=
    sub_nonneg.mpr hlow
  rw [abs_of_nonneg hnonneg]
  calc
    Real.sqrt (polarGraphMetricDet (Df r θ) r θ) / r - 1 ≤ Real.sqrt (q r) - 1 :=
      sub_le_sub_right hratio 1
    _ ≤ |Real.sqrt (q r) - 1| := le_abs_self _
    _ < ε := by simpa [Real.dist_eq] using hupper_r

/-- The uniform coordinate-density estimate can be consumed by the named area-density candidate
when the supplied field is the actual `fderiv` of the height.  No regular-end or area-formula
identification is introduced by this specialization. -/
theorem eventually_uniform_polarGraphCoordinateAreaDensity_div_r_sub_one_lt_of_fderiv_remainders_div_sq_div
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (a B C : ℝ) (hB : 0 ≤ B)
    (hrad : ∀ᶠ r in Filter.atTop, ∀ θ,
      |fderiv ℝ f (polarBase r θ) (polarRadial θ) - a / r| ≤ B / r ^ 2)
    (hang : ∀ᶠ r in Filter.atTop, ∀ θ,
      |fderiv ℝ f (polarBase r θ) (polarAngular r θ)| ≤ C / r) :
    ∀ ε > 0, ∀ᶠ r in Filter.atTop, ∀ θ,
      |polarGraphCoordinateAreaDensity f r θ / r - 1| < ε := by
  simpa only [polarGraphCoordinateAreaDensity] using
    (eventually_uniform_sqrt_polarGraphMetricDet_div_r_sub_one_lt_of_remainders_div_sq_div
      (fun r θ ↦ fderiv ℝ f (polarBase r θ)) a B C hB hrad hang)

/-- The named coordinate-area density has the corresponding fixed-angle limit.  This is an
analytic consequence of the uniform coordinate estimate, not a geometric area statement. -/
theorem tendsto_polarGraphCoordinateAreaDensity_div_r_atTop_of_fderiv_remainders_div_sq_div
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (a B C : ℝ) (hB : 0 ≤ B)
    (hrad : ∀ᶠ r in Filter.atTop, ∀ θ,
      |fderiv ℝ f (polarBase r θ) (polarRadial θ) - a / r| ≤ B / r ^ 2)
    (hang : ∀ᶠ r in Filter.atTop, ∀ θ,
      |fderiv ℝ f (polarBase r θ) (polarAngular r θ)| ≤ C / r) (θ : ℝ) :
    Filter.Tendsto (fun r ↦ polarGraphCoordinateAreaDensity f r θ / r)
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_uniform_polarGraphCoordinateAreaDensity_div_r_sub_one_lt_of_fderiv_remainders_div_sq_div
      f a B C hB hrad hang ε hε] with r hr
  simpa [Real.dist_eq] using hr θ

/-- A literal Cartesian regular-end residual with the paper's `|X|⁻³` derivative rate gives an
eventual linear bound for the actual polar coordinate-density candidate.  This is a graph-side
measure-comparison precursor only: it does not construct an induced measure, prove a conformal
coordinate, or transfer a harmonic equation. -/
theorem eventually_sqrt_graphPullbackMetric_polar_det_le_linear_of_literalCartesianRegularResidual
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (Df DR : ℝ → ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (a b A : ℝ) (C : ℝ × ℝ)
    (hA : 0 ≤ A)
    (hDf : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt f (Df r θ) (polarBase r θ))
    (hDR : ∀ᶠ r in Filter.atTop, ∀ θ,
      HasFDerivAt (cartesianRegularResidual f a b C) (DR r θ) (polarBase r θ))
    (hDRbound : ∀ᶠ r in Filter.atTop, ∀ θ, ‖DR r θ‖ ≤ A / r ^ 3) :
    ∀ᶠ r in Filter.atTop, 1 ≤ r ∧ ∀ θ,
      Real.sqrt (graphPullbackMetric (Df r θ) (polarRadial θ) (polarRadial θ) *
          graphPullbackMetric (Df r θ) (polarAngular r θ) (polarAngular r θ) -
        graphPullbackMetric (Df r θ) (polarRadial θ) (polarAngular r θ) ^ 2) ≤
        r * Real.sqrt (1 + (|a| + (A + |C.1| + |C.2|)) ^ 2 +
          (A + |C.1| + |C.2|) ^ 2) := by
  filter_upwards [hDf, hDR, hDRbound, Filter.eventually_ge_atTop (1 : ℝ)] with
      r hDf_r hDR_r hDRbound_r hr
  refine ⟨hr, fun θ ↦ ?_⟩
  exact sqrt_graphPullbackMetric_polar_det_le_linear_of_remainders_div_sq_div
    (Df r θ) a r θ (A + |C.1| + |C.2|) (A + |C.1| + |C.2|) hr (by positivity)
    (abs_radial_deriv_sub_log_le_of_literalCartesianRegularResidual hr hA
      (hDf_r θ) (hDR_r θ) (hDRbound_r θ))
    (abs_angular_deriv_le_of_literalCartesianRegularResidual hr hA
      (hDf_r θ) (hDR_r θ) (hDRbound_r θ))

/-- The base tangent vector for the literal logarithmic reparametrization `r = exp t` of a
polar graph chart.  This is the derivative of the coordinate substitution at the level of
directions; it is not a conformal coordinate supplied by the regular-end theorem. -/
def logPolarTangent (t θ : ℝ) (v : ℝ × ℝ) : WithLp 2 (ℝ × ℝ) :=
  (Real.exp t * v.1) • polarRadial θ + v.2 • polarAngular (Real.exp t) θ

/-- The induced graph metric read in the literal logarithmic polar variables.  It is the
pullback along `r = exp t` of the supplied graph metric, not the conformal normal-form metric
of a paper end. -/
def logPolarGraphPullbackMetric (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ)
    (t θ : ℝ) (v w : ℝ × ℝ) : ℝ :=
  graphPullbackMetric f' (logPolarTangent t θ v) (logPolarTangent t θ w)

/-- The longitudinal logarithmic metric coefficient is `exp(2t)` times the polar radial
coefficient.  This exact coordinate identity is a precursor to, but does not establish, the
conformal normal form or transfer the flat Laplace equation. -/
theorem logPolarGraphPullbackMetric_tt
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (t θ : ℝ) :
    logPolarGraphPullbackMetric f' t θ (1, 0) (1, 0) =
      Real.exp (2 * t) * graphPullbackMetric f' (polarRadial θ) (polarRadial θ) := by
  have hexp : Real.exp (2 * t) = (Real.exp t) ^ 2 := by
    rw [show 2 * t = t + t by ring, Real.exp_add]
    ring
  simp only [logPolarGraphPullbackMetric, logPolarTangent, graphPullbackMetric,
    mul_one, zero_smul, add_zero]
  simp only [ContinuousLinearMap.map_smul, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), hexp]
  ring

/-- The mixed logarithmic metric coefficient is `exp t` times the polar mixed coefficient.
This records only the literal coordinate scaling, not conformality. -/
theorem logPolarGraphPullbackMetric_tθ
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (t θ : ℝ) :
    logPolarGraphPullbackMetric f' t θ (1, 0) (0, 1) =
      Real.exp t * graphPullbackMetric f' (polarRadial θ) (polarAngular (Real.exp t) θ) := by
  simp only [logPolarGraphPullbackMetric, logPolarTangent, graphPullbackMetric,
    mul_one, mul_zero, zero_smul, zero_add, add_zero, one_smul]
  rw [ContinuousLinearMap.map_smul, real_inner_smul_left]

/-- The angular logarithmic metric coefficient is exactly the polar angular coefficient at
`r = exp t`.  It is a coordinate identity only and does not make the graph coordinate conformal. -/
theorem logPolarGraphPullbackMetric_θθ
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (t θ : ℝ) :
    logPolarGraphPullbackMetric f' t θ (0, 1) (0, 1) =
      graphPullbackMetric f' (polarAngular (Real.exp t) θ) (polarAngular (Real.exp t) θ) := by
  simp [logPolarGraphPullbackMetric, logPolarTangent]

/-- The literal logarithmic polar coordinates of a graph can be conformal only where the
graph-height differential vanishes in both coordinate directions.  Thus the graph coordinates
themselves cannot be used as the conformal cylinder required by the paper except in the locally
flat case; a separate uniformizing chart is genuinely necessary before transferring the flat
Laplace equation.  This is a pointwise obstruction, not a construction of that chart. -/
theorem logPolarGraphPullbackMetric_conformal_forces_deriv_zero
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (t θ : ℝ)
    (hdiag : logPolarGraphPullbackMetric f' t θ (1, 0) (1, 0) =
      logPolarGraphPullbackMetric f' t θ (0, 1) (0, 1))
    (hmixed : logPolarGraphPullbackMetric f' t θ (1, 0) (0, 1) = 0) :
    f' (polarRadial θ) = 0 ∧ f' (polarAngular (Real.exp t) θ) = 0 := by
  rw [logPolarGraphPullbackMetric_tt, logPolarGraphPullbackMetric_θθ,
    graphPullbackMetric_polar_rr, graphPullbackMetric_polar_θθ] at hdiag
  rw [logPolarGraphPullbackMetric_tθ, graphPullbackMetric_polar_rθ] at hmixed
  have he : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have hprod : f' (polarRadial θ) * f' (polarAngular (Real.exp t) θ) = 0 := by
    exact (mul_eq_zero.mp hmixed).resolve_left he
  have hexp_sq : Real.exp (2 * t) = (Real.exp t) ^ 2 := by
    rw [show 2 * t = t + t by ring, Real.exp_add]
    ring
  rcases mul_eq_zero.mp hprod with hrad | hang
  · refine ⟨hrad, ?_⟩
    rw [hrad] at hdiag
    have : (f' (polarAngular (Real.exp t) θ)) ^ 2 = 0 := by
      rw [hexp_sq] at hdiag
      nlinarith
    exact (sq_eq_zero_iff).mp this
  · refine ⟨?_, hang⟩
    rw [hang] at hdiag
    have hepos : 0 < Real.exp (2 * t) := Real.exp_pos _
    have hsqprod : Real.exp (2 * t) * (f' (polarRadial θ)) ^ 2 = 0 := by
      rw [hexp_sq] at hdiag
      nlinarith
    have : (f' (polarRadial θ)) ^ 2 = 0 :=
      (mul_eq_zero.mp hsqprod).resolve_left (ne_of_gt hepos)
    exact (sq_eq_zero_iff).mp this

/-- The determinant of the literal log-polar graph metric is `exp(2t)` times the determinant
in polar coordinates at `r = exp t`.  This is an exact coordinate scaling fact; it does not
construct an induced measure, a conformal chart, or a transfer of harmonicity. -/
theorem logPolarGraphPullbackMetric_det
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (t θ : ℝ) :
    logPolarGraphPullbackMetric f' t θ (1, 0) (1, 0) *
        logPolarGraphPullbackMetric f' t θ (0, 1) (0, 1) -
      logPolarGraphPullbackMetric f' t θ (1, 0) (0, 1) ^ 2 =
        Real.exp (2 * t) *
          (graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
              graphPullbackMetric f' (polarAngular (Real.exp t) θ)
                (polarAngular (Real.exp t) θ) -
            graphPullbackMetric f' (polarRadial θ) (polarAngular (Real.exp t) θ) ^ 2) := by
  rw [logPolarGraphPullbackMetric_tt, logPolarGraphPullbackMetric_tθ,
    logPolarGraphPullbackMetric_θθ]
  rw [show Real.exp (2 * t) = Real.exp t * Real.exp t by
    rw [show 2 * t = t + t by ring, Real.exp_add]]
  ring

/-- The square-root determinant candidate in literal log-polar variables is exactly `exp t`
times its polar counterpart.  This is only a pointwise coordinate-density identity: it neither
constructs an induced area measure nor proves that these coordinates are conformal or transfer
the flat Laplace equation. -/
theorem sqrt_logPolarGraphPullbackMetric_det
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (t θ : ℝ) :
    Real.sqrt (logPolarGraphPullbackMetric f' t θ (1, 0) (1, 0) *
        logPolarGraphPullbackMetric f' t θ (0, 1) (0, 1) -
      logPolarGraphPullbackMetric f' t θ (1, 0) (0, 1) ^ 2) =
      Real.exp t * Real.sqrt
        (graphPullbackMetric f' (polarRadial θ) (polarRadial θ) *
            graphPullbackMetric f' (polarAngular (Real.exp t) θ)
              (polarAngular (Real.exp t) θ) -
          graphPullbackMetric f' (polarRadial θ) (polarAngular (Real.exp t) θ) ^ 2) := by
  rw [logPolarGraphPullbackMetric_det, Real.sqrt_mul (Real.exp_pos _).le]
  have hsqrt : Real.sqrt (Real.exp (2 * t)) = Real.exp t := by
    rw [← Real.exp_half]
    congr 1
    ring
  rw [hsqrt]

/-- The literal log-polar square-root-determinant candidate is bounded below by the Euclidean
log-polar density `exp (2t)`.  This is a pointwise nondegeneracy statement only; no area measure,
change of variables, conformal normal form, or harmonic transfer is constructed. -/
theorem exp_two_mul_le_sqrt_logPolarGraphPullbackMetric_det
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (t θ : ℝ) :
    Real.exp (2 * t) ≤
      Real.sqrt (logPolarGraphPullbackMetric f' t θ (1, 0) (1, 0) *
          logPolarGraphPullbackMetric f' t θ (0, 1) (0, 1) -
        logPolarGraphPullbackMetric f' t θ (1, 0) (0, 1) ^ 2) := by
  rw [sqrt_logPolarGraphPullbackMetric_det]
  have hpolar := le_sqrt_graphPullbackMetric_polar_det f' (Real.exp t) θ
    (Real.exp_pos t).le
  have hmul := mul_le_mul_of_nonneg_left hpolar (Real.exp_pos t).le
  rw [show Real.exp (2 * t) = Real.exp t * Real.exp t by
    rw [show 2 * t = t + t by ring, Real.exp_add]]
  exact hmul

end SteklovLean.RegularEndGraph
