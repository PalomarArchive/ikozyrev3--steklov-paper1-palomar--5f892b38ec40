module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CoordinateWeightedIntegrability
public import SteklovLean.HuberOssermanGraphCarrier

@[expose] public section

/-!
# Transporting model-end weighted slots to a geometric end

This file isolates the precise remaining geometric seam in the ambient-coordinate weighted
membership argument.  The source is the already proved scalar integrability package on the flat
half-cylinder.  A geometric end chart is represented by an actual homeomorphism onto a specified
subset of the surface.  One exact identity identifies the restriction of the unweighted
Riemannian surface measure with the model conformal-area measure.  The radial identity
`rho(chart(t,theta))=exp t` then produces all three paper weights by `withDensity`; the three
weighted measure identities are theorems, not semantic premises.  The three scalar fields are
also identified under the chart, and integrability on the surface end follows by `Measure.map`.

No integrability or Sobolev-membership statement is accepted as a premise.  The semantic fields of
`GeometricEndTransport` are intentionally separate: a later regular-end theorem must construct
the chart, its one unweighted measure identity, the weight identity, and the three derivative
pullbacks.
The existing graph-cylinder homeomorphism supplies the topological carrier, but currently no
theorem identifies its pushed-forward model measure with induced surface area.
-/

open MeasureTheory Set
open scoped ENNReal Manifold Topology Bundle

noncomputable section

namespace SteklovLean.RegularEndWeightedTransport

open Bundle
open SteklovLean.CoordinateWeightedIntegrability
open SteklovLean.IntrinsicRegularEnd
open SteklovLean.Pointwise

/-- The positive longitudinal half-cylinder underlying the model end. -/
abbrev UnitEndCylinder := Set.Ioi (0 : ℝ) × AddCircle (2 * Real.pi)

/-- Inclusion of the typed positive half-cylinder into the full carrier used by
`EndWeightedSlots`. -/
def unitEndInclusion : UnitEndCylinder → FlatCylinder :=
  fun p ↦ ((p.1 : ℝ), p.2)

/-- The typed half-cylinder inclusion is a measurable embedding. -/
theorem measurableEmbedding_unitEndInclusion : MeasurableEmbedding unitEndInclusion := by
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id

/-- Pull back one of the exact model weighted measures to the typed positive half-cylinder. -/
noncomputable def unitEndWeightedCoordinateMeasure (δ : ℝ) : Measure UnitEndCylinder :=
  Measure.comap unitEndInclusion
    (conformalCylinderWeightedCoordinateMeasure 0 δ modelFactor)

/-- `Measure.map` commutes with adding a pulled-back density along a measurable embedding.
Unlike the usual `lintegral_map` formulation, no measurability of the density is needed because
the embedding version of the change-of-variables theorem accepts an arbitrary integrand. -/
theorem map_withDensity_comp_of_measurableEmbedding
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : MeasurableEmbedding f) (μ : Measure α) (g : β → ENNReal) :
    Measure.map f (μ.withDensity (g ∘ f)) = (Measure.map f μ).withDensity g := by
  ext s hs
  rw [hf.map_apply, withDensity_apply _ (hs.preimage hf.measurable),
    withDensity_apply _ hs]
  rw [← lintegral_indicator hs, hf.lintegral_map]
  rw [← lintegral_indicator (hs.preimage hf.measurable)]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ s <;> simp [hx, Function.comp_def]

/-- On the full model cylinder, every weighted measure is obtained from the unweighted
conformal-area measure by the single radial density `rho^(2*delta)`, with `rho(t,theta)=exp t`.
This is the exact weight dictionary later transported to the geometric end. -/
theorem conformalCylinderWeightedCoordinateMeasure_eq_base_withDensity (δ : ℝ) :
    conformalCylinderWeightedCoordinateMeasure 0 δ modelFactor =
      (conformalCylinderWeightedCoordinateMeasure 0 0 modelFactor).withDensity
        (wt (fun p : FlatCylinder ↦ Real.exp p.1) (2 * δ)) := by
  unfold conformalCylinderWeightedCoordinateMeasure
  have hf : Measurable (fun p : FlatCylinder ↦
      (conformalCylinderCoordinateDensity modelFactor p : ENNReal) *
        ENNReal.ofReal (Real.exp (2 * 0 * p.1))) := by
    change Measurable (fun p : FlatCylinder ↦
      (Real.toNNReal (Real.exp (2 * p.1)) : ENNReal) *
        ENNReal.ofReal (Real.exp (2 * 0 * p.1)))
    fun_prop
  have hg : Measurable (wt (fun p : FlatCylinder ↦ Real.exp p.1) (2 * δ)) :=
    measurable_wt (by fun_prop) _
  rw [← withDensity_mul _ hf hg]
  apply withDensity_congr_ae
  filter_upwards [] with p
  simp only [Pi.mul_apply, wt_apply, conformalCylinderCoordinateDensity, modelFactor,
    ENNReal.ofNNReal_toNNReal]
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  have hzero : ENNReal.ofReal (Real.exp (2 * 0 * p.1)) = 1 := by norm_num
  rw [hzero, mul_one]
  congr 1
  congr 1
  ring

/-- The same base-density identity on the typed positive end.  This theorem is the bridge from
the one unweighted measure premise in `GeometricEndTransport` to all three paper weights. -/
theorem unitEndWeightedCoordinateMeasure_eq_base_withDensity (δ : ℝ) :
    unitEndWeightedCoordinateMeasure δ =
      (unitEndWeightedCoordinateMeasure 0).withDensity
        (wt (fun p : UnitEndCylinder ↦ Real.exp (p.1 : ℝ)) (2 * δ)) := by
  let e : MeasurableEmbedding unitEndInclusion := measurableEmbedding_unitEndInclusion
  apply e.map_injective
  rw [unitEndWeightedCoordinateMeasure, e.map_comap]
  rw [show wt (fun p : UnitEndCylinder ↦ Real.exp (p.1 : ℝ)) (2 * δ) =
      (wt (fun p : FlatCylinder ↦ Real.exp p.1) (2 * δ)) ∘ unitEndInclusion by rfl]
  rw [map_withDensity_comp_of_measurableEmbedding e]
  rw [unitEndWeightedCoordinateMeasure, e.map_comap]
  rw [← restrict_withDensity e.measurableSet_range]
  rw [← conformalCylinderWeightedCoordinateMeasure_eq_base_withDensity]

/-- Integrability on the full model measure restricts to the typed positive end.  This is the
only carrier conversion used below. -/
theorem integrable_comp_unitEndInclusion
    {δ : ℝ} {u : FlatCylinder → ℝ}
    (hu : Integrable u (conformalCylinderWeightedCoordinateMeasure 0 δ modelFactor)) :
    Integrable (u ∘ unitEndInclusion) (unitEndWeightedCoordinateMeasure δ) := by
  let e : MeasurableEmbedding unitEndInclusion := measurableEmbedding_unitEndInclusion
  have hmap : Integrable u
      (Measure.map unitEndInclusion (unitEndWeightedCoordinateMeasure δ)) := by
    rw [unitEndWeightedCoordinateMeasure, e.map_comap]
    exact hu.mono_measure Measure.restrict_le_self
  exact e.integrable_map_iff.mp hmap

/-- The three model slots restricted to the typed positive half-cylinder. -/
structure UnitEndWeightedSlots (δ : ℝ)
    (value gradientNorm hessianNorm : FlatCylinder → ℂ) : Prop where
  value : Integrable (fun p : UnitEndCylinder ↦ ‖value (unitEndInclusion p)‖ ^ 2)
    (unitEndWeightedCoordinateMeasure δ)
  gradient : Integrable (fun p : UnitEndCylinder ↦ ‖gradientNorm (unitEndInclusion p)‖ ^ 2)
    (unitEndWeightedCoordinateMeasure (δ + 1))
  hessian : Integrable (fun p : UnitEndCylinder ↦ ‖hessianNorm (unitEndInclusion p)‖ ^ 2)
    (unitEndWeightedCoordinateMeasure (δ + 2))

/-- The already proved full-cylinder slots yield the exact typed-end slots. -/
theorem unitEndWeightedSlots_of_endWeightedSlots
    {δ : ℝ} {value gradientNorm hessianNorm : FlatCylinder → ℂ}
  (h : EndWeightedSlots δ value gradientNorm hessianNorm) :
    UnitEndWeightedSlots δ value gradientNorm hessianNorm := by
  constructor
  · simpa [Function.comp_def] using
      (integrable_comp_unitEndInclusion (δ := δ)
        (u := fun p ↦ ‖value p‖ ^ 2) h.value)
  · simpa [Function.comp_def] using
      (integrable_comp_unitEndInclusion (δ := δ + 1)
        (u := fun p ↦ ‖gradientNorm p‖ ^ 2) h.gradient)
  · simpa [Function.comp_def] using
      (integrable_comp_unitEndInclusion (δ := δ + 2)
        (u := fun p ↦ ‖hessianNorm p‖ ^ 2) h.hessian)

section ExistingGraphCarrier

open SteklovLean.RegularEndGraph
open SteklovLean.HuberOssermanGraphCarrier

/-- The positive half-cylinder is exactly the existing typed exterior-cylinder domain at radius
one.  This is a genuine homeomorphism, not a supplied chart premise. -/
def unitEndCylinderExteriorOneHomeomorph :
    UnitEndCylinder ≃ₜ exteriorCylinderDomain 1 where
  toFun p := ((⟨(p.1 : ℝ), by simpa using p.1.2⟩ : Set.Ioi (Real.log 1)), p.2)
  invFun p := ((⟨(p.1 : ℝ), by simpa using p.1.2⟩ : Set.Ioi (0 : ℝ)), p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The existing graph-cylinder homeomorphism supplies the full topological-chart component of
`GeometricEndTransport` for a continuous graph over the unit exterior base.  It still supplies no
induced-area or weighted-measure identity. -/
noncomputable def unitExteriorGraphCylinderHomeomorph
    {f : exteriorBase 1 → ℝ} (hf : Continuous f) :
    UnitEndCylinder ≃ₜ Set.range (exteriorGraphMapToAmbient f) :=
  unitEndCylinderExteriorOneHomeomorph.trans
    (exteriorGraphCylinderHomeomorph (by norm_num) hf)

/-- The ambient value of the preceding chart is the already constructed graph-cylinder map. -/
theorem unitExteriorGraphCylinderHomeomorph_apply
    {f : exteriorBase 1 → ℝ} (hf : Continuous f) (p : UnitEndCylinder) :
    (unitExteriorGraphCylinderHomeomorph hf p : exteriorAmbientBase 1) =
      exteriorGraphCylinderMap (by norm_num) f (unitEndCylinderExteriorOneHomeomorph p) := by
  rw [unitExteriorGraphCylinderHomeomorph, Homeomorph.trans_apply,
    exteriorGraphCylinderHomeomorph_apply]

/-- The existing graph chart also supplies the exact model weight identity: its base radius is
`exp t`.  Thus the unresolved semantic inputs are the induced surface measure and the actual
coordinate derivative pullbacks, not the topological chart or radial weight dictionary. -/
theorem norm_graphBaseProjection_unitExteriorGraphCylinderHomeomorph
    {f : exteriorBase 1 → ℝ} (hf : Continuous f) (p : UnitEndCylinder) :
    ‖(exteriorGraphBaseProjection
        (unitExteriorGraphCylinderHomeomorph hf p : exteriorAmbientBase 1) :
      WithLp 2 (ℝ × ℝ))‖ = Real.exp (p.1 : ℝ) := by
  rw [unitExteriorGraphCylinderHomeomorph_apply]
  change ‖(exteriorGraphBaseProjection
      (exteriorGraphMapToAmbient f
        (exteriorBaseCylinderMap (by norm_num) (unitEndCylinderExteriorOneHomeomorph p))) :
    WithLp 2 (ℝ × ℝ))‖ = _
  rw [exteriorGraphBaseProjection_exteriorGraphMapToAmbient]
  exact norm_exteriorBaseCylinderMap (by norm_num) (unitEndCylinderExteriorOneHomeomorph p)

end ExistingGraphCarrier

section GeometricSurface

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- Exact semantic data identifying one typed model end with one subset of the actual surface.
The chart is a homeomorphism, so injectivity and a continuous (hence measurable) inverse are not
separate assumptions.  There is only one measure premise: the restriction of the actual
unweighted Riemannian measure is the pushforward of the model conformal-area measure.  Together
with `rho_chart`, it determines all weighted measures used below.  In particular the structure
has no weight parameter: the same geometric transport works for every `delta`. -/
structure GeometricEndTransport
    (rho : M → ℝ)
    (value gradientNorm hessianNorm : M → ℂ)
    (endValue endGradientNorm endHessianNorm : FlatCylinder → ℂ) where
  endSet : Set M
  endSet_measurable : MeasurableSet endSet
  chart : UnitEndCylinder ≃ₜ endSet
  rho_chart : ∀ p, rho (chart p : M) = Real.exp (p.1 : ℝ)
  riemannianMeasure_restrict :
    (riemannianMeasure (M := M) I μ b).restrict endSet =
      Measure.map (fun p : UnitEndCylinder ↦ (chart p : M))
        (unitEndWeightedCoordinateMeasure 0)
  value_pullback : ∀ p, value (chart p : M) = endValue (unitEndInclusion p)
  gradient_pullback :
    ∀ p, gradientNorm (chart p : M) = endGradientNorm (unitEndInclusion p)
  hessian_pullback :
    ∀ p, hessianNorm (chart p : M) = endHessianNorm (unitEndInclusion p)

/-- The ambient map underlying a geometric end chart is measurable. -/
theorem GeometricEndTransport.measurable_ambientChart
    {rho : M → ℝ}
    {value gradientNorm hessianNorm : M → ℂ}
    {endValue endGradientNorm endHessianNorm : FlatCylinder → ℂ}
    (T : GeometricEndTransport I μ b rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) :
    Measurable (fun p : UnitEndCylinder ↦ (T.chart p : M)) := by
  exact continuous_subtype_val.measurable.comp T.chart.continuous.measurable

/-- The ambient map underlying the chart is a measurable embedding. -/
theorem GeometricEndTransport.measurableEmbedding_ambientChart
    {rho : M → ℝ}
    {value gradientNorm hessianNorm : M → ℂ}
    {endValue endGradientNorm endHessianNorm : FlatCylinder → ℂ}
    (T : GeometricEndTransport I μ b rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) :
    MeasurableEmbedding (fun p : UnitEndCylinder ↦ (T.chart p : M)) := by
  simpa only [Function.comp_def] using
    (MeasurableEmbedding.subtype_coe T.endSet_measurable).comp T.chart.measurableEmbedding

/-- A single unweighted surface-measure identity and the exact radial formula generate the
restriction of every weighted Riemannian measure to the end. -/
theorem GeometricEndTransport.weightedMeasure_restrict
    {rho : M → ℝ}
    {value gradientNorm hessianNorm : M → ℂ}
    {endValue endGradientNorm endHessianNorm : FlatCylinder → ℂ}
    (T : GeometricEndTransport I μ b rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) (s : ℝ) :
    ((riemannianMeasure (M := M) I μ b).withDensity (wt rho s)).restrict T.endSet =
      Measure.map (fun p : UnitEndCylinder ↦ (T.chart p : M))
        (unitEndWeightedCoordinateMeasure (s / 2)) := by
  rw [restrict_withDensity T.endSet_measurable]
  calc
    ((riemannianMeasure (M := M) I μ b).restrict T.endSet).withDensity (wt rho s) =
        (Measure.map (fun p : UnitEndCylinder ↦ (T.chart p : M))
          (unitEndWeightedCoordinateMeasure 0)).withDensity (wt rho s) := by
      rw [T.riemannianMeasure_restrict]
    _ = Measure.map (fun p : UnitEndCylinder ↦ (T.chart p : M))
        ((unitEndWeightedCoordinateMeasure 0).withDensity
          (wt rho s ∘ (fun p : UnitEndCylinder ↦ (T.chart p : M)))) := by
      symm
      exact map_withDensity_comp_of_measurableEmbedding
        (T.measurableEmbedding_ambientChart I μ b) _ _
    _ = Measure.map (fun p : UnitEndCylinder ↦ (T.chart p : M))
        ((unitEndWeightedCoordinateMeasure 0).withDensity
          (wt (fun p : UnitEndCylinder ↦ Real.exp (p.1 : ℝ)) s)) := by
      congr 2
      funext p
      simp only [wt_apply, Function.comp_apply, T.rho_chart]
    _ = Measure.map (fun p : UnitEndCylinder ↦ (T.chart p : M))
        (unitEndWeightedCoordinateMeasure (s / 2)) := by
      have h := unitEndWeightedCoordinateMeasure_eq_base_withDensity (s / 2)
      rw [show 2 * (s / 2) = s by ring] at h
      exact congrArg (Measure.map (fun p : UnitEndCylinder ↦ (T.chart p : M))) h.symm

/-- The value-slot identity is derived from the base surface measure and `rho_chart`. -/
theorem GeometricEndTransport.mu0_restrict
    {rho : M → ℝ} {δ : ℝ}
    {value gradientNorm hessianNorm : M → ℂ}
    {endValue endGradientNorm endHessianNorm : FlatCylinder → ℂ}
    (T : GeometricEndTransport I μ b rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) :
    (MS.mu0 I μ b rho δ).restrict T.endSet =
      Measure.map (fun p : UnitEndCylinder ↦ (T.chart p : M))
        (unitEndWeightedCoordinateMeasure δ) := by
  change ((riemannianMeasure (M := M) I μ b).withDensity
    (wt rho (2 * δ))).restrict T.endSet = _
  have h := T.weightedMeasure_restrict I μ b (2 * δ)
  rw [show (2 * δ) / 2 = δ by ring] at h
  exact h

/-- The first-derivative-slot identity is derived from the same two base data. -/
theorem GeometricEndTransport.mu1_restrict
    {rho : M → ℝ} {δ : ℝ}
    {value gradientNorm hessianNorm : M → ℂ}
    {endValue endGradientNorm endHessianNorm : FlatCylinder → ℂ}
    (T : GeometricEndTransport I μ b rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) :
    (MS.mu1 I μ b rho δ).restrict T.endSet =
      Measure.map (fun p : UnitEndCylinder ↦ (T.chart p : M))
        (unitEndWeightedCoordinateMeasure (δ + 1)) := by
  change ((riemannianMeasure (M := M) I μ b).withDensity
    (wt rho (2 * δ + 2))).restrict T.endSet = _
  have h := T.weightedMeasure_restrict I μ b (2 * δ + 2)
  rw [show (2 * δ + 2) / 2 = δ + 1 by ring] at h
  exact h

/-- The Hessian-slot identity is derived from the same two base data. -/
theorem GeometricEndTransport.mu2_restrict
    {rho : M → ℝ} {δ : ℝ}
    {value gradientNorm hessianNorm : M → ℂ}
    {endValue endGradientNorm endHessianNorm : FlatCylinder → ℂ}
    (T : GeometricEndTransport I μ b rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) :
    (MS.mu2 I μ b rho δ).restrict T.endSet =
      Measure.map (fun p : UnitEndCylinder ↦ (T.chart p : M))
        (unitEndWeightedCoordinateMeasure (δ + 2)) := by
  change ((riemannianMeasure (M := M) I μ b).withDensity
    (wt rho (2 * δ + 4))).restrict T.endSet = _
  have h := T.weightedMeasure_restrict I μ b (2 * δ + 4)
  rw [show (2 * δ + 4) / 2 = δ + 2 by ring] at h
  exact h

/-- Model pointwise bounds, together with the exact chart semantics, give the three actual
surface-end weighted integrals.  No final integrability statement is assumed. -/
theorem actualSurfaceWeightedSlots_on_end_of_pointwiseBounds
    {rho : M → ℝ} {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ))
    {value gradientNorm hessianNorm : M → ℂ}
    (hvalue : Continuous value) (hgradient : Continuous gradientNorm)
    (hhessian : Continuous hessianNorm)
    {endValue endGradientNorm endHessianNorm : FlatCylinder → ℂ}
    (hbound : EndPointwiseBounds endValue endGradientNorm endHessianNorm)
    (T : GeometricEndTransport I μ b rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) :
    IntegrableOn (fun p ↦ ‖value p‖ ^ 2) T.endSet (MS.mu0 I μ b rho δ) ∧
      IntegrableOn (fun p ↦ ‖gradientNorm p‖ ^ 2) T.endSet (MS.mu1 I μ b rho δ) ∧
        IntegrableOn (fun p ↦ ‖hessianNorm p‖ ^ 2) T.endSet (MS.mu2 I μ b rho δ) := by
  have hs := unitEndWeightedSlots_of_endWeightedSlots
    (endWeightedSlots_of_pointwiseBounds hδ hbound)
  have hchart := T.measurable_ambientChart I μ b
  constructor
  · rw [IntegrableOn, T.mu0_restrict]
    apply (integrable_map_measure
      (((hvalue.norm).pow 2).aestronglyMeasurable)
      hchart.aemeasurable).2
    convert hs.value using 1
    funext p
    simp only [Function.comp_apply, Pi.pow_apply, T.value_pullback]
  constructor
  · rw [IntegrableOn, T.mu1_restrict]
    apply (integrable_map_measure
      (((hgradient.norm).pow 2).aestronglyMeasurable)
      hchart.aemeasurable).2
    convert hs.gradient using 1
    funext p
    simp only [Function.comp_apply, Pi.pow_apply, T.gradient_pullback]
  · rw [IntegrableOn, T.mu2_restrict]
    apply (integrable_map_measure
      (((hhessian.norm).pow 2).aestronglyMeasurable)
      hchart.aemeasurable).2
    convert hs.hessian using 1
    funext p
    simp only [Function.comp_apply, Pi.pow_apply, T.hessian_pullback]

/-- A compact core plus finitely many exact geometric-end transports gives the three global
weighted scalar integrals.  The only global geometric premise is the explicit finite cover;
neither global integrability nor `StrongW22` membership is supplied. -/
theorem finiteEnds_and_compactCore_globalWeightedSlots
    {rho : M → ℝ} {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ))
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    {K : Set M} (hK : IsCompact K)
    {value gradientNorm hessianNorm : M → ℂ}
    (hvalue : Continuous value) (hgradient : Continuous gradientNorm)
    (hhessian : Continuous hessianNorm)
    {κ : Type*} [Fintype κ]
    {endValue endGradientNorm endHessianNorm : κ → FlatCylinder → ℂ}
    (hbound : ∀ e, EndPointwiseBounds (endValue e) (endGradientNorm e) (endHessianNorm e))
    (T : ∀ e, GeometricEndTransport I μ b rho value gradientNorm hessianNorm
      (endValue e) (endGradientNorm e) (endHessianNorm e))
    (hcover : K ∪ ⋃ e, (T e).endSet = Set.univ) :
    Integrable (fun p ↦ ‖value p‖ ^ 2) (MS.mu0 I μ b rho δ) ∧
      Integrable (fun p ↦ ‖gradientNorm p‖ ^ 2) (MS.mu1 I μ b rho δ) ∧
        Integrable (fun p ↦ ‖hessianNorm p‖ ^ 2) (MS.mu2 I μ b rho δ) := by
  have hcore := compactCore_exactWeightedSlots I μ b (δ := δ) hrho hrhop hK
    hvalue hgradient hhessian
  have hend (e : κ) := actualSurfaceWeightedSlots_on_end_of_pointwiseBounds
    I μ b hδ hvalue hgradient hhessian (hbound e) (T e)
  have hvalueEnds : IntegrableOn (fun p ↦ ‖value p‖ ^ 2) (⋃ e, (T e).endSet)
      (MS.mu0 I μ b rho δ) :=
    integrableOn_finite_iUnion.mpr (fun e ↦ (hend e).1)
  have hgradientEnds : IntegrableOn (fun p ↦ ‖gradientNorm p‖ ^ 2) (⋃ e, (T e).endSet)
      (MS.mu1 I μ b rho δ) :=
    integrableOn_finite_iUnion.mpr (fun e ↦ (hend e).2.1)
  have hhessianEnds : IntegrableOn (fun p ↦ ‖hessianNorm p‖ ^ 2) (⋃ e, (T e).endSet)
      (MS.mu2 I μ b rho δ) :=
    integrableOn_finite_iUnion.mpr (fun e ↦ (hend e).2.2)
  constructor
  · have hall := hcore.1.union hvalueEnds
    rw [hcover, integrableOn_univ] at hall
    exact hall
  constructor
  · have hall := hcore.2.1.union hgradientEnds
    rw [hcover, integrableOn_univ] at hall
    exact hall
  · have hall := hcore.2.2.union hhessianEnds
    rw [hcover, integrableOn_univ] at hall
    exact hall

end GeometricSurface

end SteklovLean.RegularEndWeightedTransport

section AxiomCheck

/-- info: 'SteklovLean.RegularEndWeightedTransport.measurableEmbedding_unitEndInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.measurableEmbedding_unitEndInclusion
/-- info: 'SteklovLean.RegularEndWeightedTransport.map_withDensity_comp_of_measurableEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.map_withDensity_comp_of_measurableEmbedding
/-- info: 'SteklovLean.RegularEndWeightedTransport.conformalCylinderWeightedCoordinateMeasure_eq_base_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.conformalCylinderWeightedCoordinateMeasure_eq_base_withDensity
/-- info: 'SteklovLean.RegularEndWeightedTransport.unitEndWeightedCoordinateMeasure_eq_base_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.unitEndWeightedCoordinateMeasure_eq_base_withDensity
/-- info: 'SteklovLean.RegularEndWeightedTransport.integrable_comp_unitEndInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.integrable_comp_unitEndInclusion
/-- info: 'SteklovLean.RegularEndWeightedTransport.UnitEndWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.UnitEndWeightedSlots
/-- info: 'SteklovLean.RegularEndWeightedTransport.unitEndWeightedSlots_of_endWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.unitEndWeightedSlots_of_endWeightedSlots
/-- info: 'SteklovLean.RegularEndWeightedTransport.unitEndCylinderExteriorOneHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.unitEndCylinderExteriorOneHomeomorph
/-- info: 'SteklovLean.RegularEndWeightedTransport.unitExteriorGraphCylinderHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.unitExteriorGraphCylinderHomeomorph
/-- info: 'SteklovLean.RegularEndWeightedTransport.unitExteriorGraphCylinderHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.unitExteriorGraphCylinderHomeomorph_apply
/-- info: 'SteklovLean.RegularEndWeightedTransport.norm_graphBaseProjection_unitExteriorGraphCylinderHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.norm_graphBaseProjection_unitExteriorGraphCylinderHomeomorph
/-- info: 'SteklovLean.RegularEndWeightedTransport.GeometricEndTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.GeometricEndTransport
/-- info: 'SteklovLean.RegularEndWeightedTransport.GeometricEndTransport.measurable_ambientChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.GeometricEndTransport.measurable_ambientChart
/-- info: 'SteklovLean.RegularEndWeightedTransport.GeometricEndTransport.measurableEmbedding_ambientChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.GeometricEndTransport.measurableEmbedding_ambientChart
/-- info: 'SteklovLean.RegularEndWeightedTransport.GeometricEndTransport.weightedMeasure_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.GeometricEndTransport.weightedMeasure_restrict
/-- info: 'SteklovLean.RegularEndWeightedTransport.GeometricEndTransport.mu0_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.GeometricEndTransport.mu0_restrict
/-- info: 'SteklovLean.RegularEndWeightedTransport.GeometricEndTransport.mu1_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.GeometricEndTransport.mu1_restrict
/-- info: 'SteklovLean.RegularEndWeightedTransport.GeometricEndTransport.mu2_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.GeometricEndTransport.mu2_restrict
/-- info: 'SteklovLean.RegularEndWeightedTransport.actualSurfaceWeightedSlots_on_end_of_pointwiseBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.actualSurfaceWeightedSlots_on_end_of_pointwiseBounds
/-- info: 'SteklovLean.RegularEndWeightedTransport.finiteEnds_and_compactCore_globalWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedTransport.finiteEnds_and_compactCore_globalWeightedSlots

end AxiomCheck
