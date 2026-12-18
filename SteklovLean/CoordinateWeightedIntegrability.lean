module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.IntrinsicRegularEnd
public import SteklovLean.MeasureFinite

@[expose] public section

/-!
# Weighted integrability of ambient coordinate restrictions on regular ends

This file proves the scalar analytic half of the ambient-coordinate `W^(2,2)_δ` claim.  On the
existing flat half-cylinder carrier, the pointwise estimates

* `|x_i| <= C₀ exp(t)`,
* `|grad x_i| <= C₁`, and
* `|Hess x_i| <= C₂ exp(-2t)`

give the three weighted square-integrability slots with the paper exponents `2δ`, `2δ + 2`, and
`2δ + 4` whenever `δ ∈ (-3,-2)`.  The corresponding raw exponential exponents are
`2(δ+2)`, `2(δ+2)`, and `2(δ+1)`.

The compact-core slots are also assembled using the existing exact manifold measures
`MS.mu0`, `MS.mu1`, and `MS.mu2`, whose exponents are precisely the three paper exponents.

This does not identify a geometric regular end with the flat cylinder carrier, does not identify
the displayed scalar fields with the intrinsic gradient and Hessian of an ambient coordinate,
and does not construct an element of `StrongW22` or `Paper1AnalyticInput.xco`.  Those carrier and
derivative identifications are the remaining seam.  No harmonicity or Gauss-formula input is
used here.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace SteklovLean.CoordinateWeightedIntegrability

open SteklovLean.IntrinsicRegularEnd

abbrev FlatCylinder := ℝ × AddCircle (2 * Real.pi)

/-- The explicit conformal factor of the multiplicity-one flat regular-end model. -/
def modelFactor (p : FlatCylinder) : ℝ := Real.exp (2 * p.1)

/-- A single exponential pointwise majorant gives square integrability for the existing flat
weighted cylinder measure.  The sole exponent condition is the sharp scalar condition
`alpha + kappa < 0`; no integrability or Sobolev membership is assumed. -/
theorem integrable_norm_sq_flatCylinderWeightedMeasure_of_norm_le_exp_mul
    {κ alpha C : ℝ} (hexponent : alpha + κ < 0) (hC : 0 ≤ C)
    {u : FlatCylinder → ℂ} (hu : Continuous u)
    (hbound : ∀ p, ‖u p‖ ≤ C * Real.exp (alpha * p.1)) :
    Integrable (fun p ↦ ‖u p‖ ^ 2) (flatCylinderWeightedMeasure κ) := by
  have hexp : SteklovLean.HalfLine.InWeighted κ
      (fun t ↦ Real.exp (alpha * t)) :=
    (SteklovLean.CylindricalEnd.CrossSection.inWeighted_exp_iff alpha κ).2 (by linarith)
  have hscaled : SteklovLean.HalfLine.InWeighted κ
      (fun t ↦ C * Real.exp (alpha * t)) := hexp.smul
  have hmajor := integrable_sq_flatCylinderWeightedMeasure_of_inWeighted hscaled
  refine Integrable.mono' hmajor ((hu.norm).pow 2).aestronglyMeasurable ?_
  filter_upwards [] with p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖u p‖))]
  have hsq : ‖u p‖ ^ 2 ≤ (C * Real.exp (alpha * p.1)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.exp_nonneg _))).2 (hbound p)
  simpa using hsq

/-- The three sharp scalar exponent inequalities used for a coordinate, its bounded gradient,
and its rate-two decaying Hessian.  The lower endpoint `-3 < δ` is part of the paper window but
is not needed for these integrability inequalities. -/
theorem paper_coordinate_slot_exponents
    {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) :
    (1 : ℝ) + (δ + 1) < 0 ∧
      (0 : ℝ) + (δ + 2) < 0 ∧
        (-2 : ℝ) + (δ + 3) < 0 := by
  constructor
  · linarith [hδ.2]
  constructor <;> linarith [hδ.2]

/-- The three exact weighted coordinate-measure slots on one explicit flat end.  The parameters
`δ`, `δ+1`, and `δ+2` multiply the common model conformal area factor `exp(2t)`, hence encode the
paper weights `2δ`, `2δ+2`, and `2δ+4`. -/
structure EndWeightedSlots (δ : ℝ)
    (value gradientNorm hessianNorm : FlatCylinder → ℂ) : Prop where
  value : Integrable (fun p ↦ ‖value p‖ ^ 2)
    (conformalCylinderWeightedCoordinateMeasure 0 δ modelFactor)
  gradient : Integrable (fun p ↦ ‖gradientNorm p‖ ^ 2)
    (conformalCylinderWeightedCoordinateMeasure 0 (δ + 1) modelFactor)
  hessian : Integrable (fun p ↦ ‖hessianNorm p‖ ^ 2)
    (conformalCylinderWeightedCoordinateMeasure 0 (δ + 2) modelFactor)

/-- Concrete pointwise data for one coordinate restriction on one regular-end cylinder.  This
contains continuity and the three geometric decay bounds, but no weighted-membership premise. -/
structure EndPointwiseBounds
    (value gradientNorm hessianNorm : FlatCylinder → ℂ) where
  C0 : ℝ
  C1 : ℝ
  C2 : ℝ
  C0_nonneg : 0 ≤ C0
  C1_nonneg : 0 ≤ C1
  C2_nonneg : 0 ≤ C2
  value_continuous : Continuous value
  gradient_continuous : Continuous gradientNorm
  hessian_continuous : Continuous hessianNorm
  value_le : ∀ p, ‖value p‖ ≤ C0 * Real.exp p.1
  gradient_le : ∀ p, ‖gradientNorm p‖ ≤ C1
  hessian_le : ∀ p, ‖hessianNorm p‖ ≤ C2 * Real.exp (-2 * p.1)

/-- The paper window and the actual pointwise coordinate bounds imply all three exact weighted
slots on one model end. -/
theorem endWeightedSlots_of_pointwiseBounds
    {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ))
    {value gradientNorm hessianNorm : FlatCylinder → ℂ}
    (h : EndPointwiseBounds value gradientNorm hessianNorm) :
    EndWeightedSlots δ value gradientNorm hessianNorm := by
  obtain ⟨hvalueExp, hgradientExp, hhessianExp⟩ := paper_coordinate_slot_exponents hδ
  constructor
  · rw [show modelFactor = fun p : FlatCylinder ↦ Real.exp (2 * p.1) from rfl,
      conformalCylinderWeightedCoordinateMeasure_model_eq_flat]
    exact integrable_norm_sq_flatCylinderWeightedMeasure_of_norm_le_exp_mul
      hvalueExp h.C0_nonneg h.value_continuous (by simpa using h.value_le)
  · rw [show modelFactor = fun p : FlatCylinder ↦ Real.exp (2 * p.1) from rfl,
      conformalCylinderWeightedCoordinateMeasure_model_eq_flat]
    convert integrable_norm_sq_flatCylinderWeightedMeasure_of_norm_le_exp_mul
      hgradientExp h.C1_nonneg h.gradient_continuous (by
        intro p
        simpa using h.gradient_le p) using 1 <;> ring
  · rw [show modelFactor = fun p : FlatCylinder ↦ Real.exp (2 * p.1) from rfl,
      conformalCylinderWeightedCoordinateMeasure_model_eq_flat]
    convert integrable_norm_sq_flatCylinderWeightedMeasure_of_norm_le_exp_mul
      hhessianExp h.C2_nonneg h.hessian_continuous (by simpa using h.hessian_le) using 1 <;> ring

/-- The same result displayed against the raw product carrier.  These are exactly the final
exponents after combining the three paper weights, the model area density `exp(2t)`, and the
respective pointwise growth rates. -/
theorem endWeightedSlots_raw_product_of_pointwiseBounds
    {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ))
    {value gradientNorm hessianNorm : FlatCylinder → ℂ}
    (h : EndPointwiseBounds value gradientNorm hessianNorm) :
    Integrable (fun p ↦ ‖value p‖ ^ 2 * Real.exp (2 * (δ + 1) * p.1))
        ((volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle) ∧
      Integrable (fun p ↦ ‖gradientNorm p‖ ^ 2 * Real.exp (2 * (δ + 2) * p.1))
        ((volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle) ∧
      Integrable (fun p ↦ ‖hessianNorm p‖ ^ 2 * Real.exp (2 * (δ + 3) * p.1))
        ((volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle) := by
  have hs := endWeightedSlots_of_pointwiseBounds hδ h
  constructor
  · have hv := hs.value
    rw [show modelFactor = fun p : FlatCylinder ↦ Real.exp (2 * p.1) from rfl,
      conformalCylinderWeightedCoordinateMeasure_model_eq_flat] at hv
    exact (integrable_norm_sq_flatCylinderWeightedMeasure_iff (κ := δ + 1)).1 hv
  constructor
  · have hg := hs.gradient
    rw [show modelFactor = fun p : FlatCylinder ↦ Real.exp (2 * p.1) from rfl,
      conformalCylinderWeightedCoordinateMeasure_model_eq_flat] at hg
    have hg' : Integrable (fun p ↦ ‖gradientNorm p‖ ^ 2)
        (flatCylinderWeightedMeasure (δ + 2)) := by
      convert hg using 1 <;> ring
    exact (integrable_norm_sq_flatCylinderWeightedMeasure_iff (κ := δ + 2)).1 hg'
  · have hh := hs.hessian
    rw [show modelFactor = fun p : FlatCylinder ↦ Real.exp (2 * p.1) from rfl,
      conformalCylinderWeightedCoordinateMeasure_model_eq_flat] at hh
    have hh' : Integrable (fun p ↦ ‖hessianNorm p‖ ^ 2)
        (flatCylinderWeightedMeasure (δ + 3)) := by
      convert hh using 1 <;> ring
    exact (integrable_norm_sq_flatCylinderWeightedMeasure_iff (κ := δ + 3)).1 hh'

section CompactCore

open scoped Manifold Topology Bundle
open Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- Continuous scalar representatives of a coordinate and its two derivative norms are
integrable on a compact core for the exact manifold measures with exponents `2δ`, `2δ+2`, and
`2δ+4`.  This uses local finiteness, not an integrability assumption. -/
theorem compactCore_exactWeightedSlots
    {rho : M → ℝ} {δ : ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    {K : Set M} (hK : IsCompact K)
    {value gradientNorm hessianNorm : M → ℂ}
    (hvalue : Continuous value) (hgradient : Continuous gradientNorm)
    (hhessian : Continuous hessianNorm) :
    IntegrableOn (fun p ↦ ‖value p‖ ^ 2) K (MS.mu0 I μ b rho δ) ∧
      IntegrableOn (fun p ↦ ‖gradientNorm p‖ ^ 2) K (MS.mu1 I μ b rho δ) ∧
        IntegrableOn (fun p ↦ ‖hessianNorm p‖ ^ 2) K (MS.mu2 I μ b rho δ) := by
  letI : IsFiniteMeasureOnCompacts (MS.mu0 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu0 I μ b rho δ hrho hrhop
  letI : IsFiniteMeasureOnCompacts (MS.mu1 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu1 I μ b rho δ hrho hrhop
  letI : IsFiniteMeasureOnCompacts (MS.mu2 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu2 I μ b rho δ hrho hrhop
  exact ⟨((hvalue.norm).pow 2).continuousOn.integrableOn_compact hK,
    ((hgradient.norm).pow 2).continuousOn.integrableOn_compact hK,
    ((hhessian.norm).pow 2).continuousOn.integrableOn_compact hK⟩

/-- Assemble a compact core and an explicitly finite family of regular-end scalar slots.  The
result deliberately remains a decomposition statement: a later geometric theorem must identify
the surface, its measure, weight, coordinate derivatives, and end charts with these carriers. -/
theorem finiteEnds_and_compactCore_exactWeightedSlots
    {rho : M → ℝ} {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ))
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    {K : Set M} (hK : IsCompact K)
    {coreValue coreGradientNorm coreHessianNorm : M → ℂ}
    (hcoreValue : Continuous coreValue) (hcoreGradient : Continuous coreGradientNorm)
    (hcoreHessian : Continuous coreHessianNorm)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {endValue endGradientNorm endHessianNorm : κ → FlatCylinder → ℂ}
    (hend : ∀ e, EndPointwiseBounds (endValue e) (endGradientNorm e) (endHessianNorm e)) :
    (IntegrableOn (fun p ↦ ‖coreValue p‖ ^ 2) K (MS.mu0 I μ b rho δ) ∧
      IntegrableOn (fun p ↦ ‖coreGradientNorm p‖ ^ 2) K (MS.mu1 I μ b rho δ) ∧
        IntegrableOn (fun p ↦ ‖coreHessianNorm p‖ ^ 2) K (MS.mu2 I μ b rho δ)) ∧
      ∀ e ∈ (Finset.univ : Finset κ),
        EndWeightedSlots δ (endValue e) (endGradientNorm e) (endHessianNorm e) := by
  refine ⟨compactCore_exactWeightedSlots I μ b hrho hrhop hK
    hcoreValue hcoreGradient hcoreHessian, ?_⟩
  intro e _he
  exact endWeightedSlots_of_pointwiseBounds hδ (hend e)

end CompactCore

end SteklovLean.CoordinateWeightedIntegrability

section AxiomCheck

/-- info: 'SteklovLean.CoordinateWeightedIntegrability.integrable_norm_sq_flatCylinderWeightedMeasure_of_norm_le_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeightedIntegrability.integrable_norm_sq_flatCylinderWeightedMeasure_of_norm_le_exp_mul
/-- info: 'SteklovLean.CoordinateWeightedIntegrability.paper_coordinate_slot_exponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeightedIntegrability.paper_coordinate_slot_exponents
/-- info: 'SteklovLean.CoordinateWeightedIntegrability.EndWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeightedIntegrability.EndWeightedSlots
/-- info: 'SteklovLean.CoordinateWeightedIntegrability.EndPointwiseBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeightedIntegrability.EndPointwiseBounds
/-- info: 'SteklovLean.CoordinateWeightedIntegrability.endWeightedSlots_of_pointwiseBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeightedIntegrability.endWeightedSlots_of_pointwiseBounds
/-- info: 'SteklovLean.CoordinateWeightedIntegrability.endWeightedSlots_raw_product_of_pointwiseBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeightedIntegrability.endWeightedSlots_raw_product_of_pointwiseBounds
/-- info: 'SteklovLean.CoordinateWeightedIntegrability.compactCore_exactWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeightedIntegrability.compactCore_exactWeightedSlots
/-- info: 'SteklovLean.CoordinateWeightedIntegrability.finiteEnds_and_compactCore_exactWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeightedIntegrability.finiteEnds_and_compactCore_exactWeightedSlots

end AxiomCheck
