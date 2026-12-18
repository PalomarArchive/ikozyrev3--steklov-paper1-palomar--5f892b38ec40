module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.RegularEndCoordinateHessianNorm
public import SteklovLean.GraphInducedAreaBridge
public import SteklovLean.RegularEndWeightedTransport

@[expose] public section

/-!
# Actual coordinate bounds and literal graph-area weighted integrability

This module combines the value, gradient-norm, and intrinsic Hessian-norm fields already proved
on the same literal positive graph cylinder.  It then integrates those actual fields against the
literal normalized graph-cylinder source area, including its non-conformal graph Jacobian.  The
separate geometric measures below restore the factor `2π` suppressed by probability Haar measure
on `AddCircle (2π)`.

The only area comparison premise is a source-shaped uniform bound for the actual Cartesian graph
slope.  No integrability or Sobolev-membership statement is assumed.  The literal radial graph
chart is not identified with a conformal chart, and no paper-surface or global `StrongW22`
conclusion is claimed.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace SteklovLean.RegularEndCoordinateLiteralIntegrability

open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndCoordinateGradientNorm
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndGraph
open SteklovLean.GraphInducedAreaBridge
open SteklovLean.CoordinateWeightedIntegrability
open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.IntrinsicRegularEnd
open SteklovLean.RegularEndWeightedTransport

/-- The three actual coordinate fields on one literal positive exterior graph cylinder. -/
structure LiteralGraphCoordinatePointwiseBounds
    {R : ℝ} (value gradientNorm hessianNorm : positiveExteriorCylinderDomain R → ℂ) where
  C0 : ℝ
  C1 : ℝ
  C2 : ℝ
  C0_nonneg : 0 ≤ C0
  C1_nonneg : 0 ≤ C1
  C2_nonneg : 0 ≤ C2
  value_continuous : Continuous value
  gradient_continuous : Continuous gradientNorm
  hessian_continuous : Continuous hessianNorm
  value_le : ∀ p, ‖value p‖ ≤ C0 * Real.exp (p.1.1 : ℝ)
  gradient_le : ∀ p, ‖gradientNorm p‖ ≤ C1
  hessian_le : ∀ p, ‖hessianNorm p‖ ≤ C2 * Real.exp (-2 * (p.1.1 : ℝ))

/-- The source-shaped regular expansion and its differentiated residual estimate produce all
three actual pointwise fields, with explicit constants, on one and the same carrier. -/
noncomputable def actualCoordinatePointwiseBounds
    {R a b A0 A2 : ℝ} {C : ℝ × ℝ} (hR : 0 < R) (hA0 : 0 ≤ A0) (hA2 : 0 ≤ A2)
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hresValue : ∀ x : exteriorBase R,
      |cartesianRegularResidual f a b C x.1| ≤
        A0 / ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2)
    (hresHessian : ∀ x : exteriorBase R, ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) x.1 m| ≤
        A2 * ‖m 0‖ * ‖m 1‖ / ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 4)
    (i : Fin 3) :
    LiteralGraphCoordinatePointwiseBounds
      (exteriorCoordinateValue hR f i)
      (exteriorCoordinateGradientNorm hR f i)
      (exteriorCoordinateHessianNorm hR f hf i) where
  C0 := coordinateValueGrowthConstant a b A0 C
  C1 := 1
  C2 := coordinateHessianDecayConstant a A2 C
  C0_nonneg := coordinateValueGrowthConstant_nonneg hA0
  C1_nonneg := zero_le_one
  C2_nonneg := coordinateHessianDecayConstant_nonneg hA2
  value_continuous := continuous_exteriorCoordinateValue hR hf.continuous i
  gradient_continuous := continuous_exteriorCoordinateGradientNorm hR (hf.of_le (by norm_num)) i
  hessian_continuous := continuous_exteriorCoordinateHessianNorm hR hf i
  value_le := fun p ↦ norm_exteriorCoordinateValue_le_exp_of_cartesianRegularResidual
    hR hA0 f hresValue p i
  gradient_le := norm_exteriorCoordinateGradientNorm_le_one hR f i
  hessian_le := norm_exteriorCoordinateHessianNorm_le_exp_neg_two
    hR hA2 hf hresHessian i

/-- Inclusion of the literal positive exterior cylinder into the full flat cylinder. -/
def positiveExteriorCylinderFlatInclusion (R : ℝ) :
    positiveExteriorCylinderDomain R → ℝ × AddCircle (2 * Real.pi) :=
  fun p ↦ ((p.1.1 : ℝ), p.1.2)

theorem measurableEmbedding_positiveExteriorCylinderFlatInclusion (R : ℝ) :
    MeasurableEmbedding (positiveExteriorCylinderFlatInclusion R) := by
  have houter : MeasurableEmbedding
      (fun p : exteriorCylinderDomain R ↦ ((p.1.1 : ℝ), p.2)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id
  have hpositive : MeasurableSet
      {p : exteriorCylinderDomain R | 0 < (p.1.1 : ℝ)} := by
    change MeasurableSet
      ((fun p : exteriorCylinderDomain R ↦ (p.1.1 : ℝ)) ⁻¹' Ioi 0)
    exact measurableSet_Ioi.preimage (by fun_prop)
  exact houter.comp (MeasurableEmbedding.subtype_coe hpositive)

/-- The normalized product source measure on the positive part of the literal exterior cylinder.
It is the exact comap of the flat positive-half-cylinder product measure along the typed
inclusion; no surface-area or conformal identification occurs here. -/
noncomputable def positiveExteriorCylinderProductMeasure (R : ℝ) :
    Measure (positiveExteriorCylinderDomain R) :=
  Measure.comap (positiveExteriorCylinderFlatInclusion R)
    ((volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle)

/-- The actual literal normalized graph area on the positive source cylinder. -/
noncomputable def positiveLiteralGraphAreaMeasure {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) : Measure (positiveExteriorCylinderDomain R) :=
  (positiveExteriorCylinderProductMeasure R).withDensity (fun p ↦
    (Real.toNNReal (literalGraphCylinderNormalizedAreaFactor hR f p.1) : ENNReal))

/-- Conventional geometric graph area on the positive cylinder.  The source product uses
probability Haar measure on `AddCircle (2π)`, so the missing angular mass is exactly `2π`. -/
noncomputable def positiveLiteralGraphGeometricAreaMeasure {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) : Measure (positiveExteriorCylinderDomain R) :=
  ENNReal.ofReal (2 * Real.pi) • positiveLiteralGraphAreaMeasure hR f

/-- The literal radial weight is the actual graph-base radius `rho=exp(t)`. -/
def positiveExteriorRadius {R : ℝ} (p : positiveExteriorCylinderDomain R) : ℝ :=
  Real.exp (p.1.1 : ℝ)

/-- One of the three literal graph-area measures with paper exponent `s`.  The density is written
directly as `sqrt(det g) exp(2t) rho^s`; this avoids any false conformal-chart identification. -/
noncomputable def positiveLiteralGraphWeightedMeasure {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (s : ℝ) :
    Measure (positiveExteriorCylinderDomain R) :=
  (positiveExteriorCylinderProductMeasure R).withDensity (fun p ↦
    (Real.toNNReal (literalGraphCylinderNormalizedAreaFactor hR f p.1 *
      positiveExteriorRadius p ^ s) : ENNReal))

/-- Conventional geometric weighted graph area.  This is the normalized analytic source scaled
by the exact angular mass `2π`; finite positive scaling does not change integrability. -/
noncomputable def positiveLiteralGraphGeometricWeightedMeasure {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (s : ℝ) :
    Measure (positiveExteriorCylinderDomain R) :=
  ENNReal.ofReal (2 * Real.pi) • positiveLiteralGraphWeightedMeasure hR f s

/-- At exponent zero the weighted source measure is exactly the actual literal graph-area
measure defined above. -/
theorem positiveLiteralGraphWeightedMeasure_zero {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) :
    positiveLiteralGraphWeightedMeasure hR f 0 = positiveLiteralGraphAreaMeasure hR f := by
  unfold positiveLiteralGraphWeightedMeasure positiveLiteralGraphAreaMeasure
  congr 1
  funext p
  simp

/-- The corresponding flat weighted source measure, restricted by comap to the actual typed
positive exterior carrier. -/
noncomputable def positiveExteriorFlatWeightedMeasure (R κ : ℝ) :
    Measure (positiveExteriorCylinderDomain R) :=
  Measure.comap (positiveExteriorCylinderFlatInclusion R) (flatCylinderWeightedMeasure κ)

/-- Integrability on the full positive flat cylinder restricts to the literal exterior carrier. -/
theorem integrable_comp_positiveExteriorCylinderFlatInclusion
    {R κ : ℝ} {u : (ℝ × AddCircle (2 * Real.pi)) → ℝ}
    (hu : Integrable u (flatCylinderWeightedMeasure κ)) :
    Integrable (u ∘ positiveExteriorCylinderFlatInclusion R)
      (positiveExteriorFlatWeightedMeasure R κ) := by
  let e : MeasurableEmbedding (positiveExteriorCylinderFlatInclusion R) :=
    measurableEmbedding_positiveExteriorCylinderFlatInclusion R
  have hmap : Integrable u
      (Measure.map (positiveExteriorCylinderFlatInclusion R)
        (positiveExteriorFlatWeightedMeasure R κ)) := by
    rw [positiveExteriorFlatWeightedMeasure, e.map_comap]
    exact hu.mono_measure Measure.restrict_le_self
  exact e.integrable_map_iff.mp hmap

/-- The comapped flat weighted measure is the positive exterior product source with the same
explicit exponential density. -/
theorem positiveExteriorFlatWeightedMeasure_eq_product_withDensity (R κ : ℝ) :
    positiveExteriorFlatWeightedMeasure R κ =
      (positiveExteriorCylinderProductMeasure R).withDensity (fun p ↦
        ENNReal.ofReal (Real.exp (2 * κ * (p.1.1 : ℝ)))) := by
  let e : MeasurableEmbedding (positiveExteriorCylinderFlatInclusion R) :=
    measurableEmbedding_positiveExteriorCylinderFlatInclusion R
  apply e.map_injective
  rw [positiveExteriorFlatWeightedMeasure, e.map_comap]
  rw [show (fun p : positiveExteriorCylinderDomain R ↦
      ENNReal.ofReal (Real.exp (2 * κ * (p.1.1 : ℝ)))) =
      (fun q : ℝ × AddCircle (2 * Real.pi) ↦
        ENNReal.ofReal (Real.exp (2 * κ * q.1))) ∘
          positiveExteriorCylinderFlatInclusion R by rfl]
  rw [map_withDensity_comp_of_measurableEmbedding e]
  rw [positiveExteriorCylinderProductMeasure, e.map_comap]
  rw [← restrict_withDensity e.measurableSet_range]
  rfl

/-- The existing full-half-cylinder exponential estimate restricts to every literal positive
exterior carrier.  The function itself need only be continuous on that carrier. -/
theorem integrable_norm_sq_positiveExteriorFlatWeightedMeasure_of_norm_le_exp_mul
    {R κ alpha C0 : ℝ} (hexponent : alpha + κ < 0) (hC0 : 0 ≤ C0)
    {u : positiveExteriorCylinderDomain R → ℂ} (hu : Continuous u)
    (hbound : ∀ p, ‖u p‖ ≤ C0 * Real.exp (alpha * (p.1.1 : ℝ))) :
    Integrable (fun p ↦ ‖u p‖ ^ 2) (positiveExteriorFlatWeightedMeasure R κ) := by
  let majorant : (ℝ × AddCircle (2 * Real.pi)) → ℂ :=
    fun q ↦ ((C0 * Real.exp (alpha * q.1) : ℝ) : ℂ)
  have hmajorantFull : Integrable (fun q ↦ ‖majorant q‖ ^ 2)
      (flatCylinderWeightedMeasure κ) :=
    integrable_norm_sq_flatCylinderWeightedMeasure_of_norm_le_exp_mul
      hexponent hC0 (by fun_prop) (by
        intro q
        dsimp [majorant]
        rw [Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (mul_nonneg hC0 (Real.exp_nonneg _))])
  have hmajorant : Integrable
      ((fun q ↦ ‖majorant q‖ ^ 2) ∘ positiveExteriorCylinderFlatInclusion R)
      (positiveExteriorFlatWeightedMeasure R κ) :=
    integrable_comp_positiveExteriorCylinderFlatInclusion hmajorantFull
  refine Integrable.mono' hmajorant ((hu.norm).pow 2).aestronglyMeasurable ?_
  filter_upwards [] with p
  simp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (sq_nonneg (‖u p‖))]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
  have hmajorantNorm :
      ‖majorant (positiveExteriorCylinderFlatInclusion R p)‖ =
        C0 * Real.exp (alpha * (p.1.1 : ℝ)) := by
    dsimp [majorant, positiveExteriorCylinderFlatInclusion]
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg hC0 (Real.exp_nonneg _))]
  rw [hmajorantNorm]
  exact hbound p

/-- Pointwise slope control gives measure domination of every literal graph-area weight by the
corresponding flat exponential measure times the exact Jacobian constant. -/
theorem positiveLiteralGraphWeightedMeasure_le_smul_flat
    {R C0 s : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ} (hC0 : 0 ≤ C0)
    (hslope : ∀ p : exteriorCylinderDomain R,
      ‖fderiv ℝ f (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖ ≤ C0) :
    positiveLiteralGraphWeightedMeasure hR f s ≤
      ENNReal.ofReal (Real.sqrt (1 + 2 * C0 ^ 2)) •
        positiveExteriorFlatWeightedMeasure R (s / 2 + 1) := by
  rw [positiveExteriorFlatWeightedMeasure_eq_product_withDensity]
  rw [← withDensity_smul' (ENNReal.ofReal (Real.sqrt (1 + 2 * C0 ^ 2)))
    (fun p : positiveExteriorCylinderDomain R ↦
      ENNReal.ofReal (Real.exp (2 * (s / 2 + 1) * (p.1.1 : ℝ))))
    ENNReal.ofReal_ne_top]
  unfold positiveLiteralGraphWeightedMeasure
  apply withDensity_mono
  filter_upwards [] with p
  have harea :=
    literalGraphCylinderNormalizedAreaFactor_le_model_mul_of_fderiv_norm_le
      hR hC0 hslope p.1
  have hrho : 0 ≤ positiveExteriorRadius p ^ s :=
    (Real.rpow_nonneg (Real.exp_nonneg _) _)
  have hreal :
      literalGraphCylinderNormalizedAreaFactor hR f p.1 * positiveExteriorRadius p ^ s ≤
        Real.sqrt (1 + 2 * C0 ^ 2) *
          Real.exp (2 * (s / 2 + 1) * (p.1.1 : ℝ)) := by
    calc
      literalGraphCylinderNormalizedAreaFactor hR f p.1 * positiveExteriorRadius p ^ s ≤
          (Real.sqrt (1 + 2 * C0 ^ 2) * Real.exp (2 * (p.1.1 : ℝ))) *
            positiveExteriorRadius p ^ s := mul_le_mul_of_nonneg_right harea hrho
      _ = Real.sqrt (1 + 2 * C0 ^ 2) *
          Real.exp (2 * (s / 2 + 1) * (p.1.1 : ℝ)) := by
        rw [positiveExteriorRadius, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
          mul_assoc, ← Real.exp_add]
        congr 1
        ring
  change (Real.toNNReal
      (literalGraphCylinderNormalizedAreaFactor hR f p.1 * positiveExteriorRadius p ^ s) :
        ENNReal) ≤
    ENNReal.ofReal (Real.sqrt (1 + 2 * C0 ^ 2)) *
      ENNReal.ofReal (Real.exp (2 * (s / 2 + 1) * (p.1.1 : ℝ)))
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- One exponential field is square integrable for the actual literal graph-area weight whenever
the pointwise exponent and the combined paper/area exponent have negative sum. -/
theorem integrable_norm_sq_positiveLiteralGraphWeightedMeasure_of_norm_le_exp_mul
    {R s alpha Cfield Cslope : ℝ} (hR : 0 < R) (hCslope : 0 ≤ Cslope)
    {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hslope : ∀ p : exteriorCylinderDomain R,
      ‖fderiv ℝ f (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖ ≤ Cslope)
    (hexponent : alpha + (s / 2 + 1) < 0) (hCfield : 0 ≤ Cfield)
    {u : positiveExteriorCylinderDomain R → ℂ} (hu : Continuous u)
    (hbound : ∀ p, ‖u p‖ ≤ Cfield * Real.exp (alpha * (p.1.1 : ℝ))) :
    Integrable (fun p ↦ ‖u p‖ ^ 2) (positiveLiteralGraphWeightedMeasure hR f s) := by
  have hflat :=
    integrable_norm_sq_positiveExteriorFlatWeightedMeasure_of_norm_le_exp_mul
      hexponent hCfield hu hbound
  let c : ENNReal := ENNReal.ofReal (Real.sqrt (1 + 2 * Cslope ^ 2))
  have hcposReal : 0 < Real.sqrt (1 + 2 * Cslope ^ 2) := by
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg Cslope]
  have hcne : c ≠ 0 := ne_of_gt ((ENNReal.ofReal_pos).2 hcposReal)
  have hscaled : Integrable (fun p ↦ ‖u p‖ ^ 2)
      (c • positiveExteriorFlatWeightedMeasure R (s / 2 + 1)) :=
    (integrable_smul_measure hcne ENNReal.ofReal_ne_top).2 hflat
  exact hscaled.mono_measure
    (positiveLiteralGraphWeightedMeasure_le_smul_flat hR hCslope hslope)

/-- The three paper-weighted square-integrability slots for the actual coordinate fields and the
literal normalized graph source area. -/
structure LiteralGraphCoordinateWeightedSlots
    {R : ℝ} (hR : 0 < R) (f : WithLp 2 (ℝ × ℝ) → ℝ) (δ : ℝ)
    (value gradientNorm hessianNorm : positiveExteriorCylinderDomain R → ℂ) : Prop where
  value : Integrable (fun p ↦ ‖value p‖ ^ 2)
    (positiveLiteralGraphWeightedMeasure hR f (2 * δ))
  gradient : Integrable (fun p ↦ ‖gradientNorm p‖ ^ 2)
    (positiveLiteralGraphWeightedMeasure hR f (2 * δ + 2))
  hessian : Integrable (fun p ↦ ‖hessianNorm p‖ ^ 2)
    (positiveLiteralGraphWeightedMeasure hR f (2 * δ + 4))

/-- Actual pointwise bounds plus the source-shaped uniform slope estimate imply all three literal
graph-area weighted slots.  No integrability statement is a premise. -/
theorem literalGraphCoordinateWeightedSlots_of_pointwiseBounds
    {R δ Cslope : ℝ} (hR : 0 < R) (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ))
    (hCslope : 0 ≤ Cslope) {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hslope : ∀ p : exteriorCylinderDomain R,
      ‖fderiv ℝ f (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖ ≤ Cslope)
    {value gradientNorm hessianNorm : positiveExteriorCylinderDomain R → ℂ}
    (h : LiteralGraphCoordinatePointwiseBounds value gradientNorm hessianNorm) :
    LiteralGraphCoordinateWeightedSlots hR f δ value gradientNorm hessianNorm := by
  constructor
  · apply integrable_norm_sq_positiveLiteralGraphWeightedMeasure_of_norm_le_exp_mul
      hR hCslope hslope (alpha := 1) (Cfield := h.C0)
    · linarith [hδ.2]
    · exact h.C0_nonneg
    · exact h.value_continuous
    · simpa using h.value_le
  · apply integrable_norm_sq_positiveLiteralGraphWeightedMeasure_of_norm_le_exp_mul
      hR hCslope hslope (alpha := 0) (Cfield := h.C1)
    · linarith [hδ.2]
    · exact h.C1_nonneg
    · exact h.gradient_continuous
    · intro p
      simpa using h.gradient_le p
  · apply integrable_norm_sq_positiveLiteralGraphWeightedMeasure_of_norm_le_exp_mul
      hR hCslope hslope (alpha := -2) (Cfield := h.C2)
    · linarith [hδ.2]
    · exact h.C2_nonneg
    · exact h.hessian_continuous
    · simpa using h.hessian_le

/-- Direct source-shaped consumer: the regular value and Hessian residual estimates, `C²`
regularity, and a uniform actual slope bound imply the three literal graph-area weighted
square-integrability statements for every ambient coordinate. -/
theorem actualCoordinateLiteralGraphWeightedSlots
    {R δ a b A0 A2 Cslope : ℝ} {C : ℝ × ℝ}
    (hR : 0 < R) (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ))
    (hA0 : 0 ≤ A0) (hA2 : 0 ≤ A2) (hCslope : 0 ≤ Cslope)
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hresValue : ∀ x : exteriorBase R,
      |cartesianRegularResidual f a b C x.1| ≤
        A0 / ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2)
    (hresHessian : ∀ x : exteriorBase R, ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) x.1 m| ≤
        A2 * ‖m 0‖ * ‖m 1‖ / ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 4)
    (hslope : ∀ p : exteriorCylinderDomain R,
      ‖fderiv ℝ f (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖ ≤ Cslope)
    (i : Fin 3) :
    LiteralGraphCoordinateWeightedSlots hR f δ
      (exteriorCoordinateValue hR f i)
      (exteriorCoordinateGradientNorm hR f i)
      (exteriorCoordinateHessianNorm hR f hf i) := by
  exact literalGraphCoordinateWeightedSlots_of_pointwiseBounds hR hδ hCslope hslope
    (actualCoordinatePointwiseBounds hR hA0 hA2 hf hresValue hresHessian i)

end SteklovLean.RegularEndCoordinateLiteralIntegrability

section AxiomCheck

/-- info: 'SteklovLean.RegularEndCoordinateLiteralIntegrability.actualCoordinatePointwiseBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateLiteralIntegrability.actualCoordinatePointwiseBounds

/-- info: 'SteklovLean.RegularEndCoordinateLiteralIntegrability.positiveExteriorFlatWeightedMeasure_eq_product_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateLiteralIntegrability.positiveExteriorFlatWeightedMeasure_eq_product_withDensity

/-- info: 'SteklovLean.RegularEndCoordinateLiteralIntegrability.positiveLiteralGraphWeightedMeasure_le_smul_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateLiteralIntegrability.positiveLiteralGraphWeightedMeasure_le_smul_flat

/-- info: 'SteklovLean.RegularEndCoordinateLiteralIntegrability.integrable_norm_sq_positiveLiteralGraphWeightedMeasure_of_norm_le_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateLiteralIntegrability.integrable_norm_sq_positiveLiteralGraphWeightedMeasure_of_norm_le_exp_mul

/-- info: 'SteklovLean.RegularEndCoordinateLiteralIntegrability.literalGraphCoordinateWeightedSlots_of_pointwiseBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateLiteralIntegrability.literalGraphCoordinateWeightedSlots_of_pointwiseBounds

/-- info: 'SteklovLean.RegularEndCoordinateLiteralIntegrability.actualCoordinateLiteralGraphWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateLiteralIntegrability.actualCoordinateLiteralGraphWeightedSlots

end AxiomCheck
