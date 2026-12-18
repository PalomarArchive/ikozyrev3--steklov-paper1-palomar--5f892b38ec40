module

public import SteklovLean.BoundaryInverseParameter
public import SteklovLean.ProductCollarFullH2Parseval

@[expose] public section

/-!
# Exact physical-window energy of a scaled periodic reading

The full-chart tangential coordinate is `t = scale * (θ - π)`.  This file turns the exact
pushforward measure of that fundamental window into an integral identity.  It is the measure bridge
between the scale-correct chart push and the normalized circle energies used by the product-collar
Poisson estimate.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SteklovLean.ScaledPeriodicJetEnergy

open BoundaryInverseParameter BoundaryRealL2 ProductCollarFullH2Parseval

/-- Pulling any strongly measurable circle reading back to the physical fundamental window
multiplies its squared L2 integral by exactly `2π * scale`. -/
theorem integral_norm_sq_comp_angleParameter_window
    {G : Type*} [NormedAddCommGroup G] {scale : ℝ} (hscale : 0 < scale)
    (F : AddCircle (2 * Real.pi) → G) (hF : AEStronglyMeasurable F CircleMeasure) :
    (∫ t in Icc (-scale * Real.pi) (scale * Real.pi), ‖F (angleParameter scale t)‖ ^ 2) =
      (2 * Real.pi * scale) * ∫ θ, ‖F θ‖ ^ 2 ∂CircleMeasure := by
  let q : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ ‖F θ‖ ^ 2
  have hq : AEStronglyMeasurable q CircleMeasure := hF.norm.pow 2
  have hmap := map_angleParameter_window hscale
  have hqmap : AEStronglyMeasurable q
      (Measure.map (angleParameter scale)
        (volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi)))) := by
    rw [hmap]
    exact hq.smul_measure _
  calc
    (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
        ‖F (angleParameter scale t)‖ ^ 2) =
        ∫ t, q (angleParameter scale t)
          ∂(volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi))) := rfl
    _ = ∫ θ, q θ ∂Measure.map (angleParameter scale)
        (volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi))) :=
      (MeasureTheory.integral_map (angleParameter_measurable scale).aemeasurable hqmap).symm
    _ = ∫ θ, q θ ∂ENNReal.ofReal (2 * Real.pi * scale) • CircleMeasure := by rw [hmap]
    _ = (2 * Real.pi * scale) * ∫ θ, q θ ∂CircleMeasure := by
      rw [MeasureTheory.integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi * scale)]
      rfl
    _ = _ := rfl

/-- The seven-reading physical-window energy obtained from one six-slot circle slice.  The second
tangential derivative is counted once and the two equal mixed-coordinate readings are counted by
the coefficient `2`, exactly as in `fullPhysicalSliceEnergy`. -/
def scaledWindowSliceEnergy (scale : ℝ) (J : ActualCircleH2Jet) : ℝ :=
  (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
      ‖J.value (angleParameter scale t)‖ ^ 2) +
    2 * (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
      ‖J.tangential (angleParameter scale t)‖ ^ 2) +
    (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
      ‖J.tangential₂ (angleParameter scale t)‖ ^ 2) +
    (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
      ‖J.normal (angleParameter scale t)‖ ^ 2) +
    (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
      ‖J.mixed (angleParameter scale t)‖ ^ 2) +
    (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
      ‖J.normal₂ (angleParameter scale t)‖ ^ 2)

/-- Exact conversion of the whole product-collar slice energy to the physical tangential
fundamental window. -/
theorem scaledWindowSliceEnergy_eq {scale : ℝ} (hscale : 0 < scale)
    (J : ActualCircleH2Jet) :
    scaledWindowSliceEnergy scale J =
      (2 * Real.pi * scale) * fullPhysicalSliceEnergy J := by
  unfold scaledWindowSliceEnergy fullPhysicalSliceEnergy
  rw [integral_norm_sq_comp_angleParameter_window hscale J.value
      (Lp.stronglyMeasurable J.value).aestronglyMeasurable,
    integral_norm_sq_comp_angleParameter_window hscale J.tangential
      (Lp.stronglyMeasurable J.tangential).aestronglyMeasurable,
    integral_norm_sq_comp_angleParameter_window hscale J.tangential₂
      (Lp.stronglyMeasurable J.tangential₂).aestronglyMeasurable,
    integral_norm_sq_comp_angleParameter_window hscale J.normal
      (Lp.stronglyMeasurable J.normal).aestronglyMeasurable,
    integral_norm_sq_comp_angleParameter_window hscale J.mixed
      (Lp.stronglyMeasurable J.mixed).aestronglyMeasurable,
    integral_norm_sq_comp_angleParameter_window hscale J.normal₂
      (Lp.stronglyMeasurable J.normal₂).aestronglyMeasurable]
  ring

/-- Circle-slice energy after the affine tangential change `t ↦ t / scale + π`.
The coefficients are the squared chain-rule factors for the first tangential, second tangential,
and mixed derivatives. -/
def scaledCircleSliceEnergy (scale : ℝ) (J : ActualCircleH2Jet) : ℝ :=
  (∫ x, ‖J.value x‖ ^ 2 ∂AddCircle.haarAddCircle) +
    2 * scale⁻¹ ^ 2 * (∫ x, ‖J.tangential x‖ ^ 2 ∂AddCircle.haarAddCircle) +
    scale⁻¹ ^ 4 * (∫ x, ‖J.tangential₂ x‖ ^ 2 ∂AddCircle.haarAddCircle) +
    (∫ x, ‖J.normal x‖ ^ 2 ∂AddCircle.haarAddCircle) +
    scale⁻¹ ^ 2 * (∫ x, ‖J.mixed x‖ ^ 2 ∂AddCircle.haarAddCircle) +
    (∫ x, ‖J.normal₂ x‖ ^ 2 ∂AddCircle.haarAddCircle)

/-- The corresponding physical-window integral with the inverse-scale factors already inserted. -/
def scaledPhysicalWindowSliceEnergy (scale : ℝ) (J : ActualCircleH2Jet) : ℝ :=
  (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
      ‖J.value (angleParameter scale t)‖ ^ 2) +
    2 * scale⁻¹ ^ 2 * (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
      ‖J.tangential (angleParameter scale t)‖ ^ 2) +
    scale⁻¹ ^ 4 * (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
      ‖J.tangential₂ (angleParameter scale t)‖ ^ 2) +
    (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
      ‖J.normal (angleParameter scale t)‖ ^ 2) +
    scale⁻¹ ^ 2 * (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
      ‖J.mixed (angleParameter scale t)‖ ^ 2) +
    (∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
      ‖J.normal₂ (angleParameter scale t)‖ ^ 2)

/-- Exact six-slot energy conversion including every tangential chain-rule factor. -/
theorem scaledPhysicalWindowSliceEnergy_eq {scale : ℝ} (hscale : 0 < scale)
    (J : ActualCircleH2Jet) :
    scaledPhysicalWindowSliceEnergy scale J =
      (2 * Real.pi * scale) * scaledCircleSliceEnergy scale J := by
  unfold scaledPhysicalWindowSliceEnergy scaledCircleSliceEnergy
  rw [integral_norm_sq_comp_angleParameter_window hscale J.value
      (Lp.stronglyMeasurable J.value).aestronglyMeasurable,
    integral_norm_sq_comp_angleParameter_window hscale J.tangential
      (Lp.stronglyMeasurable J.tangential).aestronglyMeasurable,
    integral_norm_sq_comp_angleParameter_window hscale J.tangential₂
      (Lp.stronglyMeasurable J.tangential₂).aestronglyMeasurable,
    integral_norm_sq_comp_angleParameter_window hscale J.normal
      (Lp.stronglyMeasurable J.normal).aestronglyMeasurable,
    integral_norm_sq_comp_angleParameter_window hscale J.mixed
      (Lp.stronglyMeasurable J.mixed).aestronglyMeasurable,
    integral_norm_sq_comp_angleParameter_window hscale J.normal₂
      (Lp.stronglyMeasurable J.normal₂).aestronglyMeasurable]
  ring

/-- The scale-correct slice energy is bounded by the original product-collar slice energy with
one explicit factor depending only on the fixed localization scale. -/
theorem scaledCircleSliceEnergy_le (scale : ℝ) (J : ActualCircleH2Jet) :
    scaledCircleSliceEnergy scale J ≤
      (1 + scale⁻¹ ^ 2 + scale⁻¹ ^ 4) * fullPhysicalSliceEnergy J := by
  have h0 : 0 ≤ ∫ x, ‖J.value x‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : 0 ≤ ∫ x, ‖J.tangential x‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x, ‖J.tangential₂ x‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hn : 0 ≤ ∫ x, ‖J.normal x‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hm : 0 ≤ ∫ x, ‖J.mixed x‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hn2 : 0 ≤ ∫ x, ‖J.normal₂ x‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ ↦ sq_nonneg _
  unfold scaledCircleSliceEnergy fullPhysicalSliceEnergy
  nlinarith [sq_nonneg scale⁻¹, sq_nonneg (scale⁻¹ ^ 2)]

end SteklovLean.ScaledPeriodicJetEnergy

section AxiomCheck

/-- info: 'SteklovLean.ScaledPeriodicJetEnergy.integral_norm_sq_comp_angleParameter_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ScaledPeriodicJetEnergy.integral_norm_sq_comp_angleParameter_window

/-- info: 'SteklovLean.ScaledPeriodicJetEnergy.scaledWindowSliceEnergy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ScaledPeriodicJetEnergy.scaledWindowSliceEnergy_eq

/-- info: 'SteklovLean.ScaledPeriodicJetEnergy.scaledPhysicalWindowSliceEnergy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ScaledPeriodicJetEnergy.scaledPhysicalWindowSliceEnergy_eq

/-- info: 'SteklovLean.ScaledPeriodicJetEnergy.scaledCircleSliceEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ScaledPeriodicJetEnergy.scaledCircleSliceEnergy_le

end AxiomCheck
