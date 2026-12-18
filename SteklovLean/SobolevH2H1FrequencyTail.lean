module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# Uniform high-frequency decay from H² to H¹

This is the quantitative high-frequency half of the local Rellich theorem.  Outside the frequency
ball of radius `R ≥ 1`, the Bessel `H¹` density is at most `R⁻²` times the Bessel `H²` density.
Consequently a bounded H² family has uniformly small H¹ Fourier tails.

The complementary low-frequency compactness uses common compact spatial support and remains to be
proved; the whole-space inclusion H² → H¹ is not compact because of translations.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace SteklovLean.SobolevH2H1FrequencyTail

variable {E F : Type*}

/-- Pointwise comparison of the Bessel weights on frequencies of norm at least `R`. -/
theorem weight_le [NormedAddCommGroup E] {R : ℝ} (hR : 1 ≤ R) {x : E} (hx : R ≤ ‖x‖) :
    1 + ‖x‖ ^ 2 ≤ R⁻¹ ^ 2 * (1 + ‖x‖ ^ 2) ^ 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hA : R ^ 2 ≤ 1 + ‖x‖ ^ 2 := by
    have hs : R * R ≤ ‖x‖ * ‖x‖ := mul_self_le_mul_self hR0.le hx
    nlinarith
  rw [inv_pow, ← div_eq_inv_mul]
  apply (le_div_iff₀ (sq_pos_of_pos hR0)).2
  nlinarith [sq_nonneg (1 + ‖x‖ ^ 2)]

/-- Uniform `H² → H¹` suppression outside a Fourier ball.  The theorem is stated for an arbitrary
frequency-side field, so it applies directly to the Fourier representative of a weak H² jet. -/
theorem tail_lintegral_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] {R : ℝ} (hR : 1 ≤ R) (f : E → F)
    (hf : AEStronglyMeasurable f (volume : Measure E)) :
    (∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (1 + ‖x‖ ^ 2) * ‖f x‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (R⁻¹ ^ 2) *
        ∫⁻ x in {x | R ≤ ‖x‖},
          ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ 2) * ‖f x‖ₑ ^ (2 : ℝ) := by
  let S : Set E := {x | R ≤ ‖x‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  have hw : Measurable (fun x : E ↦ ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ 2)) := by
    fun_prop
  have hmeas : AEMeasurable
      (fun x ↦ ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ 2) * ‖f x‖ₑ ^ (2 : ℝ))
      ((volume : Measure E).restrict S) :=
    (hw.aemeasurable.mul (hf.enorm.pow_const _)).mono_measure Measure.restrict_le_self
  change (∫⁻ x, ENNReal.ofReal (1 + ‖x‖ ^ 2) * ‖f x‖ₑ ^ (2 : ℝ)
      ∂((volume : Measure E).restrict S)) ≤ _
  rw [← lintegral_const_mul'' _ hmeas]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with x hx
  calc
    ENNReal.ofReal (1 + ‖x‖ ^ 2) * ‖f x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (R⁻¹ ^ 2 * (1 + ‖x‖ ^ 2) ^ 2) * ‖f x‖ₑ ^ (2 : ℝ) :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (weight_le hR hx)) (by positivity)
    _ = ENNReal.ofReal (R⁻¹ ^ 2) *
        (ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ 2) * ‖f x‖ₑ ^ (2 : ℝ)) := by
      rw [ENNReal.ofReal_mul (sq_nonneg R⁻¹)]
      ring

end SteklovLean.SobolevH2H1FrequencyTail

section AxiomCheck

/-- info: 'SteklovLean.SobolevH2H1FrequencyTail.weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SobolevH2H1FrequencyTail.weight_le

/-- info: 'SteklovLean.SobolevH2H1FrequencyTail.tail_lintegral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SobolevH2H1FrequencyTail.tail_lintegral_le

end AxiomCheck
