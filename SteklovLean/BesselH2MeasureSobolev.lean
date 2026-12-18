module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.GlobalH2FrequencyMeasure
public import Mathlib.Analysis.Distribution.Sobolev

@[expose] public section

/-!
# Sobolev multipliers as Bessel H² measure classes

Mathlib expresses `H²` membership by saying that the Fourier transform multiplied by
`1 + ‖ξ‖²` belongs to ordinary `L²`.  The Rellich operator in this project uses the equivalent
realization as `L²` for the measure with density `(1 + ‖ξ‖²)²`.  This file proves the exact
conversion between those two representations.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

namespace SteklovLean.BesselH2MeasureSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The scalar Bessel `H²` multiplier. -/
def weight (ξ : E) : ℝ := 1 + ‖ξ‖ ^ 2

/-- The `L²` seminorm for the measure with density `weight²` equals the ordinary `L²`
seminorm after pointwise multiplication by `weight`. -/
theorem eLpNorm_measure_eq_weighted (F : E → ℂ)
    (hF : AEStronglyMeasurable F (volume : Measure E)) :
    eLpNorm F 2 (GlobalH2FrequencyMeasure.measure E) =
      eLpNorm (fun ξ ↦ weight ξ • F ξ) 2 (volume : Measure E) := by
  have hm : AEStronglyMeasurable (fun ξ : E ↦ weight ξ • F ξ) volume :=
    (show Continuous (weight : E → ℝ) by unfold weight; fun_prop).aestronglyMeasurable.smul hF
  unfold GlobalH2FrequencyMeasure.measure
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (hF.mono_ac (withDensity_absolutelyContinuous _ _)),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  change (∫⁻ ξ, ‖F ξ‖ₑ ^ (2 : ℝ) ∂(volume : Measure E).withDensity
      (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 2))) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop)
    (hF.enorm.pow_const _)]
  apply lintegral_congr_ae
  filter_upwards with ξ
  have hw : 0 ≤ weight ξ := by simp [weight]; positivity
  change ENNReal.ofReal (weight ξ ^ 2) * ‖F ξ‖ₑ ^ (2 : ℝ) =
    ‖weight ξ • F ξ‖ₑ ^ (2 : ℝ)
  rw [enorm_smul, ENNReal.rpow_two, ENNReal.rpow_two,
    ENNReal.ofReal_pow hw]
  have he : ‖weight ξ‖ₑ = ENNReal.ofReal (weight ξ) := by
    rw [← ofReal_norm]
    simp only [Real.norm_eq_abs, abs_of_nonneg hw]
  rw [he]
  ring

/-- Ordinary `L²` membership after multiplication by the Bessel `H²` weight is the same
integrability statement as `L²` membership for the Bessel `H²` measure. -/
theorem memLp_measure_of_memLp_weighted {F : E → ℂ}
    (hF : AEStronglyMeasurable F (volume : Measure E))
    (hweighted : MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2 : ℝ) • F ξ) 2 (volume : Measure E)) :
    MemLp F 2 (GlobalH2FrequencyMeasure.measure E) := by
  change MemLp F 2 ((volume : Measure E).withDensity
    (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 2)))
  apply (memLp_two_iff_integrable_sq_norm
    (hF.mono_ac (withDensity_absolutelyContinuous _ _))).2
  rw [integrable_withDensity_iff (by fun_prop) (by simp)]
  have hi := (memLp_two_iff_integrable_sq_norm
    hweighted.aestronglyMeasurable).1 hweighted
  apply hi.congr
  filter_upwards with ξ
  have hw : 0 ≤ (1 + ‖ξ‖ ^ 2 : ℝ) := by positivity
  simp only [ENNReal.toReal_ofReal, sq_nonneg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hw]
  ring

/-- Division by the positive Bessel weight turns ordinary `L²` into the measure realization
of Bessel `H²`. -/
def inverseWeightFunction (u : Lp ℂ 2 (volume : Measure E)) : E → ℂ :=
  fun ξ ↦ (weight ξ)⁻¹ • u ξ

theorem inverseWeightFunction_weighted_ae (u : Lp ℂ 2 (volume : Measure E)) :
    (fun ξ ↦ weight ξ • inverseWeightFunction u ξ) =ᵐ[volume] (u : E → ℂ) := by
  filter_upwards with ξ
  simp only [inverseWeightFunction, smul_smul]
  have hw : weight ξ ≠ 0 := by simp [weight]; positivity
  rw [mul_inv_cancel₀ hw, one_smul]

theorem inverseWeightFunction_memLp (u : Lp ℂ 2 (volume : Measure E)) :
    MemLp (inverseWeightFunction u) 2 (GlobalH2FrequencyMeasure.measure E) := by
  have hwinv : AEStronglyMeasurable (fun ξ : E ↦ (weight ξ)⁻¹) volume := by
    apply Continuous.aestronglyMeasurable
    apply Continuous.inv₀
    · change Continuous (fun ξ : E ↦ 1 + ‖ξ‖ ^ 2)
      fun_prop
    · intro ξ
      simp only [weight]
      positivity
  apply memLp_measure_of_memLp_weighted (F := inverseWeightFunction u)
  · exact hwinv.smul (Lp.aestronglyMeasurable u)
  · exact (Lp.memLp u).ae_eq (inverseWeightFunction_weighted_ae u).symm

theorem norm_inverseWeightFunction_toLp (u : Lp ℂ 2 (volume : Measure E)) :
    ‖(inverseWeightFunction_memLp u).toLp (inverseWeightFunction u)‖ = ‖u‖ := by
  have hwinv : AEStronglyMeasurable (fun ξ : E ↦ (weight ξ)⁻¹) volume := by
    apply Continuous.aestronglyMeasurable
    apply Continuous.inv₀
    · change Continuous (fun ξ : E ↦ 1 + ‖ξ‖ ^ 2)
      fun_prop
    · intro ξ
      simp only [weight]
      positivity
  rw [Lp.norm_toLp, Lp.norm_def,
    eLpNorm_measure_eq_weighted (F := inverseWeightFunction u)
      (hwinv.smul (Lp.aestronglyMeasurable u))]
  rw [eLpNorm_congr_ae (inverseWeightFunction_weighted_ae u)]

/-- The canonical linear isometry from the multiplier realization of Bessel `H²` to its
weighted-measure realization. -/
def fromMultiplier :
    Lp ℂ 2 (volume : Measure E) →ₗᵢ[ℂ]
      Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) := by
  let T : Lp ℂ 2 (volume : Measure E) →ₗ[ℂ]
      Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) :=
    { toFun := fun u ↦ (inverseWeightFunction_memLp u).toLp (inverseWeightFunction u)
      map_add' := by
        intro u v
        apply Lp.ext
        have hleft := (inverseWeightFunction_memLp (u + v)).coeFn_toLp
        have hu := (inverseWeightFunction_memLp u).coeFn_toLp
        have hv := (inverseWeightFunction_memLp v).coeFn_toLp
        have huv := (withDensity_absolutelyContinuous (volume : Measure E)
          (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 2))).ae_eq (Lp.coeFn_add u v)
        have hout := Lp.coeFn_add
          ((inverseWeightFunction_memLp u).toLp (inverseWeightFunction u))
          ((inverseWeightFunction_memLp v).toLp (inverseWeightFunction v))
        filter_upwards [hleft, hu, hv, huv, hout] with ξ hl hui hvi huvi ho
        rw [hl, ho]
        change inverseWeightFunction (u + v) ξ =
          ((inverseWeightFunction_memLp u).toLp (inverseWeightFunction u) : E → ℂ) ξ +
          ((inverseWeightFunction_memLp v).toLp (inverseWeightFunction v) : E → ℂ) ξ
        rw [hui, hvi]
        simp only [inverseWeightFunction, Pi.add_apply] at huvi ⊢
        rw [huvi, smul_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        have hleft := (inverseWeightFunction_memLp (c • u)).coeFn_toLp
        have hu := (inverseWeightFunction_memLp u).coeFn_toLp
        have hcu := (withDensity_absolutelyContinuous (volume : Measure E)
          (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 2))).ae_eq (Lp.coeFn_smul c u)
        have hout := Lp.coeFn_smul c
          ((inverseWeightFunction_memLp u).toLp (inverseWeightFunction u))
        filter_upwards [hleft, hu, hcu, hout] with ξ hl hui hcui ho
        simp only [RingHom.id_apply]
        rw [hl, ho]
        change inverseWeightFunction (c • u) ξ =
          c • ((inverseWeightFunction_memLp u).toLp (inverseWeightFunction u) : E → ℂ) ξ
        rw [hui]
        simp only [inverseWeightFunction, Pi.smul_apply] at hcui ⊢
        rw [hcui, smul_comm] }
  exact ⟨T, norm_inverseWeightFunction_toLp⟩

/-- The isometry has the expected pointwise representative in the weighted measure. -/
theorem fromMultiplier_coe_ae (u : Lp ℂ 2 (volume : Measure E)) :
    (fromMultiplier u : E → ℂ) =ᵐ[GlobalH2FrequencyMeasure.measure E]
      inverseWeightFunction u := by
  exact (inverseWeightFunction_memLp u).coeFn_toLp

/-- After forgetting the measure weight, multiplying the resulting representative by the
Bessel weight recovers the original multiplier class. -/
theorem weighted_toFrequencyL2_fromMultiplier_ae (u : Lp ℂ 2 (volume : Measure E)) :
    (fun ξ ↦ weight ξ •
      (GlobalH2FrequencyMeasure.toFrequencyL2 E (fromMultiplier u) : E → ℂ) ξ)
      =ᵐ[volume] (u : E → ℂ) := by
  have hr := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
    (E := ℂ) (p := 2) (μ := GlobalH2FrequencyMeasure.measure E)
    (ν := (volume : Measure E)) (GlobalH2FrequencyMeasure.volume_le E) (fromMultiplier u)
  have hr' :
      (GlobalH2FrequencyMeasure.toFrequencyL2 E (fromMultiplier u) : E → ℂ) =ᵐ[volume]
        (fromMultiplier u : E → ℂ) := by
    simpa only [GlobalH2FrequencyMeasure.toFrequencyL2] using hr
  have hf := (fromMultiplier_coe_ae u).filter_mono
    (ae_mono (GlobalH2FrequencyMeasure.volume_le E))
  filter_upwards [hr', hf, inverseWeightFunction_weighted_ae u] with ξ hrξ hfξ huξ
  rw [hrξ, hfξ]
  exact huξ


end SteklovLean.BesselH2MeasureSobolev

section AxiomCheck

/-- info: 'SteklovLean.BesselH2MeasureSobolev.memLp_measure_of_memLp_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BesselH2MeasureSobolev.memLp_measure_of_memLp_weighted

/-- info: 'SteklovLean.BesselH2MeasureSobolev.norm_inverseWeightFunction_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BesselH2MeasureSobolev.norm_inverseWeightFunction_toLp

/-- info: 'SteklovLean.BesselH2MeasureSobolev.fromMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BesselH2MeasureSobolev.fromMultiplier

/-- info: 'SteklovLean.BesselH2MeasureSobolev.weighted_toFrequencyL2_fromMultiplier_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BesselH2MeasureSobolev.weighted_toFrequencyL2_fromMultiplier_ae


end AxiomCheck
