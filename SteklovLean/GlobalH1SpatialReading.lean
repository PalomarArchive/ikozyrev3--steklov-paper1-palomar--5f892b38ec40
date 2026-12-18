module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.GlobalH1FrequencyMeasure
public import SteklovLean.CompactWeakSchwartz

@[expose] public section

/-!
# Physical readings of the Fourier H¹ carrier

The Bessel H¹ measure controls the value and directional frequency multipliers in ordinary L².
Inverse Fourier transformation gives bounded physical readings, and uniqueness of tempered
L² distributions identifies the directional reading with any genuine weak derivative.
-/

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter
open scoped SchwartzMap LineDeriv Real ENNReal

namespace SteklovLean.GlobalH1SpatialReading

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem multiplier_eLpNorm_le (F : E → ℂ)
    (hF : AEStronglyMeasurable F (volume : Measure E))
    (a : E → ℂ) (ham : AEStronglyMeasurable a volume) (ha : ∀ ξ, ‖a ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2) :
    eLpNorm (fun ξ ↦ a ξ * F ξ) 2 (volume : Measure E) ≤
      eLpNorm F 2 (GlobalH1FrequencyMeasure.measure E) := by
  unfold GlobalH1FrequencyMeasure.measure
  have hm : AEStronglyMeasurable (fun ξ ↦ a ξ * F ξ) volume := ham.mul hF
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (hF.mono_ac (withDensity_absolutelyContinuous _ _))]
  simp only [ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  change _ ≤ ∫⁻ ξ, ‖F ξ‖ₑ ^ (2 : ℝ) ∂(volume : Measure E).withDensity
    (fun ξ : E ↦ ENNReal.ofReal (1 + ‖ξ‖ ^ 2))
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (hF.enorm.pow_const _)]
  apply lintegral_mono
  intro ξ
  change ‖a ξ * F ξ‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (1 + ‖ξ‖ ^ 2) * ‖F ξ‖ₑ ^ (2 : ℝ)
  rw [enorm_mul, ENNReal.rpow_two, ENNReal.rpow_two, mul_pow]
  apply mul_le_mul' _ le_rfl
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (ha ξ)

variable (a : E → ℂ) (ham : Continuous a) (ha : ∀ ξ, ‖a ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2)
include ham ha

theorem multiplier_memLp (F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E)) :
    MemLp (fun ξ ↦ a ξ * F ξ) 2 (volume : Measure E) := by
  have hF := (Lp.aestronglyMeasurable F).mono_measure
    (GlobalH1FrequencyMeasure.volume_le E)
  exact (multiplier_eLpNorm_le F hF a ham.aestronglyMeasurable ha).trans_lt
    (Lp.memLp F).eLpNorm_lt_top

def multiplierClass (F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E)) :
    Lp ℂ 2 (volume : Measure E) :=
  (multiplier_memLp a ham ha F).toLp _

theorem multiplierClass_coe_ae (F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E)) :
    (multiplierClass a ham ha F : E → ℂ) =ᵐ[volume] fun ξ ↦ a ξ * F ξ :=
  (multiplier_memLp a ham ha F).coeFn_toLp

def multiplierLinear : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E) →ₗ[ℂ]
    Lp ℂ 2 (volume : Measure E) where
  toFun := multiplierClass a ham ha
  map_add' F G := by
    apply Lp.ext
    have hFG := (Lp.coeFn_add F G).filter_mono
      (ae_mono (GlobalH1FrequencyMeasure.volume_le E))
    filter_upwards [multiplierClass_coe_ae a ham ha (F + G),
      multiplierClass_coe_ae a ham ha F, multiplierClass_coe_ae a ham ha G,
      Lp.coeFn_add (multiplierClass a ham ha F) (multiplierClass a ham ha G), hFG]
      with ξ hsum hF hG hadd hFG
    rw [hsum, hadd, Pi.add_apply, hF, hG, hFG, Pi.add_apply, mul_add]
  map_smul' c F := by
    apply Lp.ext
    have hcF := (Lp.coeFn_smul c F).filter_mono
      (ae_mono (GlobalH1FrequencyMeasure.volume_le E))
    filter_upwards [multiplierClass_coe_ae a ham ha (c • F),
      multiplierClass_coe_ae a ham ha F,
      Lp.coeFn_smul c (multiplierClass a ham ha F), hcF] with ξ hsum hF hsmul hcF
    simp only [RingHom.id_apply]
    rw [hsum, hsmul, Pi.smul_apply, hF, hcF, Pi.smul_apply]
    simp only [smul_eq_mul, mul_left_comm]

theorem norm_multiplierLinear_le (F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E)) :
    ‖multiplierLinear a ham ha F‖ ≤ ‖F‖ := by
  change ‖(multiplier_memLp a ham ha F).toLp _‖ ≤ ‖F‖
  rw [Lp.norm_toLp, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top F)
  exact multiplier_eLpNorm_le F
    ((Lp.aestronglyMeasurable F).mono_measure (GlobalH1FrequencyMeasure.volume_le E)) a
    ham.aestronglyMeasurable ha

def multiplier : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E) →L[ℂ]
    Lp ℂ 2 (volume : Measure E) :=
  (multiplierLinear a ham ha).mkContinuous 1 (fun F ↦ by
    simpa using norm_multiplierLinear_le a ham ha F)

omit ham ha

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem direction_bound (m : E) (hm : ‖m‖ ≤ 1) (ξ : E) :
    ‖(inner ℝ ξ m : ℂ)‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h := (abs_real_inner_le_norm ξ m).trans
    (mul_le_of_le_one_right (norm_nonneg ξ) hm)
  have hs := mul_self_le_mul_self (abs_nonneg (inner ℝ ξ m)) h
  nlinarith

def directionFrequency (m : E) (hm : ‖m‖ ≤ 1) :
    Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E) →L[ℂ]
      Lp ℂ 2 (volume : Measure E) :=
  (2 * π * Complex.I) • multiplier (fun ξ : E ↦ (inner ℝ ξ m : ℂ))
    (by fun_prop) (direction_bound m hm)

def directionSpatial (m : E) (hm : ‖m‖ ≤ 1) :
    Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E) →L[ℂ]
      Lp ℂ 2 (volume : Measure E) :=
  (Lp.fourierTransformₗᵢ E ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
    (directionFrequency m hm)

theorem directionFrequency_coe_ae (m : E) (hm : ‖m‖ ≤ 1)
    (F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E)) :
    (directionFrequency m hm F : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * π * Complex.I) * (inner ℝ ξ m : ℂ) * F ξ := by
  have h := multiplierClass_coe_ae (fun ξ : E ↦ (inner ℝ ξ m : ℂ))
    (by fun_prop) (direction_bound m hm) F
  have hc := Lp.coeFn_smul (2 * π * Complex.I)
    (multiplier (fun ξ : E ↦ (inner ℝ ξ m : ℂ))
      (by fun_prop) (direction_bound m hm) F)
  filter_upwards [h, hc] with ξ hξ hcξ
  change (((2 * π * Complex.I) • multiplier
    (fun ξ : E ↦ (inner ℝ ξ m : ℂ)) (by fun_prop) (direction_bound m hm) F :
      Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ = _
  rw [hcξ]
  change (2 * π * Complex.I) * multiplierClass (fun ξ : E ↦ (inner ℝ ξ m : ℂ))
    (by fun_prop) (direction_bound m hm) F ξ = _
  rw [hξ]
  ring

theorem inverseFourier_multiplier_eq (q r f g : Lp ℂ 2 (volume : Measure E)) (m : E)
    (hr : (r : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * π * Complex.I) * (inner ℝ ξ m : ℂ) * q ξ)
    (hf : 𝓕⁻ q = f)
    (hg : ∂_{m} (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))) :
    𝓕⁻ r = g := by
  have hdist : (r : 𝓢'(E, ℂ)) =
      (2 * π * Complex.I) • smulLeftCLM ℂ (fun ξ : E ↦ (inner ℝ ξ m : ℂ))
        (q : 𝓢'(E, ℂ)) := by
    ext φ
    rw [smul_apply, smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    simp only [SchwartzMap.smulLeftCLM_apply_apply (show
      (fun ξ : E ↦ (inner ℝ ξ m : ℂ)).HasTemperateGrowth by fun_prop)]
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [hr] with ξ hξ
    rw [hξ]
    simp only [smul_eq_mul]
    ring
  have hinj : Function.Injective
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  apply hinj
  change ((𝓕⁻ r : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))
  rw [← Lp.fourierInv_toTemperedDistribution_eq, hdist,
    ← TemperedDistribution.lineDerivOp_fourierInv_eq,
    Lp.fourierInv_toTemperedDistribution_eq, hf, hg]

theorem directionSpatial_eq_of_distribution
    (F : Lp ℂ 2 (GlobalH1FrequencyMeasure.measure E))
    (f g : Lp ℂ 2 (volume : Measure E)) (m : E) (hm : ‖m‖ ≤ 1)
    (hf : GlobalH1FrequencyMeasure.toSpatialL2 E F = f)
    (hg : ∂_{m} (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))) :
    directionSpatial m hm F = g := by
  apply inverseFourier_multiplier_eq (GlobalH1FrequencyMeasure.toFrequencyL2 E F) (directionFrequency m hm F) f g m
    _ hf hg
  have hq := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
    (GlobalH1FrequencyMeasure.volume_le E) F
  filter_upwards [directionFrequency_coe_ae m hm F, hq] with ξ hr hqξ
  exact hr.trans (by rw [show (GlobalH1FrequencyMeasure.toFrequencyL2 E F : E → ℂ) ξ = F ξ from hqξ])

end GlobalH1SpatialReading
end SteklovLean

section AxiomCheck


/-- info: 'SteklovLean.GlobalH1SpatialReading.multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH1SpatialReading.multiplier

/-- info: 'SteklovLean.GlobalH1SpatialReading.norm_multiplierLinear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH1SpatialReading.norm_multiplierLinear_le

/-- info: 'SteklovLean.GlobalH1SpatialReading.directionSpatial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH1SpatialReading.directionSpatial

/-- info: 'SteklovLean.GlobalH1SpatialReading.directionFrequency_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH1SpatialReading.directionFrequency_coe_ae

/-- info: 'SteklovLean.GlobalH1SpatialReading.inverseFourier_multiplier_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH1SpatialReading.inverseFourier_multiplier_eq

/-- info: 'SteklovLean.GlobalH1SpatialReading.directionSpatial_eq_of_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH1SpatialReading.directionSpatial_eq_of_distribution

end AxiomCheck
