module

public import SteklovLean.GlobalH2FrequencyMeasure
public import SteklovLean.GlobalH1SpatialReading

@[expose] public section

/-! # Physical second-derivative readings of the Fourier H2 carrier -/

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter
open scoped ENNReal LineDeriv SchwartzMap

namespace SteklovLean.GlobalH2SpatialReading

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A frequency multiplier dominated by the Bessel H2 weight maps the
Fourier H2 carrier contractively to ordinary L2. -/
theorem multiplier_eLpNorm_le (F : E → ℂ)
    (hF : AEStronglyMeasurable F (volume : Measure E))
    (a : E → ℂ) (ham : AEStronglyMeasurable a volume) (ha : ∀ ξ, ‖a ξ‖ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2) :
    eLpNorm (fun ξ ↦ a ξ * F ξ) 2 (volume : Measure E) ≤
      eLpNorm F 2 (GlobalH2FrequencyMeasure.measure E) := by
  unfold GlobalH2FrequencyMeasure.measure
  have hm : AEStronglyMeasurable (fun ξ ↦ a ξ * F ξ) volume := ham.mul hF
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (hF.mono_ac (withDensity_absolutelyContinuous _ _))]
  simp only [ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  change _ ≤ ∫⁻ ξ, ‖F ξ‖ₑ ^ (2 : ℝ) ∂(volume : Measure E).withDensity
    (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 2))
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (hF.enorm.pow_const _)]
  apply lintegral_mono
  intro ξ
  change ‖a ξ * F ξ‖ₑ ^ (2 : ℝ) ≤
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 2) * ‖F ξ‖ₑ ^ (2 : ℝ)
  rw [enorm_mul, ENNReal.rpow_two, ENNReal.rpow_two, mul_pow]
  apply mul_le_mul' _ le_rfl
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (ha ξ)

variable (a : E → ℂ) (ham : Continuous a)
  (ha : ∀ ξ, ‖a ξ‖ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2)

include ham ha

theorem multiplier_memLp (F : Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E)) :
    MemLp (fun ξ ↦ a ξ * F ξ) 2 (volume : Measure E) := by
  have hF := (Lp.aestronglyMeasurable F).mono_measure
    (GlobalH2FrequencyMeasure.volume_le E)
  exact (multiplier_eLpNorm_le F hF a ham.aestronglyMeasurable ha).trans_lt
    (Lp.memLp F).eLpNorm_lt_top

def multiplierClass (F : Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E)) :
    Lp ℂ 2 (volume : Measure E) :=
  (multiplier_memLp a ham ha F).toLp _

theorem multiplierClass_coe_ae (F : Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E)) :
    (multiplierClass a ham ha F : E → ℂ) =ᵐ[volume] fun ξ ↦ a ξ * F ξ :=
  (multiplier_memLp a ham ha F).coeFn_toLp

def multiplierLinear : Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) →ₗ[ℂ]
    Lp ℂ 2 (volume : Measure E) where
  toFun := multiplierClass a ham ha
  map_add' F G := by
    apply Lp.ext
    have hFG := (Lp.coeFn_add F G).filter_mono
      (ae_mono (GlobalH2FrequencyMeasure.volume_le E))
    filter_upwards [multiplierClass_coe_ae a ham ha (F + G),
      multiplierClass_coe_ae a ham ha F, multiplierClass_coe_ae a ham ha G,
      Lp.coeFn_add (multiplierClass a ham ha F) (multiplierClass a ham ha G), hFG]
      with ξ hsum hF hG hadd hFG
    rw [hsum, hadd, Pi.add_apply, hF, hG, hFG, Pi.add_apply, mul_add]
  map_smul' c F := by
    apply Lp.ext
    have hcF := (Lp.coeFn_smul c F).filter_mono
      (ae_mono (GlobalH2FrequencyMeasure.volume_le E))
    filter_upwards [multiplierClass_coe_ae a ham ha (c • F),
      multiplierClass_coe_ae a ham ha F,
      Lp.coeFn_smul c (multiplierClass a ham ha F), hcF] with ξ hsum hF hsmul hcF
    simp only [RingHom.id_apply]
    rw [hsum, hsmul, Pi.smul_apply, hF, hcF, Pi.smul_apply]
    simp only [smul_eq_mul, mul_left_comm]

theorem norm_multiplierLinear_le (F : Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E)) :
    ‖multiplierLinear a ham ha F‖ ≤ ‖F‖ := by
  change ‖(multiplier_memLp a ham ha F).toLp _‖ ≤ ‖F‖
  rw [Lp.norm_toLp, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top F)
  exact multiplier_eLpNorm_le F
    ((Lp.aestronglyMeasurable F).mono_measure (GlobalH2FrequencyMeasure.volume_le E)) a
    ham.aestronglyMeasurable ha

def multiplier : Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) →L[ℂ]
    Lp ℂ 2 (volume : Measure E) :=
  (multiplierLinear a ham ha).mkContinuous 1 (fun F ↦ by
    simpa using norm_multiplierLinear_le a ham ha F)

omit ham ha

/-- The product of two unit directional symbols is dominated by the H2 weight. -/
theorem secondMultiplier_bound (m n : E) (hm : ‖m‖ ≤ 1) (hn : ‖n‖ ≤ 1) (ξ : E) :
    ‖(inner ℝ ξ m : ℂ) * (inner ℝ ξ n : ℂ)‖ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 := by
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hm' := (abs_real_inner_le_norm ξ m).trans
    (mul_le_of_le_one_right (norm_nonneg ξ) hm)
  have hn' := (abs_real_inner_le_norm ξ n).trans
    (mul_le_of_le_one_right (norm_nonneg ξ) hn)
  have hmn := mul_le_mul hm' hn' (abs_nonneg _) (norm_nonneg ξ)
  have hs := mul_self_le_mul_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hmn
  nlinarith [sq_nonneg ‖ξ‖]

/-- The unscaled second-direction frequency multiplier. -/
def secondMultiplier (m n : E) (hm : ‖m‖ ≤ 1) (hn : ‖n‖ ≤ 1) :
    Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) →L[ℂ]
      Lp ℂ 2 (volume : Measure E) :=
  multiplier (fun ξ : E ↦ (inner ℝ ξ m : ℂ) * (inner ℝ ξ n : ℂ))
    (by fun_prop) (secondMultiplier_bound m n hm hn)

/-- Physical inverse-Fourier reading with the Fourier derivative normalization. -/
def secondFrequency (m n : E) (hm : ‖m‖ ≤ 1) (hn : ‖n‖ ≤ 1) :
    Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) →L[ℂ]
      Lp ℂ 2 (volume : Measure E) :=
  ((2 * Real.pi * Complex.I) ^ 2) • secondMultiplier m n hm hn

/-- The second-frequency reading has the literal product symbol almost everywhere. -/
theorem secondFrequency_coe_ae (m n : E) (hm : ‖m‖ ≤ 1) (hn : ‖n‖ ≤ 1)
    (F : Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E)) :
    (secondFrequency m n hm hn F : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * Complex.I) ^ 2 *
        ((inner ℝ ξ m : ℂ) * (inner ℝ ξ n : ℂ)) * F ξ := by
  have hc := Lp.coeFn_smul ((2 * Real.pi * Complex.I) ^ 2)
    (secondMultiplier m n hm hn F)
  have hm' := multiplierClass_coe_ae
    (fun ξ : E ↦ (inner ℝ ξ m : ℂ) * (inner ℝ ξ n : ℂ))
    (by fun_prop) (secondMultiplier_bound m n hm hn) F
  filter_upwards [hc, hm'] with ξ hcξ hmξ
  rw [show secondFrequency m n hm hn F =
      ((2 * Real.pi * Complex.I) ^ 2) • secondMultiplier m n hm hn F from rfl,
    hcξ]
  change (2 * Real.pi * Complex.I) ^ 2 * secondMultiplier m n hm hn F ξ = _
  rw [show secondMultiplier m n hm hn F ξ =
    ((inner ℝ ξ m : ℂ) * (inner ℝ ξ n : ℂ)) * F ξ from hmξ]
  ring

/-- Physical inverse-Fourier reading with the Fourier derivative normalization. -/
def secondSpatial (m n : E) (hm : ‖m‖ ≤ 1) (hn : ‖n‖ ≤ 1) :
    Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) →L[ℂ]
      Lp ℂ 2 (volume : Measure E) :=
  (Lp.fourierTransformₗᵢ E ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
    (secondFrequency m n hm hn)

set_option maxHeartbeats 2000000 in
theorem norm_secondSpatial_le (m n : E) (hm : ‖m‖ ≤ 1) (hn : ‖n‖ ≤ 1)
    (F : Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E)) :
    ‖secondSpatial m n hm hn F‖ ≤ (2 * Real.pi) ^ 2 * ‖F‖ := by
  rw [secondSpatial, ContinuousLinearMap.comp_apply]
  have hiso :
      ‖(Lp.fourierTransformₗᵢ E ℂ).symm.toLinearIsometry.toContinuousLinearMap
        (secondFrequency m n hm hn F)‖ = ‖secondFrequency m n hm hn F‖ := by
    exact LinearIsometry.norm_map _ _
  rw [hiso]
  rw [secondFrequency, ContinuousLinearMap.smul_apply, norm_smul]
  have hmul := norm_multiplierLinear_le
    (fun ξ : E ↦ (inner ℝ ξ m : ℂ) * (inner ℝ ξ n : ℂ))
    (by fun_prop) (secondMultiplier_bound m n hm hn) F
  change ‖secondMultiplier m n hm hn F‖ ≤ ‖F‖ at hmul
  have hs : ‖((2 * Real.pi * Complex.I) ^ 2 : ℂ)‖ = (2 * Real.pi) ^ 2 := by
    rw [Complex.norm_pow, Complex.norm_mul, Complex.norm_mul, Complex.norm_I, mul_one]
    norm_num [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hs]
  exact mul_le_mul_of_nonneg_left hmul (sq_nonneg (2 * Real.pi))

/-- Whenever the first and second distributional directional derivatives
are represented by L2 functions, the Fourier H2 reading recovers the actual
second derivative. -/
theorem secondSpatial_eq_of_distribution
    (F : Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E))
    (f g₁ g₂ : Lp ℂ 2 (volume : Measure E))
    (m n : E) (hm : ‖m‖ ≤ 1) (hn : ‖n‖ ≤ 1)
    (hf : GlobalH2FrequencyMeasure.toSpatialL2 E F = f)
    (hg₁ : ∂_{m} (f : 𝓢'(E, ℂ)) = (g₁ : 𝓢'(E, ℂ)))
    (hg₂ : ∂_{n} (g₁ : 𝓢'(E, ℂ)) = (g₂ : 𝓢'(E, ℂ))) :
    secondSpatial m n hm hn F = g₂ := by
  let H₁ := GlobalH2FrequencyMeasure.inclusion E F
  let q := GlobalH2FrequencyMeasure.toFrequencyL2 E F
  let r₁ := GlobalH1SpatialReading.directionFrequency m hm H₁
  let r₂ := secondFrequency m n hm hn F
  have hqF := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
    (GlobalH2FrequencyMeasure.volume_le E) F
  have hH₁F := (LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
    (GlobalH2FrequencyMeasure.h1Measure_le E) F).filter_mono
      (ae_mono (GlobalH1FrequencyMeasure.volume_le E))
  have hr₁ := GlobalH1SpatialReading.directionFrequency_coe_ae m hm H₁
  have hr₁q : (r₁ : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * Complex.I) * (inner ℝ ξ m : ℂ) * q ξ := by
    filter_upwards [hr₁, hqF, hH₁F] with ξ hrξ hqξ hHξ
    dsimp only [r₁, H₁] at hrξ
    change q ξ = F ξ at hqξ
    change H₁ ξ = F ξ at hHξ
    rw [hrξ, hHξ, hqξ]
  have hf₁ : 𝓕⁻ r₁ = g₁ := by
    apply GlobalH1SpatialReading.inverseFourier_multiplier_eq q r₁ f g₁ m hr₁q
    · exact hf
    · exact hg₁
  have hr₂ := secondFrequency_coe_ae m n hm hn F
  have hr₂r₁ : (r₂ : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * Complex.I) * (inner ℝ ξ n : ℂ) * r₁ ξ := by
    filter_upwards [hr₂, hr₁q, hqF] with ξ hr₂ξ hr₁ξ hqξ
    change r₂ ξ = (2 * Real.pi * Complex.I) ^ 2 *
      ((inner ℝ ξ m : ℂ) * (inner ℝ ξ n : ℂ)) * F ξ at hr₂ξ
    change q ξ = F ξ at hqξ
    rw [hr₂ξ, hr₁ξ, hqξ]
    ring
  change 𝓕⁻ r₂ = g₂
  exact GlobalH1SpatialReading.inverseFourier_multiplier_eq r₁ r₂ g₁ g₂ n
    hr₂r₁ hf₁ hg₂

end SteklovLean.GlobalH2SpatialReading

section AxiomCheck

/-- info: 'SteklovLean.GlobalH2SpatialReading.multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2SpatialReading.multiplier

/-- info: 'SteklovLean.GlobalH2SpatialReading.secondMultiplier_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2SpatialReading.secondMultiplier_bound

/-- info: 'SteklovLean.GlobalH2SpatialReading.secondMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2SpatialReading.secondMultiplier

/-- info: 'SteklovLean.GlobalH2SpatialReading.secondFrequency_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2SpatialReading.secondFrequency_coe_ae

/-- info: 'SteklovLean.GlobalH2SpatialReading.secondSpatial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2SpatialReading.secondSpatial

/-- info: 'SteklovLean.GlobalH2SpatialReading.norm_secondSpatial_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2SpatialReading.norm_secondSpatial_le

/-- info: 'SteklovLean.GlobalH2SpatialReading.secondSpatial_eq_of_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2SpatialReading.secondSpatial_eq_of_distribution

end AxiomCheck
