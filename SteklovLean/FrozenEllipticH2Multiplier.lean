module

public import SteklovLean.ConstantEllipticSymbol
public import SteklovLean.BesselH2MeasureSobolev
public import SteklovLean.ExplicitLaplacianH2

@[expose] public section

/-! # The frozen elliptic inverse multiplier as a Bessel H2 class -/

noncomputable section

open MeasureTheory Filter FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap

namespace SteklovLean.FrozenEllipticH2Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (q : E → ℝ) (hqcont : Continuous q) (hq0 : ∀ ξ, 0 ≤ q ξ)
  (C : ℝ) (hC : 1 ≤ C) (hell : ∀ ξ, ‖ξ‖ ^ 2 ≤ C * q ξ)

/-- Pointwise division by the positive frozen symbol `1+q`. -/
def inverseFunction (u : Lp ℂ 2 (volume : Measure E)) : E → ℂ :=
  fun ξ ↦ ((1 + q ξ)⁻¹ : ℝ) • u ξ

include hqcont hq0 in
theorem inverseFunction_aestronglyMeasurable (u : Lp ℂ 2 (volume : Measure E)) :
    AEStronglyMeasurable (inverseFunction q u) (volume : Measure E) := by
  have hinv : Continuous (fun ξ ↦ (1 + q ξ)⁻¹) := by
    apply Continuous.inv₀ (continuous_const.add hqcont)
    intro ξ
    change 1 + q ξ ≠ 0
    nlinarith [hq0 ξ]
  exact hinv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)

include hq0 hC hell in
theorem weighted_inverse_norm_le (u : Lp ℂ 2 (volume : Measure E)) (ξ : E) :
    ‖(1 + ‖ξ‖ ^ 2 : ℝ) • inverseFunction q u ξ‖ ≤ C * ‖u ξ‖ := by
  rw [inverseFunction, ← mul_smul, norm_smul, Real.norm_eq_abs]
  have hd : 0 < 1 + q ξ := by nlinarith [hq0 ξ]
  have hratio : |(1 + ‖ξ‖ ^ 2) * (1 + q ξ)⁻¹| ≤ C := by
    simpa only [div_eq_mul_inv] using
      ConstantEllipticSymbol.bessel_div_frozen_le (sq_nonneg ‖ξ‖)
        (hq0 ξ) hC (hell ξ)
  exact mul_le_mul_of_nonneg_right hratio (norm_nonneg _)

include hqcont hq0 hC hell in
theorem inverseFunction_memLp (u : Lp ℂ 2 (volume : Measure E)) :
    MemLp (inverseFunction q u) 2 (GlobalH2FrequencyMeasure.measure E) := by
  apply BesselH2MeasureSobolev.memLp_measure_of_memLp_weighted
    (inverseFunction_aestronglyMeasurable q hqcont hq0 u)
  apply ((Lp.memLp u).norm.const_mul C).mono'
  · exact ((continuous_const.add (continuous_norm.pow 2)).aestronglyMeasurable.smul
      (inverseFunction_aestronglyMeasurable q hqcont hq0 u))
  · filter_upwards with ξ
    exact weighted_inverse_norm_le q hq0 C hC hell u ξ

/-- The frozen inverse multiplier as an element of the existing weighted H2 carrier. -/
def inverseClass (u : Lp ℂ 2 (volume : Measure E)) :
    Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) :=
  (inverseFunction_memLp q hqcont hq0 C hC hell u).toLp (inverseFunction q u)

theorem inverseClass_coe_ae (u : Lp ℂ 2 (volume : Measure E)) :
    (inverseClass q hqcont hq0 C hC hell u : E → ℂ) =ᵐ[
      GlobalH2FrequencyMeasure.measure E] inverseFunction q u :=
  (inverseFunction_memLp q hqcont hq0 C hC hell u).coeFn_toLp

include hqcont hq0 hC hell in
/-- The frozen inverse multiplier has operator bound `C`. -/
theorem norm_inverseClass_le (u : Lp ℂ 2 (volume : Measure E)) :
    ‖inverseClass q hqcont hq0 C hC hell u‖ ≤ C * ‖u‖ := by
  rw [inverseClass, Lp.norm_toLp, Lp.norm_def,
    BesselH2MeasureSobolev.eLpNorm_measure_eq_weighted
      (inverseFunction q u) (inverseFunction_aestronglyMeasurable q hqcont hq0 u)]
  have hnorm : eLpNorm
      (fun ξ ↦ (1 + ‖ξ‖ ^ 2 : ℝ) • inverseFunction q u ξ) 2 volume ≤
      eLpNorm (C • (u : E → ℂ)) 2 volume := by
    apply eLpNorm_mono_ae ((show Continuous (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2 : ℝ)) by fun_prop).aestronglyMeasurable.smul
      (inverseFunction_aestronglyMeasurable q hqcont hq0 u))
    filter_upwards with ξ
    change ‖(1 + ‖ξ‖ ^ 2 : ℝ) • inverseFunction q u ξ‖ ≤ ‖C • u ξ‖
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (hC.trans' zero_le_one)] using weighted_inverse_norm_le q hq0 C hC hell u ξ
  calc
    _ ≤ (eLpNorm (C • (u : E → ℂ)) 2 volume).toReal :=
      ENNReal.toReal_mono (by
        rw [eLpNorm_const_smul]
        exact ENNReal.mul_ne_top enorm_ne_top (Lp.eLpNorm_ne_top u)) hnorm
    _ = C * ‖u‖ := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Lp.norm_def]
      change ‖C‖ * (eLpNorm (u : E → ℂ) 2 volume).toReal =
        C * (eLpNorm (u : E → ℂ) 2 volume).toReal
      rw [Real.norm_eq_abs, abs_of_nonneg (hC.trans' zero_le_one)]

/-- The frozen inverse formula is complex-linear. -/
def inverseLinear : Lp ℂ 2 (volume : Measure E) →ₗ[ℂ]
    Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) where
  toFun := inverseClass q hqcont hq0 C hC hell
  map_add' u v := by
    apply Lp.ext
    have huv := (withDensity_absolutelyContinuous (volume : Measure E)
      (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 2))).ae_eq (Lp.coeFn_add u v)
    filter_upwards [inverseClass_coe_ae q hqcont hq0 C hC hell (u + v),
      inverseClass_coe_ae q hqcont hq0 C hC hell u,
      inverseClass_coe_ae q hqcont hq0 C hC hell v,
      Lp.coeFn_add (inverseClass q hqcont hq0 C hC hell u)
        (inverseClass q hqcont hq0 C hC hell v), huv]
      with ξ hsum hu hv hout huvξ
    rw [hsum, hout, Pi.add_apply, hu, hv]
    simp only [inverseFunction, Pi.add_apply] at huvξ ⊢
    rw [huvξ, smul_add]
  map_smul' c u := by
    apply Lp.ext
    have hcu := (withDensity_absolutelyContinuous (volume : Measure E)
      (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 2))).ae_eq (Lp.coeFn_smul c u)
    filter_upwards [inverseClass_coe_ae q hqcont hq0 C hC hell (c • u),
      inverseClass_coe_ae q hqcont hq0 C hC hell u,
      Lp.coeFn_smul c (inverseClass q hqcont hq0 C hC hell u), hcu]
      with ξ hsum hu hout hcuξ
    simp only [RingHom.id_apply]
    rw [hsum, hout, Pi.smul_apply, hu]
    simp only [inverseFunction, Pi.smul_apply] at hcuξ ⊢
    rw [hcuξ, smul_comm]

/-- Bounded inverse multiplier from ordinary Fourier L2 into the fixed Bessel H2 carrier. -/
def inverseOperator : Lp ℂ 2 (volume : Measure E) →L[ℂ]
    Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) :=
  (inverseLinear q hqcont hq0 C hC hell).mkContinuous C
    (norm_inverseClass_le q hqcont hq0 C hC hell)

/-- Multiplying the restricted H2 representative by `1+q` recovers the original L2 input. -/
theorem frozenWeighted_toFrequencyL2_inverseClass_ae
    (u : Lp ℂ 2 (volume : Measure E)) :
    (fun ξ ↦ (1 + q ξ : ℝ) •
      (GlobalH2FrequencyMeasure.toFrequencyL2 E
        (inverseClass q hqcont hq0 C hC hell u) : E → ℂ) ξ) =ᵐ[volume]
      (u : E → ℂ) := by
  have hr := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
    (E := ℂ) (p := 2) (μ := GlobalH2FrequencyMeasure.measure E)
    (ν := (volume : Measure E)) (GlobalH2FrequencyMeasure.volume_le E)
      (inverseClass q hqcont hq0 C hC hell u)
  have hf := (inverseClass_coe_ae q hqcont hq0 C hC hell u).filter_mono
    (ae_mono (GlobalH2FrequencyMeasure.volume_le E))
  filter_upwards [hr, hf] with ξ hrξ hfξ
  rw [show (GlobalH2FrequencyMeasure.toFrequencyL2 E
      (inverseClass q hqcont hq0 C hC hell u) : E → ℂ) ξ =
        inverseClass q hqcont hq0 C hC hell u ξ from hrξ, hfξ]
  simp only [inverseFunction, smul_smul]
  have hne : 1 + q ξ ≠ 0 := by nlinarith [hq0 ξ]
  rw [mul_inv_cancel₀ hne, one_smul]

/-- If a physical L2 class satisfies the frozen multiplier identity in frequency space, the
inverse multiplier has exactly that class as its physical reading. -/
theorem toSpatialL2_inverseClass_eq_of_fourier_ae
    (u f : Lp ℂ 2 (volume : Measure E))
    (hFourier : (fun ξ ↦ (1 + q ξ : ℝ) •
      ((𝓕 f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) =ᵐ[volume]
      (u : E → ℂ)) :
    GlobalH2FrequencyMeasure.toSpatialL2 E
      (inverseClass q hqcont hq0 C hC hell u) = f := by
  let g := GlobalH2FrequencyMeasure.toFrequencyL2 E
    (inverseClass q hqcont hq0 C hC hell u)
  have hw := frozenWeighted_toFrequencyL2_inverseClass_ae
    q hqcont hq0 C hC hell u
  have hgf : (g : E → ℂ) =ᵐ[volume]
      ((𝓕 f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) := by
    filter_upwards [hw, hFourier] with ξ hwξ hfξ
    have hne : (1 + q ξ : ℂ) ≠ 0 := by
      exact_mod_cast (show 1 + q ξ ≠ 0 by nlinarith [hq0 ξ])
    apply mul_left_cancel₀ hne
    simpa only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_one] using
      hwξ.trans hfξ.symm
  have heq : g = 𝓕 f := Lp.ext hgf
  change 𝓕⁻ g = f
  rw [heq]
  exact (Lp.fourierTransformₗᵢ E ℂ).symm_apply_apply f

/-- Distributional version of the frozen inversion theorem. It avoids assuming in advance that
the polynomially weighted Fourier transform of `f` belongs to L2. -/
theorem toSpatialL2_inverseClass_eq_of_distribution
    (u f : Lp ℂ 2 (volume : Measure E))
    (ha : (fun ξ : E ↦ (1 + q ξ : ℂ)).HasTemperateGrowth)
    (hainv : (fun ξ : E ↦ (1 + q ξ : ℂ)⁻¹).HasTemperateGrowth)
    (hFourier : smulLeftCLM ℂ (fun ξ : E ↦ (1 + q ξ : ℂ))
        (𝓕 (f : 𝓢'(E, ℂ))) = (u : 𝓢'(E, ℂ))) :
    GlobalH2FrequencyMeasure.toSpatialL2 E
      (inverseClass q hqcont hq0 C hC hell u) = f := by
  let g := GlobalH2FrequencyMeasure.toFrequencyL2 E
    (inverseClass q hqcont hq0 C hC hell u)
  have hw := frozenWeighted_toFrequencyL2_inverseClass_ae
    q hqcont hq0 C hC hell u
  have hgd : smulLeftCLM ℂ (fun ξ : E ↦ (1 + q ξ : ℂ)) (g : 𝓢'(E, ℂ)) =
      (u : 𝓢'(E, ℂ)) := by
    ext φ
    rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    simp only [SchwartzMap.smulLeftCLM_apply_apply ha]
    apply integral_congr_ae
    filter_upwards [hw] with ξ hwξ
    change ((1 + q ξ : ℂ) * φ ξ) * g ξ = φ ξ * u ξ
    have hwξ' : (1 + q ξ : ℂ) * g ξ = u ξ := by
      simpa only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_one] using hwξ
    rw [← hwξ']
    ring
  have hmul : smulLeftCLM ℂ (fun ξ : E ↦ (1 + q ξ : ℂ)) (g : 𝓢'(E, ℂ)) =
      smulLeftCLM ℂ (fun ξ : E ↦ (1 + q ξ : ℂ)) (𝓕 (f : 𝓢'(E, ℂ))) :=
    hgd.trans hFourier.symm
  have hcancel := congrArg
    (fun T : 𝓢'(E, ℂ) ↦ smulLeftCLM ℂ (fun ξ : E ↦ (1 + q ξ : ℂ)⁻¹) T) hmul
  rw [smulLeftCLM_smulLeftCLM_apply ha hainv,
    smulLeftCLM_smulLeftCLM_apply ha hainv] at hcancel
  have hone : (fun ξ : E ↦ (1 + q ξ : ℂ)) *
      (fun ξ : E ↦ (1 + q ξ : ℂ)⁻¹) = 1 := by
    funext ξ
    have hne : (1 + q ξ : ℂ) ≠ 0 := by
      exact_mod_cast (show 1 + q ξ ≠ 0 by nlinarith [hq0 ξ])
    simp only [Pi.one_apply]
    exact mul_inv_cancel₀ hne
  rw [hone] at hcancel
  have hOne (T : 𝓢'(E, ℂ)) : smulLeftCLM ℂ (1 : E → ℂ) T = T := by
    have ht : (fun _ : E ↦ (1 : ℂ)).HasTemperateGrowth := by fun_prop
    ext φ
    rw [smulLeftCLM_apply_apply]
    congr 1
    ext ξ
    change ((SchwartzMap.smulLeftCLM ℂ (fun _ : E ↦ (1 : ℂ))) φ) ξ = φ ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply ht]
    simp
  rw [hOne, hOne] at hcancel
  have hcancel' : (g : 𝓢'(E, ℂ)) = 𝓕 (f : 𝓢'(E, ℂ)) := by
    exact hcancel
  have hfourierLp := hcancel'
  rw [Lp.fourier_toTemperedDistribution_eq] at hfourierLp
  have hinj : Function.Injective
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  have heq : g = 𝓕 f := hinj hfourierLp
  change 𝓕⁻ g = f
  rw [heq]
  exact (Lp.fourierTransformₗᵢ E ℂ).symm_apply_apply f

section Operator

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]

/-- Physical Bessel combination for a frozen second-order operator. -/
def ellipticCombination
    (value frozen : X →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    X →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  value - ExplicitLaplacianH2.laplacianCoefficient • frozen

/-- Fourier H2 solution operator for a fixed positive elliptic symbol. -/
def operator (value frozen : X →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    X →L[ℂ] Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) :=
  (inverseOperator q hqcont hq0 C hC hell).comp
    ((Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.toContinuousLinearMap.comp
      (ellipticCombination value frozen))

/-- Quantitative frozen H2 bound by the exact physical elliptic combination. -/
theorem norm_operator_apply_le
    (value frozen : X →L[ℂ] Lp ℂ 2 (volume : Measure E)) (x : X) :
    ‖operator q hqcont hq0 C hC hell value frozen x‖ ≤
      C * ‖ellipticCombination value frozen x‖ := by
  change ‖inverseClass q hqcont hq0 C hC hell
      (𝓕 (ellipticCombination value frozen x))‖ ≤ _
  calc
    _ ≤ C * ‖𝓕 (ellipticCombination value frozen x)‖ :=
      norm_inverseClass_le q hqcont hq0 C hC hell _
    _ = _ := by
      rw [show ‖𝓕 (ellipticCombination value frozen x)‖ =
        ‖ellipticCombination value frozen x‖ from
          LinearIsometryEquiv.norm_map (Lp.fourierTransformₗᵢ E ℂ)
            (ellipticCombination value frozen x)]

/-- Triangle-inequality form of the frozen H2 operator estimate. -/
theorem norm_operator_apply_le_value_add_frozen
    (value frozen : X →L[ℂ] Lp ℂ 2 (volume : Measure E)) (x : X) :
    ‖operator q hqcont hq0 C hC hell value frozen x‖ ≤ C *
      (‖value x‖ + ‖ExplicitLaplacianH2.laplacianCoefficient‖ * ‖frozen x‖) := by
  refine (norm_operator_apply_le q hqcont hq0 C hC hell value frozen x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (hC.trans' zero_le_one)
  change ‖value x - ExplicitLaplacianH2.laplacianCoefficient • frozen x‖ ≤ _
  calc
    _ ≤ ‖value x‖ + ‖ExplicitLaplacianH2.laplacianCoefficient • frozen x‖ :=
      norm_sub_le _ _
    _ = _ := by rw [norm_smul]

end Operator

end SteklovLean.FrozenEllipticH2Multiplier

section AxiomCheck

/-- info: 'SteklovLean.FrozenEllipticH2Multiplier.inverseFunction_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticH2Multiplier.inverseFunction_memLp

/-- info: 'SteklovLean.FrozenEllipticH2Multiplier.inverseClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticH2Multiplier.inverseClass

/-- info: 'SteklovLean.FrozenEllipticH2Multiplier.inverseClass_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticH2Multiplier.inverseClass_coe_ae

/-- info: 'SteklovLean.FrozenEllipticH2Multiplier.norm_inverseClass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticH2Multiplier.norm_inverseClass_le

/-- info: 'SteklovLean.FrozenEllipticH2Multiplier.inverseLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticH2Multiplier.inverseLinear

/-- info: 'SteklovLean.FrozenEllipticH2Multiplier.inverseOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticH2Multiplier.inverseOperator

/-- info: 'SteklovLean.FrozenEllipticH2Multiplier.frozenWeighted_toFrequencyL2_inverseClass_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticH2Multiplier.frozenWeighted_toFrequencyL2_inverseClass_ae

/-- info: 'SteklovLean.FrozenEllipticH2Multiplier.toSpatialL2_inverseClass_eq_of_fourier_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticH2Multiplier.toSpatialL2_inverseClass_eq_of_fourier_ae

/-- info: 'SteklovLean.FrozenEllipticH2Multiplier.toSpatialL2_inverseClass_eq_of_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticH2Multiplier.toSpatialL2_inverseClass_eq_of_distribution

/-- info: 'SteklovLean.FrozenEllipticH2Multiplier.operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticH2Multiplier.operator

/-- info: 'SteklovLean.FrozenEllipticH2Multiplier.norm_operator_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticH2Multiplier.norm_operator_apply_le

/-- info: 'SteklovLean.FrozenEllipticH2Multiplier.norm_operator_apply_le_value_add_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticH2Multiplier.norm_operator_apply_le_value_add_frozen

end AxiomCheck
