module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.GlobalH1FrequencyMeasure
public import SteklovLean.SobolevH2H1FrequencyTail
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

/-!
# The global Bessel H² measure and its H¹ inclusion

The Fourier-side Bessel `H²` norm is ordinary `L²` for density
`(1 + ‖ξ‖²)²`.  This file constructs the continuous inclusion into the global `H¹` measure and
proves the quantitative suppression of its restriction outside a frequency ball.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace SteklovLean.GlobalH2FrequencyMeasure

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The global measure with Bessel `H²` density. -/
def measure : Measure V :=
  volume.withDensity (fun ξ : V ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 2))

/-- The Bessel `H¹` measure is dominated by the Bessel `H²` measure. -/
theorem h1Measure_le : GlobalH1FrequencyMeasure.measure V ≤ measure V := by
  apply withDensity_mono
  filter_upwards with ξ
  apply ENNReal.ofReal_le_ofReal
  have hsq : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
  have h : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith
  nlinarith [sq_nonneg (1 + ‖ξ‖ ^ 2)]

/-- Unweighted frequency `L²` is dominated by the Bessel `H²` measure. -/
theorem volume_le : (volume : Measure V) ≤ measure V := by
  calc
    (volume : Measure V) = volume.withDensity 1 := withDensity_one.symm
    _ ≤ measure V := by
      apply withDensity_mono
      filter_upwards with ξ
      rw [Pi.one_apply]
      rw [ENNReal.one_le_ofReal]
      have hsq : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (1 + ‖ξ‖ ^ 2)]

/-- The canonical contraction from Fourier-side `H²` to Fourier-side `H¹`. -/
def inclusion :
    Lp ℂ 2 (measure V) →L[ℂ] Lp ℂ 2 (GlobalH1FrequencyMeasure.measure V) :=
  LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2) (h1Measure_le V)

/-- Forget the Bessel weight and read an `H²` Fourier class in ordinary frequency `L²`. -/
def toFrequencyL2 : Lp ℂ 2 (measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2) (volume_le V)

/-- The physical-space `L²` class obtained by inverse Fourier transform. -/
def toSpatialL2 : Lp ℂ 2 (measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
    (toFrequencyL2 V)

/-- Reading an `H²` class through its `H¹` inclusion gives the same ordinary frequency
`L²` class as forgetting the `H²` weight directly. -/
theorem h1_toFrequencyL2_inclusion (f : Lp ℂ 2 (measure V)) :
    GlobalH1FrequencyMeasure.toFrequencyL2 V (inclusion V f) = toFrequencyL2 V f := by
  apply Lp.ext
  have h21 := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ) (E := ℂ) (p := 2)
    (h1Measure_le V) f
  have h10 := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ) (E := ℂ) (p := 2)
    (GlobalH1FrequencyMeasure.volume_le V) (inclusion V f)
  have h20 := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ) (E := ℂ) (p := 2)
    (volume_le V) f
  have h10' :
      (GlobalH1FrequencyMeasure.toFrequencyL2 V (inclusion V f) : V → ℂ) =ᵐ[volume]
        (inclusion V f : V → ℂ) := by
    simpa only [GlobalH1FrequencyMeasure.toFrequencyL2] using h10
  have h20' : (toFrequencyL2 V f : V → ℂ) =ᵐ[volume] (f : V → ℂ) := by
    simpa only [toFrequencyL2] using h20
  have h21' : (inclusion V f : V → ℂ) =ᵐ[GlobalH1FrequencyMeasure.measure V]
      (f : V → ℂ) := by
    simpa only [inclusion] using h21
  filter_upwards [h10', h20', h21'.filter_mono
    (ae_mono (GlobalH1FrequencyMeasure.volume_le V))]
    with ξ h10ξ h20ξ h21ξ
  rw [h10ξ, h20ξ, h21ξ]

/-- The physical value reading commutes with the canonical `H² → H¹` inclusion. -/
theorem h1_toSpatialL2_inclusion (f : Lp ℂ 2 (measure V)) :
    GlobalH1FrequencyMeasure.toSpatialL2 V (inclusion V f) = toSpatialL2 V f := by
  change (Lp.fourierTransformₗᵢ V ℂ).symm
      (GlobalH1FrequencyMeasure.toFrequencyL2 V (inclusion V f)) =
    (Lp.fourierTransformₗᵢ V ℂ).symm (toFrequencyL2 V f)
  rw [h1_toFrequencyL2_inclusion]

/-- The physical `L²` norm is bounded by the Fourier-side `H²` norm. -/
theorem norm_toSpatialL2_le (f : Lp ℂ 2 (measure V)) : ‖toSpatialL2 V f‖ ≤ ‖f‖ := by
  change ‖(Lp.fourierTransformₗᵢ V ℂ).symm (toFrequencyL2 V f)‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  exact LpMeasureRestriction.norm_linear_le (𝕜 := ℂ) (volume_le V) f

/-- Outside radius `R ≥ 1`, the H¹ measure is bounded by `R⁻²` times the H² measure. -/
theorem tailMeasure_le {R : ℝ} (hR : 1 ≤ R) :
    (GlobalH1FrequencyMeasure.measure V).restrict (closedBall (0 : V) R)ᶜ ≤
      ENNReal.ofReal (R⁻¹ ^ 2) • measure V := by
  let T : Set V := (closedBall (0 : V) R)ᶜ
  let w1 : V → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (1 + ‖ξ‖ ^ 2)
  let w2 : V → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 2)
  let c : ℝ≥0∞ := ENNReal.ofReal (R⁻¹ ^ 2)
  have hT : MeasurableSet T := measurableSet_closedBall.compl
  have hw2 : Measurable w2 := by fun_prop
  have hw : w1 ≤ᵐ[(volume : Measure V).restrict T] c • w2 := by
    filter_upwards [ae_restrict_mem hT] with ξ hξ
    have hnorm : R ≤ ‖ξ‖ := by
      have hnle : ¬ ‖ξ‖ ≤ R := by
        intro h
        exact hξ (by simpa [T, mem_closedBall, dist_zero_right] using h)
      exact (lt_of_not_ge hnle).le
    have hreal := SobolevH2H1FrequencyTail.weight_le hR hnorm
    change ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≤
      ENNReal.ofReal (R⁻¹ ^ 2) * ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 2)
    rw [← ENNReal.ofReal_mul (sq_nonneg R⁻¹)]
    exact ENNReal.ofReal_le_ofReal hreal
  calc
    (GlobalH1FrequencyMeasure.measure V).restrict T =
        ((volume : Measure V).restrict T).withDensity w1 := by
      rw [GlobalH1FrequencyMeasure.measure, restrict_withDensity hT]
    _ ≤ ((volume : Measure V).restrict T).withDensity (c • w2) := withDensity_mono hw
    _ = c • ((volume : Measure V).restrict T).withDensity w2 :=
      withDensity_smul c hw2
    _ = c • (measure V).restrict T := by
      rw [measure, restrict_withDensity hT]
    _ ≤ c • measure V := smul_le_smul_left c Measure.restrict_le_self

/-- Quantitative operator norm bound for the H²-to-H¹ inclusion outside a frequency ball. -/
theorem norm_tailRestriction_inclusion_le {R : ℝ} (hR : 1 ≤ R)
    (f : Lp ℂ 2 (measure V)) :
    ‖GlobalH1FrequencyMeasure.tailRestriction V R (inclusion V f)‖ ≤
      (ENNReal.ofReal (R⁻¹ ^ 2) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * ‖f‖ := by
  let ν := (GlobalH1FrequencyMeasure.measure V).restrict (closedBall (0 : V) R)ᶜ
  have hi : (inclusion V f : V → ℂ) =ᵐ[GlobalH1FrequencyMeasure.measure V] (f : V → ℂ) :=
    LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ) (h1Measure_le V) f
  have ht :
      (GlobalH1FrequencyMeasure.tailRestriction V R (inclusion V f) : V → ℂ) =ᵐ[ν]
        (inclusion V f : V → ℂ) :=
    LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
      (Measure.restrict_le_self : ν ≤ GlobalH1FrequencyMeasure.measure V) (inclusion V f)
  have hae :
      (GlobalH1FrequencyMeasure.tailRestriction V R (inclusion V f) : V → ℂ) =ᵐ[ν]
        (f : V → ℂ) :=
    ht.trans (hi.filter_mono (ae_mono Measure.restrict_le_self))
  rw [Lp.norm_def, eLpNorm_congr_ae hae, Lp.norm_def]
  rw [← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · finiteness
  exact eLpNorm_le_of_measure_le_smul (tailMeasure_le V hR)

/-- The square-root coefficient in the `L²` tail estimate is exactly `R⁻¹`. -/
theorem tailCoefficient_eq_inv {R : ℝ} (hR : 1 ≤ R) :
    (ENNReal.ofReal (R⁻¹ ^ 2) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal = R⁻¹ := by
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sq_nonneg R⁻¹)]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_sq (le_trans zero_le_one hR)]

/-- Simplified `R⁻¹` form of the H²-to-H¹ tail bound. -/
theorem norm_tailRestriction_inclusion_le_inv {R : ℝ} (hR : 1 ≤ R)
    (f : Lp ℂ 2 (measure V)) :
    ‖GlobalH1FrequencyMeasure.tailRestriction V R (inclusion V f)‖ ≤ R⁻¹ * ‖f‖ := by
  simpa only [tailCoefficient_eq_inv hR] using norm_tailRestriction_inclusion_le V hR f

/-- Every bounded operator into Fourier-side `H²` has uniformly small `H¹` tails on its source
unit ball. -/
theorem uniform_tail_comp
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] Lp ℂ 2 (measure V)) :
    ∀ ε > 0, ∃ n : ℕ, ∀ x ∈ ball (0 : X) 1,
      ‖GlobalH1FrequencyMeasure.tailRestriction V (n + 1 : ℝ) (inclusion V (T x))‖ < ε := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (‖T‖ / ε)
  refine ⟨n, ?_⟩
  intro x hx
  have hR : 1 ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  have hxlt : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
  have hxnorm : ‖x‖ ≤ 1 := hxlt.le
  have hTx : ‖T x‖ ≤ ‖T‖ :=
    (T.le_opNorm x).trans (by simpa using mul_le_of_le_one_right (norm_nonneg T) hxnorm)
  calc
    ‖GlobalH1FrequencyMeasure.tailRestriction V (n + 1 : ℝ) (inclusion V (T x))‖ ≤
        (n + 1 : ℝ)⁻¹ * ‖T x‖ :=
      norm_tailRestriction_inclusion_le_inv V hR (T x)
    _ ≤ (n + 1 : ℝ)⁻¹ * ‖T‖ :=
      mul_le_mul_of_nonneg_left hTx (inv_nonneg.2 (by positivity))
    _ < ε := by
      rw [inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
      have hmul := (div_lt_iff₀ hε).mp hn
      nlinarith

/-- A bounded map into Fourier-side `H²` is compact as an `H¹`-valued map as soon as all
of its restrictions to frequency balls are compact.  The tail hypothesis in the global
compactness criterion is automatic by the quantitative `H²` bound above. -/
theorem isCompactOperator_inclusion_comp_of_compact_balls
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] Lp ℂ 2 (measure V))
    (hball : ∀ n : ℕ, IsCompactOperator
      ((GlobalH1FrequencyMeasure.ballRestriction V (n + 1 : ℝ)).comp
        ((inclusion V).comp T))) :
    IsCompactOperator ((inclusion V).comp T) :=
  GlobalH1FrequencyMeasure.isCompactOperator_of_ball_and_tail V ((inclusion V).comp T)
    hball (uniform_tail_comp V T)

end SteklovLean.GlobalH2FrequencyMeasure

section AxiomCheck

/-- info: 'SteklovLean.GlobalH2FrequencyMeasure.h1_toSpatialL2_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2FrequencyMeasure.h1_toSpatialL2_inclusion

end AxiomCheck

section AxiomCheck

/-- info: 'SteklovLean.GlobalH2FrequencyMeasure.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2FrequencyMeasure.inclusion

/-- info: 'SteklovLean.GlobalH2FrequencyMeasure.toSpatialL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2FrequencyMeasure.toSpatialL2

/-- info: 'SteklovLean.GlobalH2FrequencyMeasure.tailMeasure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2FrequencyMeasure.tailMeasure_le

/-- info: 'SteklovLean.GlobalH2FrequencyMeasure.norm_tailRestriction_inclusion_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2FrequencyMeasure.norm_tailRestriction_inclusion_le

/-- info: 'SteklovLean.GlobalH2FrequencyMeasure.uniform_tail_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2FrequencyMeasure.uniform_tail_comp

/-- info: 'SteklovLean.GlobalH2FrequencyMeasure.isCompactOperator_inclusion_comp_of_compact_balls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH2FrequencyMeasure.isCompactOperator_inclusion_comp_of_compact_balls

end AxiomCheck
