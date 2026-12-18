module

public import SteklovLean.BoundaryHalfEnergyPeriodization
public import SteklovLean.BoundaryLipschitzMultiplier

@[expose] public section

/-!
# Recognizing real H¹/² fields from the full circle energy

The energy in actual pairs of points is transported to translation coordinates
by Haar invariance. Its finiteness and the L² energy then imply summability of
the genuine complex Fourier coefficients of the real field.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

namespace SteklovLean.BoundaryRealHalfEnergyRecognition

open BoundaryRealL2 BoundaryHalfEnergyPeriodization BoundaryLipschitzMultiplier CircleFourierL2
open BoundaryCircle.Gagliardo

/-- Actual pair energy equals the translation-kernel energy before any
integrability assumption. The complex inclusion changes no real norm. -/
theorem circleEnergy_eq_translation_lintegral {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Measurable g) :
    circleEnergy g = ∫⁻ p, ENNReal.ofReal (halfIntegrand (fun θ ↦ (g θ : ℂ)) p)
      ∂CircleMeasure.prod CircleMeasure := by
  have hk : Measurable (fun p ↦ ENNReal.ofReal (circleKernel g p)) :=
    ENNReal.measurable_ofReal.comp (measurable_circleKernel hg)
  have H := (measurePreserving_prod_add CircleMeasure CircleMeasure).lintegral_comp hk
  change (∫⁻ p, ENNReal.ofReal (circleKernel g (p.1, p.1 + p.2))
    ∂CircleMeasure.prod CircleMeasure) = circleEnergy g at H
  rw [← H]
  apply lintegral_congr
  intro p
  simp only [circleKernel, halfIntegrand, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, dist_eq_norm, show p.1 - (p.1 + p.2) = -p.2 by abel, norm_neg]

/-- Finite nonnegative square energy gives the actual real L² class. -/
theorem memLp_of_squareIntegral_lt_top {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Measurable g)
    (hS : (∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂CircleMeasure) < ∞) :
    MemLp g 2 CircleMeasure := by
  apply (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
  refine ⟨(hg.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun θ ↦ sq_nonneg ‖g θ‖))).mpr hS

private theorem lintegral_complex_reading (G : BoundaryLp) {g : AddCircle (2 * Real.pi) → ℝ}
    (he : (G : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure] fun θ ↦ (g θ : ℂ))
    (hg : Measurable g) :
    (∫⁻ p, ENNReal.ofReal (halfIntegrand G p) ∂CircleMeasure.prod CircleMeasure) = circleEnergy g := by
  have H : (∫⁻ p, ENNReal.ofReal (halfIntegrand G p) ∂CircleMeasure.prod CircleMeasure) =
      ∫⁻ p, ENNReal.ofReal (halfIntegrand (fun θ ↦ (g θ : ℂ)) p) ∂CircleMeasure.prod CircleMeasure :=
    lintegral_congr_ae ((halfIntegrand_congr_ae he).fun_comp ENNReal.ofReal)
  exact H.trans (circleEnergy_eq_translation_lintegral hg).symm

private theorem exists_complex_reading {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Measurable g) (hE : circleEnergy g < ∞)
    (hS : (∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂CircleMeasure) < ∞) :
    ∃ G : BoundaryLp, (G : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure] (fun θ ↦ (g θ : ℂ)) ∧
      Integrable (halfIntegrand G) (CircleMeasure.prod CircleMeasure) := by
  have hreal := memLp_of_squareIntegral_lt_top hg hS
  have hcmeas : Measurable (fun θ ↦ (g θ : ℂ)) := Complex.measurable_ofReal.comp hg
  have hc : MemLp (fun θ ↦ (g θ : ℂ)) 2 CircleMeasure := by
    apply (memLp_two_iff_integrable_sq_norm hcmeas.aestronglyMeasurable).mpr
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hreal.norm.integrable_sq
  let G : BoundaryLp := hc.toLp (fun θ ↦ (g θ : ℂ))
  have he : (G : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure] fun θ ↦ (g θ : ℂ) := hc.coeFn_toLp
  have hEG : (∫⁻ p, ENNReal.ofReal (halfIntegrand G p) ∂CircleMeasure.prod CircleMeasure) < ∞ := by
    rw [lintegral_complex_reading G he hg]
    exact hE
  have hi : Integrable (halfIntegrand G) (CircleMeasure.prod CircleMeasure) := by
    refine ⟨halfIntegrand_aestronglyMeasurable G, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun p ↦ ?_))).mpr hEG
    dsimp only [halfIntegrand]
    positivity
  exact ⟨G, he, hi⟩

/-- Full Fourier H¹/² regularity is derived from the real pair energy and
L² finiteness, without assuming fractional regularity of the output. -/
theorem summable_half_of_energy_lt_top {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Measurable g) (hE : circleEnergy g < ∞)
    (hS : (∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂CircleMeasure) < ∞) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
      ‖fourierCoeff (fun θ ↦ (g θ : ℂ)) n‖ ^ 2 := by
  obtain ⟨G, he, hi⟩ := exists_complex_reading hg hE hS
  have H := (integrable_halfIntegrand_iff G).mp hi
  have hcoeff := fourierCoeff_congr_ae he
  simpa only [hcoeff] using H

/-- A single constant controls the genuine full Fourier norm by the real
circle pair energy plus L² energy. The latter are kept as nonnegative
integrals, so a divergent integral cannot become a spurious real zero. -/
theorem exists_sobolev_energy_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ g : AddCircle (2 * Real.pi) → ℝ, Measurable g →
      circleEnergy g < ∞ → (∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂CircleMeasure) < ∞ →
      ENNReal.ofReal (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ‖fourierCoeff (fun θ ↦ (g θ : ℂ)) n‖ ^ 2) ≤
        ENNReal.ofReal D * (circleEnergy g + ∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂CircleMeasure) := by
  obtain ⟨D, hD, hbound⟩ := BoundaryGagliardoRecognition.exists_uniform_sobolev_energy_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨D, hD, fun g hg hE hS ↦ ?_⟩
  obtain ⟨G, he, hi⟩ := exists_complex_reading hg hE hS
  have hi' : Integrable
      (uncurry fun x z ↦ ‖(G : AddCircle boundaryPeriod → ℂ) x - G (x + z)‖ ^ 2 /
        ‖z‖ ^ (1 + 2 * (1 / 2 : ℝ))) (CircleMeasure.prod CircleMeasure) := by
    simp only [uncurry_def, show (1 + 2 * (1 / 2 : ℝ)) = 2 by norm_num, Real.rpow_two]
    exact hi
  have hEg : ENNReal.ofReal (gagliardoSq (1 / 2) G) = circleEnergy g := by
    rw [gagliardoSq_half_eq_integral G hi,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun p ↦ by dsimp only [halfIntegrand]; positivity))]
    exact lintegral_complex_reading G he hg
  have hSg : ENNReal.ofReal (∫ θ, ‖G θ‖ ^ 2 ∂CircleMeasure) =
      ∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂CircleMeasure := by
    rw [ofReal_integral_eq_lintegral_ofReal (Lp.memLp G).norm.integrable_sq
      (ae_of_all _ (fun θ ↦ sq_nonneg ‖G θ‖))]
    apply lintegral_congr_ae
    filter_upwards [he] with θ hθ
    simp only [hθ, Complex.norm_real, Real.norm_eq_abs]
  have hG0 : 0 ≤ gagliardoSq (1 / 2) G := by
    rw [gagliardoSq_half_eq_integral G hi]
    apply integral_nonneg
    intro p
    dsimp only [halfIntegrand]
    positivity
  have H := ENNReal.ofReal_le_ofReal (hbound G hi')
  rw [ENNReal.ofReal_mul hD.le, ENNReal.ofReal_add (integral_nonneg (fun θ ↦ sq_nonneg ‖G θ‖)) hG0,
    hEg, hSg, add_comm] at H
  have hcoeff := fourierCoeff_congr_ae he
  simpa only [hcoeff] using H

end SteklovLean.BoundaryRealHalfEnergyRecognition

section AxiomCheck

/-- info: 'SteklovLean.BoundaryRealHalfEnergyRecognition.circleEnergy_eq_translation_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryRealHalfEnergyRecognition.circleEnergy_eq_translation_lintegral

/-- info: 'SteklovLean.BoundaryRealHalfEnergyRecognition.memLp_of_squareIntegral_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryRealHalfEnergyRecognition.memLp_of_squareIntegral_lt_top

/-- info: 'SteklovLean.BoundaryRealHalfEnergyRecognition.summable_half_of_energy_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryRealHalfEnergyRecognition.summable_half_of_energy_lt_top

/-- info: 'SteklovLean.BoundaryRealHalfEnergyRecognition.exists_sobolev_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryRealHalfEnergyRecognition.exists_sobolev_energy_bound

end AxiomCheck
