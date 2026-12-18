module

public import SteklovLean.BoundaryH12MultiplierOperator
public import SteklovLean.BoundaryRealHalfEnergyRecognition

@[expose] public section

/-!
# Actual circle energy bounded by the installed real H¹/² norm

The field is the existing i12 synthesis on the same B12 Unit carrier. Its
true real pair energy and L² energy are controlled by that carrier's norm,
using the already proved forward Gagliardo/Fourier estimates.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

namespace SteklovLean.BoundaryH12Energy

open CircleFourierL2 BoundaryCircle BoundaryRealL2 BoundaryCircle.Gagliardo
open BoundaryCircle.ActualBoundarySobolevScale BoundaryCircle.IntrinsicHsFractional
open BoundaryHalfEnergyPeriodization BoundaryRealHalfEnergyRecognition BoundaryLipschitzMultiplier

/-- The original real L² synthesis of the installed local H¹/² carrier. -/
def field : B12 Unit →L[ℝ] CircleL2 :=
  (PiLp.proj 2 (fun _ : Unit ↦ CircleL2) ()).comp i12

private def complexField : B12 Unit →L[ℝ] BoundaryLp := complexify.comp field

private theorem complex_coeff (f : B12 Unit) (n : ℤ) :
    fourierCoeff (complexField f) n = f.1 ((), n) := by
  change fourierCoeff (complexify ((i12 f) ())) n = _
  rw [i12_apply_synthesis]
  exact fourierCoeff_realField _ f ((), n)

private theorem complex_summable (f : B12 Unit) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff (complexField f) n‖ ^ 2 := by
  simp_rw [complex_coeff]
  exact (Equiv.uniqueProd ℤ Unit).summable_iff.mp (summable_finiteHs_weight f.1)

private theorem complex_energy (f : B12 Unit) :
    (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff (complexField f) n‖ ^ 2) = ‖f‖ ^ 2 := by
  simp_rw [complex_coeff]
  change _ = ‖f.1‖ ^ 2
  rw [norm_sq_finiteHs_eq_tsum]
  exact (Equiv.uniqueProd ℤ Unit).tsum_eq
    (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖f.1 ((), n)‖ ^ 2) |>.symm

private theorem complex_field_ae (f : B12 Unit) :
    (complexField f : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure]
      fun θ ↦ ((field f : AddCircle (2 * Real.pi) → ℝ) θ : ℂ) :=
  ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) (field f)

private theorem circleEnergy_eq (f : B12 Unit) :
    circleEnergy (field f) = ENNReal.ofReal (gagliardoSq (1 / 2) (complexField f)) := by
  have hi := (integrable_halfIntegrand_iff (complexField f)).mpr (complex_summable f)
  rw [gagliardoSq_half_eq_integral _ hi,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun p ↦ by dsimp only [halfIntegrand]; positivity)),
    circleEnergy_eq_translation_lintegral (Lp.stronglyMeasurable (field f)).measurable]
  exact lintegral_congr_ae ((halfIntegrand_congr_ae (complex_field_ae f)).symm.fun_comp ENNReal.ofReal)

private theorem squareIntegral_eq (f : B12 Unit) :
    (∫⁻ θ, ENNReal.ofReal (‖(field f : AddCircle (2 * Real.pi) → ℝ) θ‖ ^ 2) ∂CircleMeasure) =
      ENNReal.ofReal (∫ θ, ‖(complexField f : AddCircle (2 * Real.pi) → ℂ) θ‖ ^ 2 ∂CircleMeasure) := by
  rw [ofReal_integral_eq_lintegral_ofReal (Lp.memLp (complexField f)).norm.integrable_sq
    (ae_of_all _ (fun θ ↦ sq_nonneg ‖(complexField f : AddCircle (2 * Real.pi) → ℂ) θ‖))]
  apply lintegral_congr_ae
  filter_upwards [complex_field_ae f] with θ hθ
  simp only [hθ, Complex.norm_real, Real.norm_eq_abs]

/-- A universal positive constant bounds the actual real integral energies
by the original B12 norm. Every input already has finite source energy. -/
theorem exists_energy_bound : ∃ C : ℝ, 0 < C ∧ ∀ f : B12 Unit,
    circleEnergy (field f) +
        (∫⁻ θ, ENNReal.ofReal (‖(field f : AddCircle (2 * Real.pi) → ℝ) θ‖ ^ 2) ∂CircleMeasure) ≤
      ENNReal.ofReal C * ENNReal.ofReal (‖f‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := BoundaryGagliardoRecognition.exists_uniform_gagliardo_energy_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨C + 1, by linarith, fun f ↦ ?_⟩
  have hG := hbound (complexField f) (complex_summable f)
  have hS := BoundaryGagliardoRecognition.l2_energy_le_sobolev (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (complexField f) (complex_summable f)
  rw [complex_energy] at hG hS
  rw [circleEnergy_eq, squareIntegral_eq]
  calc
    _ ≤ ENNReal.ofReal (C * ‖f‖ ^ 2) + ENNReal.ofReal (‖f‖ ^ 2) :=
      add_le_add (ENNReal.ofReal_le_ofReal hG) (ENNReal.ofReal_le_ofReal hS)
    _ = _ := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add hC.le (by positivity), ENNReal.ofReal_one]
      ring

end SteklovLean.BoundaryH12Energy

section AxiomCheck

/-- info: 'SteklovLean.BoundaryH12Energy.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH12Energy.field

/-- info: 'SteklovLean.BoundaryH12Energy.exists_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH12Energy.exists_energy_bound

end AxiomCheck
