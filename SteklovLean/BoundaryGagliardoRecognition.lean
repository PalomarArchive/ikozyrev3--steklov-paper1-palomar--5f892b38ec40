module

public import SteklovLean.IntrinsicBoundaryGagliardoEnergyFinite
public import SteklovLean.IntrinsicBoundaryGagliardoKernelBound
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-!
# Recognizing fractional regularity from the actual boundary integral

Finiteness of the singular double integral implies weighted Fourier summability.
The nonnegative Tonelli identity is used before any finite real sum is formed.
This supplies the reverse implication needed to prove regularity of products
and coordinate pullbacks from estimates on their actual boundary functions.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal Topology

namespace SteklovLean.BoundaryGagliardoRecognition

open CircleFourierL2 BoundaryCircle.Gagliardo

/-- Integrability of the actual singular difference kernel gives finite
spectral energy, including for functions not yet known to be in Hˢ. -/
theorem summable_kernel_of_integrable {s : ℝ} (hs1 : s < 1) (g : BoundaryLp)
    (hE : Integrable
      (uncurry fun x z ↦ ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2 /
        ‖z‖ ^ (1 + 2 * s)) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :
    Summable fun n : ℤ ↦ ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 *
      gagliardoKernel s n := by
  have hf : (∫⁻ p, ENNReal.ofReal
      (‖(g : AddCircle boundaryPeriod → ℂ) p.1 - g (p.1 + p.2)‖ ^ 2 /
        ‖p.2‖ ^ (1 + 2 * s)) ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) < ⊤ := by
    convert (hasFiniteIntegral_iff_enorm.mp hE.hasFiniteIntegral) using 1
    apply lintegral_congr
    intro p
    dsimp only [uncurry_def]
    rw [Real.enorm_eq_ofReal (by positivity)]
  rw [lintegral_gagliardo_integrand_eq_tsum hs1 g] at hf
  have H := ENNReal.summable_toReal hf.ne
  convert H using 1
  funext n
  rw [ENNReal.toReal_ofReal
    (mul_nonneg (sq_nonneg _) (gagliardoKernel_nonneg s n))]

theorem integrable_iff_summable_kernel {s : ℝ} (hs1 : s < 1) (g : BoundaryLp) :
    Integrable
      (uncurry fun x z ↦ ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2 /
        ‖z‖ ^ (1 + 2 * s)) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) ↔
    Summable fun n : ℤ ↦ ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 *
      gagliardoKernel s n :=
  ⟨summable_kernel_of_integrable hs1 g, gagliardo_integrand_integrable hs1 g⟩

/-- The finite real Gagliardo identity now requires only actual integrability. -/
theorem gagliardoSq_eq_tsum_of_integrable {s : ℝ} (hs1 : s < 1) (g : BoundaryLp)
    (hE : Integrable
      (uncurry fun x z ↦ ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2 /
        ‖z‖ ^ (1 + 2 * s)) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :
    gagliardoSq s (g : AddCircle boundaryPeriod → ℂ) =
      ∑' n : ℤ, gagliardoKernel s n * ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 :=
  gagliardoSq_eq_tsum_fourier_of_summable hs1 g (summable_kernel_of_integrable hs1 g hE)

private theorem homog_weight_eq (s : ℝ) (n : ℤ) :
    |(n : ℝ)| ^ (2 * s) = ((n : ℝ) ^ 2) ^ s := by
  rw [Real.rpow_mul (abs_nonneg _) 2 s]
  congr 1
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- A constant depending only on the exponent controls the full Sobolev
weight by the zero-order and genuine Gagliardo kernel weights. -/
theorem exists_sobolev_weight_le_kernel {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℤ,
      (1 + (n : ℝ) ^ 2) ^ s ≤ D * (1 + gagliardoKernel s n) := by
  obtain ⟨c, C, hc, _, hb⟩ := gagliardoKernel_two_sided hs0 hs1
  refine ⟨1 + c⁻¹, by positivity, fun n ↦ ?_⟩
  have hhom : |(n : ℝ)| ^ (2 * s) ≤ gagliardoKernel s n / c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using (hb n).1
  have hadd := Real.rpow_add_le_add_rpow (by norm_num : (0 : ℝ) ≤ 1)
    (sq_nonneg (n : ℝ)) hs0.le hs1.le
  rw [Real.one_rpow, ← homog_weight_eq] at hadd
  have hc0 : 0 ≤ c⁻¹ := le_of_lt (inv_pos.mpr hc)
  have hk0 := gagliardoKernel_nonneg s n
  rw [div_eq_mul_inv] at hhom
  nlinarith

/-- An L² boundary field has finite actual Gagliardo energy exactly when its
full Fourier Hˢ weight is summable, for the complete range `0 < s < 1`. -/
theorem integrable_iff_summable_sobolev {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (g : BoundaryLp) :
    Integrable
      (uncurry fun x z ↦ ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2 /
        ‖z‖ ^ (1 + 2 * s)) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) ↔
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s *
      ‖fourierCoeff (g : AddCircle boundaryPeriod → ℂ) n‖ ^ 2 := by
  rw [integrable_iff_summable_kernel hs1 g]
  constructor
  · intro hK
    obtain ⟨D, hD, hw⟩ := exists_sobolev_weight_le_kernel hs0 hs1
    have hsum := ((summable_sq_circle_fourierCoeff g).add hK).mul_left D
    apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _ hsum
    intro n
    calc
      _ ≤ (D * (1 + gagliardoKernel s n)) * ‖fourierCoeff g n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hw n) (sq_nonneg _)
      _ = _ := by ring
  · intro hS
    obtain ⟨c, C, _, hCpos, hb⟩ := gagliardoKernel_two_sided hs0 hs1
    apply Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (sq_nonneg _) (gagliardoKernel_nonneg s n)) _ (hS.mul_left C)
    intro n
    have hw : |(n : ℝ)| ^ (2 * s) ≤ (1 + (n : ℝ) ^ 2) ^ s := by
      rw [homog_weight_eq]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) hs0.le
    have hC : 0 ≤ C := hCpos.le
    calc
      _ ≤ ‖fourierCoeff g n‖ ^ 2 * (C * |(n : ℝ)| ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left (hb n).2 (sq_nonneg _)
      _ ≤ ‖fourierCoeff g n‖ ^ 2 * (C * (1 + (n : ℝ) ^ 2) ^ s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hC) (sq_nonneg _)
      _ = _ := by ring

/-- The reverse Sobolev estimate has a constant chosen before the input field.
It applies to the actual integral energy of any L² field with finite differences. -/
theorem exists_uniform_sobolev_energy_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (g : BoundaryLp),
      Integrable
        (uncurry fun x z ↦ ‖(g : AddCircle boundaryPeriod → ℂ) x - g (x + z)‖ ^ 2 /
          ‖z‖ ^ (1 + 2 * s)) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) →
      (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeff g n‖ ^ 2) ≤
        D * ((∫ x, ‖g x‖ ^ 2 ∂AddCircle.haarAddCircle) + gagliardoSq s g) := by
  obtain ⟨D, hD, hw⟩ := exists_sobolev_weight_le_kernel hs0 hs1
  refine ⟨D, hD, fun g hE ↦ ?_⟩
  have hS := (integrable_iff_summable_sobolev hs0 hs1 g).mp hE
  have hK := summable_kernel_of_integrable hs1 g hE
  have hL := summable_sq_circle_fourierCoeff g
  calc
    _ ≤ ∑' n : ℤ, D * (‖fourierCoeff g n‖ ^ 2 +
        ‖fourierCoeff g n‖ ^ 2 * gagliardoKernel s n) := by
      apply hS.tsum_le_tsum _ ((hL.add hK).mul_left D)
      intro n
      calc
        _ ≤ (D * (1 + gagliardoKernel s n)) * ‖fourierCoeff g n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hw n) (sq_nonneg _)
        _ = _ := by ring
    _ = D * ((∑' n : ℤ, ‖fourierCoeff g n‖ ^ 2) +
        ∑' n : ℤ, ‖fourierCoeff g n‖ ^ 2 * gagliardoKernel s n) := by
      rw [tsum_mul_left, hL.tsum_add hK]
    _ = _ := by
      rw [tsum_sq_circle_fourierCoeff, gagliardoSq_eq_tsum_of_integrable hs1 g hE]
      congr 2
      exact tsum_congr (fun n ↦ mul_comm _ _)

theorem l2_energy_le_sobolev {s : ℝ} (hs0 : 0 ≤ s) (g : BoundaryLp)
    (hs : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeff g n‖ ^ 2) :
    (∫ x, ‖g x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeff g n‖ ^ 2 := by
  rw [← tsum_sq_circle_fourierCoeff]
  apply (summable_sq_circle_fourierCoeff g).tsum_le_tsum _ hs
  intro n
  have hw : (1 : ℝ) ≤ (1 + (n : ℝ) ^ 2) ^ s := by
    calc
      _ = (1 : ℝ) ^ s := (Real.one_rpow s).symm
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by nlinarith [sq_nonneg (n : ℝ)]) hs0
  exact le_mul_of_one_le_left (sq_nonneg _) hw

/-- The forward energy bound also chooses its constant before the field. -/
theorem exists_uniform_gagliardo_energy_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : BoundaryLp),
      (Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeff g n‖ ^ 2) →
      gagliardoSq s g ≤ C * (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeff g n‖ ^ 2) := by
  obtain ⟨c, C, _, hC, hb⟩ := gagliardoKernel_two_sided hs0 hs1
  refine ⟨C, hC, fun g hs ↦ ?_⟩
  have hE := (integrable_iff_summable_sobolev hs0 hs1 g).mpr hs
  have hK := (summable_kernel_of_integrable hs1 g hE).congr (fun n ↦ mul_comm _ _)
  rw [gagliardoSq_eq_tsum_of_integrable hs1 g hE, ← tsum_mul_left]
  apply hK.tsum_le_tsum _ (hs.mul_left C)
  intro n
  have hw : |(n : ℝ)| ^ (2 * s) ≤ (1 + (n : ℝ) ^ 2) ^ s := by
    rw [homog_weight_eq]
    exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) hs0.le
  calc
    _ ≤ (C * |(n : ℝ)| ^ (2 * s)) * ‖fourierCoeff g n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hb n).2 (sq_nonneg _)
    _ ≤ (C * (1 + (n : ℝ) ^ 2) ^ s) * ‖fourierCoeff g n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC.le) (sq_nonneg _)
    _ = _ := by ring

/-- info: 'SteklovLean.BoundaryGagliardoRecognition.summable_kernel_of_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_kernel_of_integrable

/-- info: 'SteklovLean.BoundaryGagliardoRecognition.integrable_iff_summable_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrable_iff_summable_kernel

/-- info: 'SteklovLean.BoundaryGagliardoRecognition.gagliardoSq_eq_tsum_of_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardoSq_eq_tsum_of_integrable

/-- info: 'SteklovLean.BoundaryGagliardoRecognition.exists_sobolev_weight_le_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_sobolev_weight_le_kernel

/-- info: 'SteklovLean.BoundaryGagliardoRecognition.integrable_iff_summable_sobolev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrable_iff_summable_sobolev

/-- info: 'SteklovLean.BoundaryGagliardoRecognition.exists_uniform_sobolev_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_uniform_sobolev_energy_bound

/-- info: 'SteklovLean.BoundaryGagliardoRecognition.l2_energy_le_sobolev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l2_energy_le_sobolev

/-- info: 'SteklovLean.BoundaryGagliardoRecognition.exists_uniform_gagliardo_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_uniform_gagliardo_energy_bound

end SteklovLean.BoundaryGagliardoRecognition
