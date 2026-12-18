module

public import SteklovLean.CircleFourierL2

@[expose] public section

/-! The genuine low Fourier sum of a real circle function. -/
noncomputable section
open Complex
open scoped ComplexConjugate
namespace SteklovLean.RealFourierLowModes

/-- The zero Fourier coefficient of a real field is real. -/
theorem zero_coefficient_real (f : AddCircle (2 * Real.pi) → ℝ) :
    fourierCoeff (fun θ ↦ (f θ : ℂ)) 0 =
      ((fourierCoeff (fun θ ↦ (f θ : ℂ)) 0).re : ℂ) := by
  have h := CircleFourierL2.fourierCoeff_neg_eq_conj_of_real f 0
  simp only [neg_zero] at h
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im h
    simp only [Complex.conj_im] at hi
    simp only [Complex.ofReal_im]
    linarith

/-- The actual first Fourier basis function is the usual trigonometric wave. -/
theorem first_basis (θ : ℝ) :
    @fourier (2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * (θ : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
    push_cast
    field_simp
  simp only [Int.cast_one]
  rw [he, Complex.exp_mul_I]
  simp

/-- Pairing the two actual first frequencies gives real cosine and sine terms. -/
theorem first_pair (z : ℂ) (θ : ℝ) :
    z * @fourier (2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi)) +
      conj z * @fourier (2 * Real.pi) (-1) (θ : AddCircle (2 * Real.pi)) =
      ((2 * (z.re * Real.cos θ - z.im * Real.sin θ) : ℝ) : ℂ) := by
  rw [show (-1 : ℤ) = -(1 : ℤ) by rfl, fourier_neg, first_basis]
  apply Complex.ext <;> simp <;> ring

/-- The exact three-mode sum of a real function has real trigonometric coefficients. -/
theorem low_sum (f : AddCircle (2 * Real.pi) → ℝ) (θ : ℝ) :
    (∑ n ∈ Finset.Icc (-1 : ℤ) 1, fourierCoeff (fun φ ↦ (f φ : ℂ)) n *
      @fourier (2 * Real.pi) n (θ : AddCircle (2 * Real.pi))) =
      (((fourierCoeff (fun φ ↦ (f φ : ℂ)) 0).re +
        2 * ((fourierCoeff (fun φ ↦ (f φ : ℂ)) 1).re * Real.cos θ -
          (fourierCoeff (fun φ ↦ (f φ : ℂ)) 1).im * Real.sin θ) : ℝ) : ℂ) := by
  have hset : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    show (-1 : ℤ) ≠ 0 by norm_num, show (-1 : ℤ) ≠ 1 by norm_num,
    show (0 : ℤ) ≠ 1 by norm_num, or_self, not_false_eq_true,
    Finset.sum_singleton, fourier_zero, mul_one]
  rw [CircleFourierL2.fourierCoeff_neg_eq_conj_of_real f 1]
  have hp := first_pair (fourierCoeff (fun φ ↦ (f φ : ℂ)) 1) θ
  rw [zero_coefficient_real f]
  push_cast at hp ⊢
  linear_combination hp

end SteklovLean.RealFourierLowModes

/-- info: 'SteklovLean.RealFourierLowModes.zero_coefficient_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealFourierLowModes.zero_coefficient_real

/-- info: 'SteklovLean.RealFourierLowModes.first_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealFourierLowModes.first_basis

/-- info: 'SteklovLean.RealFourierLowModes.first_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealFourierLowModes.first_pair

/-- info: 'SteklovLean.RealFourierLowModes.low_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealFourierLowModes.low_sum
