module

public import SteklovLean.RealFourierLowModes

@[expose] public section

/-! # Exact signed Fourier waves as puncture powers

Positive frequencies use the conjugate puncture, negative frequencies use
the puncture itself. The original period 2 pi is retained exactly.
-/
noncomputable section
open scoped ComplexConjugate
namespace SteklovLean.FourierPuncturePowers

/-- The actual Fourier basis has its literal integer angular exponent. -/
theorem wave (n : ℤ) (θ : ℝ) :
    @fourier (2 * Real.pi) n (θ : AddCircle (2 * Real.pi)) =
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

/-- A negative signed wave with damping is exactly a puncture power. -/
theorem negative_power (t θ : ℝ) (n : ℕ) :
    Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I) ^ n =
      (Real.exp (-(n : ℝ) * t) : ℂ) *
        @fourier (2 * Real.pi) (-(n : ℤ)) (θ : AddCircle (2 * Real.pi)) := by
  rw [← Complex.exp_nat_mul, wave, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A positive signed wave with damping is exactly a conjugate puncture power. -/
theorem positive_power (t θ : ℝ) (n : ℕ) :
    conj (Complex.exp (-(t : ℂ) - (θ : ℂ) * Complex.I)) ^ n =
      (Real.exp (-(n : ℝ) * t) : ℂ) *
        @fourier (2 * Real.pi) (n : ℤ) (θ : AddCircle (2 * Real.pi)) := by
  have h := congrArg conj (negative_power t θ n)
  simpa only [map_pow, map_mul, Complex.conj_ofReal, fourier_neg,
    starRingEnd_self_apply] using h

end SteklovLean.FourierPuncturePowers

/-- info: 'SteklovLean.FourierPuncturePowers.wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FourierPuncturePowers.wave

/-- info: 'SteklovLean.FourierPuncturePowers.negative_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FourierPuncturePowers.negative_power

/-- info: 'SteklovLean.FourierPuncturePowers.positive_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FourierPuncturePowers.positive_power
