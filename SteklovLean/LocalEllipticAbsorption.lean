module

public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Real.Basic

@[expose] public section

/-! # Numerical absorption for localized elliptic estimates -/

namespace SteklovLean.LocalEllipticAbsorption

/-- Absorb a small multiple of the highest-order norm from the right-hand side of a local
elliptic estimate. The displayed constant is the one used when freezing variable coefficients. -/
theorem absorb {H C V P ε : ℝ} (hsmall : C * ε < 1)
    (hestimate : H ≤ C * (V + P + ε * H)) :
    H ≤ (C / (1 - C * ε)) * (V + P) := by
  have hd : 0 < 1 - C * ε := sub_pos.mpr hsmall
  have hmul : H * (1 - C * ε) ≤ C * (V + P) := by
    nlinarith
  have hdiv : H ≤ (C * (V + P)) / (1 - C * ε) := (le_div_iff₀ hd).2 hmul
  simpa only [div_mul_eq_mul_div] using hdiv

/-- A convenient half-smallness specialization with the simpler constant `2*C`. -/
theorem absorb_of_mul_le_half {H C V P ε : ℝ} (hH : 0 ≤ H)
    (hsmall : C * ε ≤ 1 / 2)
    (hestimate : H ≤ C * (V + P + ε * H)) :
    H ≤ 2 * C * (V + P) := by
  have hd : 0 < 1 - C * ε := by linarith
  have hmul : H * (1 - C * ε) ≤ C * (V + P) := by
    nlinarith
  have hden : 1 / 2 ≤ 1 - C * ε := by linarith
  have hleft : H / 2 ≤ H * (1 - C * ε) := by
    nlinarith [mul_nonneg hH (sub_nonneg.mpr hden)]
  nlinarith

end SteklovLean.LocalEllipticAbsorption

section AxiomCheck

/-- info: 'SteklovLean.LocalEllipticAbsorption.absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalEllipticAbsorption.absorb

/-- info: 'SteklovLean.LocalEllipticAbsorption.absorb_of_mul_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalEllipticAbsorption.absorb_of_mul_le_half

end AxiomCheck
