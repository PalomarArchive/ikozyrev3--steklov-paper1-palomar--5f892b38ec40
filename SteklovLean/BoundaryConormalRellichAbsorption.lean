module

public import SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Matrix
open scoped BigOperators ENNReal
namespace SteklovLean.BoundaryConormalRellichAbsorption
/-- The old bulk absorption hypothesis is strong enough for the boundary
mixed term; no further shrinking of the physical cover is needed. -/
theorem error_le_eighth {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant * ε ≤ 1 / 2) :
    ε ≤ 1 / 8 := by
  have hbase : 4 ≤ 4 * (2 * Real.pi)^2 := by nlinarith [Real.two_le_pi]
  have hconstant : 4 ≤ WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant := by
    unfold WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant
    exact hbase.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  have := mul_le_mul_of_nonneg_right hconstant hε
  linarith

/-- A coercive normal coefficient and a small off-diagonal coefficient
bound the normal trace by the actual conormal, with a tangential error. -/
theorem normal_square_le {a b n t r : ℝ} (ha : 1 / 2 ≤ a)
    (hb : |b| ≤ 1 / 8) (hr : r = -(a * n + b * t)) :
    n^2 ≤ 8 * r^2 + (1 / 8) * t^2 := by
  have ha2 : 1 / 4 ≤ a^2 := by nlinarith
  have hb2 : b^2 ≤ 1 / 64 := by
    have := abs_le.mp hb
    nlinarith
  have han := mul_le_mul_of_nonneg_right ha2 (sq_nonneg n)
  have hbt := mul_le_mul_of_nonneg_right hb2 (sq_nonneg t)
  have hsum : (a * n)^2 ≤ 2 * r^2 + 2 * (b * t)^2 := by
    rw [hr]
    nlinarith [sq_nonneg (a * n + 2 * b * t)]
  nlinarith only [han, hbt, hsum]

/-- Absorb the mixed term in the tangential Rellich inequality. Both first
traces are controlled by the conormal and the SAME bulk remainder. -/
theorem integral_absorption {a b n t r : ℝ → ℝ} {B : ℝ}
    (hn : MemLp n 2 volume) (ht : MemLp t 2 volume) (hrL : MemLp r 2 volume)
    (hcoef : ∀ᵐ x ∂(volume : Measure ℝ), 1 / 2 ≤ a x ∧ |b x| ≤ 1 / 8)
    (hflux : ∀ᵐ x ∂(volume : Measure ℝ), r x = -(a x * n x + b x * t x))
    (hB : 0 ≤ B)
    (hRellich : (∫ x, (t x)^2) ≤ 3 * (∫ x, (n x)^2) + 2 * B) :
    (∫ x, (n x)^2) + (∫ x, (t x)^2) ≤ 64 * ((∫ x, (r x)^2) + B) := by
  have hp : ∀ᵐ x ∂(volume : Measure ℝ),
      (n x)^2 ≤ 8 * (r x)^2 + (1 / 8) * (t x)^2 := by
    filter_upwards [hcoef, hflux] with x hc hf
    exact normal_square_le hc.1 hc.2 hf
  have hi := integral_mono_ae hn.integrable_sq
    ((hrL.integrable_sq.const_mul 8).add (ht.integrable_sq.const_mul (1 / 8))) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add (hrL.integrable_sq.const_mul 8) (ht.integrable_sq.const_mul (1 / 8)),
    integral_const_mul, integral_const_mul] at hi
  have hR : 0 ≤ ∫ x, (r x)^2 := integral_nonneg fun x ↦ sq_nonneg (r x)
  linarith

end SteklovLean.BoundaryConormalRellichAbsorption

/-- info: 'SteklovLean.BoundaryConormalRellichAbsorption.error_le_eighth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryConormalRellichAbsorption.error_le_eighth

/-- info: 'SteklovLean.BoundaryConormalRellichAbsorption.normal_square_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryConormalRellichAbsorption.normal_square_le

/-- info: 'SteklovLean.BoundaryConormalRellichAbsorption.integral_absorption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryConormalRellichAbsorption.integral_absorption
