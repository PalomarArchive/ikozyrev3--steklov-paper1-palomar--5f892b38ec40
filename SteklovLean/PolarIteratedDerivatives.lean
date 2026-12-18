module

public import SteklovLean.PolarAnalyticOperators
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-! # Actual iterated polar derivatives of analytic corrections

Repeated physical partial derivatives equal the analytic vector-field
coefficients, with one explicit inverse radius for each radial derivative.
The identities concern Mathlib's iterated derivatives of the actual functions.
-/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace SteklovLean.PolarIteratedDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open PolarAnalyticOperators PolarReciprocalCoordinate AnalyticLinearVectorField

/-- The exact derivative of the explicit inverse-radius power. -/
theorem hasDerivAt_inv_pow {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    HasDerivAt (fun s : ℝ ↦ (s⁻¹) ^ n) (-(n : ℝ) * (r⁻¹) ^ (n + 1)) r := by
  cases n with
  | zero => simpa using hasDerivAt_const r (1 : ℝ)
  | succ n =>
    convert! (hasDerivAt_inv hr).pow (n + 1) using 1
    simp only [Nat.add_sub_cancel, inv_pow, pow_succ, Nat.cast_add, Nat.cast_one]
    ring

/-- Differentiating a radial coefficient introduces exactly the next radial
operator and one extra inverse radius. -/
theorem hasDerivAt_scaled_radial {f : ℂ → E} {r : ℝ} (hr : r ≠ 0) (φ : ℝ) (n : ℕ)
    (hf : DifferentiableAt ℝ f (reciprocal r φ)) :
    HasDerivAt (fun s : ℝ ↦ (s⁻¹) ^ n • f (reciprocal s φ))
      ((r⁻¹) ^ (n + 1) • (-(n : ℝ) • f (reciprocal r φ) -
        act (ContinuousLinearMap.id ℝ ℂ) f (reciprocal r φ))) r := by
  have hh := (hasDerivAt_inv_pow hr n).smul (hasDerivAt_radial_comp hr φ hf)
  convert! hh using 1
  simp only [smul_sub, smul_smul, neg_mul, pow_succ]
  module

/-- Every actual angular derivative is the corresponding analytic angular
coefficient on the whole circle at any allowed physical radius. -/
theorem angular_identity {f : ℂ → E} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℝ f (ball 0 R)) (hf0 : f 0 = 0)
    (hd : HasFDerivAt f (0 : ℂ →L[ℝ] E) 0) (n : ℕ) {r : ℝ}
    (hr : 0 < r) (hrR : r⁻¹ < R) (φ : ℝ) :
    iteratedDeriv n (fun θ ↦ f (reciprocal r θ)) φ = angularIter n f (reciprocal r φ) := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (fun θ ↦ f (reciprocal r θ)) =
        fun θ ↦ angularIter n f (reciprocal r θ) := funext ih
    rw [he]
    have hmem : reciprocal r φ ∈ ball 0 R := by
      simpa only [mem_ball, dist_zero_right, norm_reciprocal hr] using hrR
    exact (hasDerivAt_angular_comp r φ ((angular_regular hR hf hf0 hd n).1 _ hmem).differentiableAt).deriv

/-- Every actual radial derivative is the radial coefficient multiplied by
the corresponding inverse-radius power, throughout the open physical tail. -/
theorem radial_identity {f : ℂ → E} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℝ f (ball 0 R)) (hf0 : f 0 = 0)
    (hd : HasFDerivAt f (0 : ℂ →L[ℝ] E) 0) (n : ℕ) {r : ℝ}
    (hr : 0 < r) (hrR : r⁻¹ < R) (φ : ℝ) :
    iteratedDeriv n (fun s ↦ f (reciprocal s φ)) r =
      (r⁻¹) ^ n • radialIter n f (reciprocal r φ) := by
  induction n generalizing r with
  | zero => simp [iteratedDeriv_zero, radialIter]
  | succ n ih =>
    have he : iteratedDeriv n (fun s ↦ f (reciprocal s φ)) =ᶠ[𝓝 r]
        fun s ↦ (s⁻¹) ^ n • radialIter n f (reciprocal s φ) := by
      filter_upwards [Ioi_mem_nhds hr,
        (continuousAt_inv₀ hr.ne').preimage_mem_nhds (Iio_mem_nhds hrR)] with s hs hsR
      exact ih hs hsR
    rw [iteratedDeriv_succ, he.deriv_eq]
    have hmem : reciprocal r φ ∈ ball 0 R := by
      simpa only [mem_ball, dist_zero_right, norm_reciprocal hr] using hrR
    exact (hasDerivAt_scaled_radial hr.ne' φ n
      ((radial_regular hR hf hf0 hd n).1 _ hmem).differentiableAt).deriv

end SteklovLean.PolarIteratedDerivatives

/-- info: 'SteklovLean.PolarIteratedDerivatives.hasDerivAt_inv_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarIteratedDerivatives.hasDerivAt_inv_pow

/-- info: 'SteklovLean.PolarIteratedDerivatives.hasDerivAt_scaled_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarIteratedDerivatives.hasDerivAt_scaled_radial

/-- info: 'SteklovLean.PolarIteratedDerivatives.angular_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarIteratedDerivatives.angular_identity

/-- info: 'SteklovLean.PolarIteratedDerivatives.radial_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarIteratedDerivatives.radial_identity
