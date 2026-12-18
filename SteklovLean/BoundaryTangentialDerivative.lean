module

public import SteklovLean.IntrinsicBoundarySobolevHsFractional
public import SteklovLean.BoundaryFourierCompleteness

@[expose] public section

/-!
# Bounded angular and rescaled tangential derivatives of fractional traces

The existing real coefficient derivative H³/² → H¹/² is linear and bounded.
Dividing by the actual angular scale recovers the derivative in the original
boundary-line coordinate. No physical chart transition or metric conormal is
identified by this coefficient-space construction alone.
-/

noncomputable section

open MeasureTheory Set Function
open scoped Topology

namespace SteklovLean.BoundaryTangentialDerivative

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale BoundaryCircle.IntrinsicHsFractional

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

private theorem eval_add {s : ℝ} (f g : ConjugateSymmetricFiniteHs κ s) (p : κ × ℤ) :
    (f + g).1 p = f.1 p + g.1 p :=
  finiteHs_ae_eq_pointwise_functions (Lp.coeFn_add f.1 g.1) p

private theorem eval_smul {s : ℝ} (r : ℝ) (f : ConjugateSymmetricFiniteHs κ s) (p : κ × ℤ) :
    (r • f).1 p = r • f.1 p :=
  finiteHs_ae_eq_pointwise_functions (Lp.coeFn_smul r f.1) p

variable [DecidableEq κ] [Nonempty κ]

/-- The genuine angular derivative as a real-linear map between the
installed fractional coefficient carriers. -/
def angularDerivativeLinear : B32 κ →ₗ[ℝ] B12 κ where
  toFun := csDeriv (by norm_num : (3 / 2 : ℝ) = 1 / 2 + 1)
  map_add' f g := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [] with p
    change (csDeriv _ (f + g)).1 p = (csDeriv _ f + csDeriv _ g).1 p
    rw [csDeriv_coeff, eval_add, eval_add, csDeriv_coeff, csDeriv_coeff]
    ring
  map_smul' r f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [] with p
    change (csDeriv _ (r • f)).1 p = (r • csDeriv _ f).1 p
    rw [csDeriv_coeff, eval_smul, eval_smul, csDeriv_coeff]
    simp only [Complex.real_smul]
    ring

theorem norm_angularDerivativeLinear_le (f : B32 κ) : ‖angularDerivativeLinear f‖ ≤ ‖f‖ := by
  have H := b32_norm_sq_eq_deriv f
  have hsq : ‖angularDerivativeLinear f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    change ‖csDeriv (by norm_num : (3 / 2 : ℝ) = 1 / 2 + 1) f‖ ^ 2 ≤ _
    nlinarith [sq_nonneg ‖conjugateSymmetricFiniteHsInclusion
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) f‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

def angularDerivative : B32 κ →L[ℝ] B12 κ :=
  angularDerivativeLinear.mkContinuous 1 (fun f ↦ by simpa using norm_angularDerivativeLinear_le f)

theorem angularDerivative_coeff (f : B32 κ) (p : κ × ℤ) :
    (angularDerivative f).1 p = Complex.I * (p.2 : ℂ) * f.1 p := csDeriv_coeff _ f p

theorem norm_angularDerivative_le (f : B32 κ) : ‖angularDerivative f‖ ≤ ‖f‖ :=
  norm_angularDerivativeLinear_le f

/-- Undo the angular rescaling to differentiate in the actual line coordinate. -/
def tangentialDerivative (scale : ℝ) : B32 κ →L[ℝ] B12 κ := scale⁻¹ • angularDerivative

theorem tangentialDerivative_coeff (scale : ℝ) (f : B32 κ) (p : κ × ℤ) :
    (tangentialDerivative scale f).1 p =
      (scale⁻¹ : ℝ) • (Complex.I * (p.2 : ℂ) * f.1 p) := by
  change (scale⁻¹ • angularDerivative f).1 p = _
  rw [eval_smul, angularDerivative_coeff]

theorem norm_tangentialDerivative_le {scale : ℝ} (hscale : 0 < scale) (f : B32 κ) :
    ‖tangentialDerivative scale f‖ ≤ scale⁻¹ * ‖f‖ := by
  change ‖scale⁻¹ • angularDerivative f‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale)]
  exact mul_le_mul_of_nonneg_left (norm_angularDerivative_le f) (by positivity)

/-- info: 'SteklovLean.BoundaryTangentialDerivative.angularDerivativeLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms angularDerivativeLinear

/-- info: 'SteklovLean.BoundaryTangentialDerivative.norm_angularDerivativeLinear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_angularDerivativeLinear_le

/-- info: 'SteklovLean.BoundaryTangentialDerivative.angularDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms angularDerivative

/-- info: 'SteklovLean.BoundaryTangentialDerivative.angularDerivative_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms angularDerivative_coeff

/-- info: 'SteklovLean.BoundaryTangentialDerivative.norm_angularDerivative_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_angularDerivative_le

/-- info: 'SteklovLean.BoundaryTangentialDerivative.tangentialDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentialDerivative

/-- info: 'SteklovLean.BoundaryTangentialDerivative.tangentialDerivative_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentialDerivative_coeff

/-- info: 'SteklovLean.BoundaryTangentialDerivative.norm_tangentialDerivative_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_tangentialDerivative_le

end SteklovLean.BoundaryTangentialDerivative
