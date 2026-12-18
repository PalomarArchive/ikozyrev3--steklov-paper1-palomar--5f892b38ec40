module

public import SteklovLean.ExteriorPunctureChart
public import SteklovLean.LogarithmicCorrection

@[expose] public section

/-! # The literal reciprocal of the physical polar coordinate

The radius is the original horizontal graph radius. Radial and angular
derivatives are the actual one-variable derivatives of the displayed map.
-/
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace SteklovLean.PolarReciprocalCoordinate

/-- The reciprocal of the physical complex polar coordinate. -/
def reciprocal (r φ : ℝ) : ℂ := r⁻¹ • Complex.exp (-(φ : ℂ) * Complex.I)

/-- The literal reciprocal has exactly inverse physical radius. -/
theorem norm_reciprocal {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    ‖reciprocal r φ‖ = r⁻¹ := by
  simp [reciprocal, Complex.norm_exp, abs_of_pos hr]

/-- The original horizontal polar point has its literal complex reading. -/
theorem baseComplex_polar (r φ : ℝ) :
    ExteriorPunctureChart.baseComplex (RegularEndGraph.polarBase r φ) =
      (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  apply ExteriorPunctureChart.baseComplex.symm.injective
  rw [ExteriorPunctureChart.baseComplex.symm_apply_apply]
  change RegularEndGraph.polarBase r φ =
    Complex.isometryOfOrthonormal RegularEndGraph.polarCoordinateOrthonormalBasis _
  rw [Complex.isometryOfOrthonormal_apply, RegularEndGraph.polarCoordinateOrthonormalBasis_zero,
    RegularEndGraph.polarCoordinateOrthonormalBasis_one]
  apply (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).injective
  simp [RegularEndGraph.polarBase, Complex.exp_ofReal_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- The displayed reciprocal is exactly the reciprocal of the original
horizontal graph polar coordinate, including its prescribed normalization. -/
theorem reciprocal_eq_inv_polar (r φ : ℝ) :
    reciprocal r φ = (ExteriorPunctureChart.baseComplex (RegularEndGraph.polarBase r φ))⁻¹ := by
  rw [baseComplex_polar, mul_inv_rev]
  simp [reciprocal, Complex.real_smul, Complex.exp_neg, mul_comm]

/-- Positive physical radius gives the literal exponential cylinder reading. -/
theorem reciprocal_eq_exp {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    reciprocal r φ = Complex.exp (-(Real.log r : ℂ) - (φ : ℂ) * Complex.I) := by
  simp [reciprocal, Complex.real_smul, Complex.exp_sub, Complex.exp_neg,
    ← Complex.ofReal_exp, Real.exp_log hr, div_eq_mul_inv, neg_mul]

/-- The physical angle retains its full period. -/
theorem periodic (r : ℝ) : Function.Periodic (reciprocal r) (2 * Real.pi) := by
  intro φ
  have he : -((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      -(φ : ℂ) * Complex.I + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  simp only [reciprocal, he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Genuine radial derivative of the reciprocal physical polar coordinate. -/
theorem hasDerivAt_radial {r : ℝ} (hr : r ≠ 0) (φ : ℝ) :
    HasDerivAt (fun s ↦ reciprocal s φ)
      (-(r ^ 2)⁻¹ • Complex.exp (-(φ : ℂ) * Complex.I)) r :=
  (hasDerivAt_inv hr).smul_const _

/-- Genuine angular derivative of the same reciprocal coordinate. -/
theorem hasDerivAt_angular (r φ : ℝ) :
    HasDerivAt (reciprocal r) (-Complex.I * reciprocal r φ) φ := by
  have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 φ := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have h := ((hc.neg.mul_const Complex.I).cexp).const_smul r⁻¹
  convert! h using 1
  simp only [reciprocal, Pi.neg_apply, neg_mul, one_mul, Complex.real_smul, mul_neg]
  ring

/-- The radial derivative gains an inverse radius and the angular derivative
preserves the inverse radius, with exact norms. -/
theorem derivative_norms {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    ‖deriv (fun s ↦ reciprocal s φ) r‖ = (r ^ 2)⁻¹ ∧
      ‖deriv (reciprocal r) φ‖ = r⁻¹ := by
  constructor
  · rw [(hasDerivAt_radial hr.ne' φ).deriv]
    simp [Complex.norm_exp]
  · rw [(hasDerivAt_angular r φ).deriv, norm_mul, norm_neg, Complex.norm_I, one_mul,
      norm_reciprocal hr]

/-- The actual logarithmic correction gives a true cylindrical expression
and its exact logarithmic radius, without selecting a global inverse angle. -/
theorem corrected_cylinder {Q : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r) (φ : ℝ)
    (hs : 1 + Q (reciprocal r φ) ∈ Complex.slitPlane)
    (hz : z = reciprocal r φ * (1 + Q (reciprocal r φ))) :
    let L := LogarithmicCorrection.correction Q (reciprocal r φ);
    -Real.log ‖z‖ = Real.log r - L.re ∧
      z = Complex.exp (-((Real.log r - L.re : ℝ) : ℂ) - ((φ - L.im : ℝ) : ℂ) * Complex.I) := by
  dsimp only
  let L := LogarithmicCorrection.correction Q (reciprocal r φ)
  have hξ : reciprocal r φ ≠ 0 := norm_pos_iff.mp (by rw [norm_reciprocal hr]; positivity)
  refine ⟨?_, ?_⟩
  · have hh := LogarithmicCorrection.radius_identity hξ hs hz
    simpa only [norm_reciprocal hr, Real.log_inv, neg_neg] using hh
  · have he : Complex.exp L = 1 + Q (reciprocal r φ) :=
      Complex.exp_log (Complex.slitPlane_ne_zero hs)
    change z = Complex.exp (-((Real.log r - L.re : ℝ) : ℂ) - ((φ - L.im : ℝ) : ℂ) * Complex.I)
    calc
      z = reciprocal r φ * Complex.exp L := by rw [he]; exact hz
      _ = Complex.exp (-(Real.log r : ℂ) - (φ : ℂ) * Complex.I) * Complex.exp L :=
        congrArg (fun w ↦ w * Complex.exp L) (reciprocal_eq_exp hr φ)
      _ = Complex.exp (-(Real.log r : ℂ) - (φ : ℂ) * Complex.I + L) := (Complex.exp_add _ _).symm
      _ = _ := by
        congr 1
        conv_lhs => rw [← Complex.re_add_im L]
        push_cast
        ring

end SteklovLean.PolarReciprocalCoordinate

/-- info: 'SteklovLean.PolarReciprocalCoordinate.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarReciprocalCoordinate.reciprocal

/-- info: 'SteklovLean.PolarReciprocalCoordinate.norm_reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarReciprocalCoordinate.norm_reciprocal

/-- info: 'SteklovLean.PolarReciprocalCoordinate.baseComplex_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarReciprocalCoordinate.baseComplex_polar

/-- info: 'SteklovLean.PolarReciprocalCoordinate.reciprocal_eq_inv_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarReciprocalCoordinate.reciprocal_eq_inv_polar

/-- info: 'SteklovLean.PolarReciprocalCoordinate.reciprocal_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarReciprocalCoordinate.reciprocal_eq_exp

/-- info: 'SteklovLean.PolarReciprocalCoordinate.periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarReciprocalCoordinate.periodic

/-- info: 'SteklovLean.PolarReciprocalCoordinate.hasDerivAt_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarReciprocalCoordinate.hasDerivAt_radial

/-- info: 'SteklovLean.PolarReciprocalCoordinate.hasDerivAt_angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarReciprocalCoordinate.hasDerivAt_angular

/-- info: 'SteklovLean.PolarReciprocalCoordinate.derivative_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarReciprocalCoordinate.derivative_norms

/-- info: 'SteklovLean.PolarReciprocalCoordinate.corrected_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarReciprocalCoordinate.corrected_cylinder
