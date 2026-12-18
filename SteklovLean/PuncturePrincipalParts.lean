module

public import SteklovLean.HuberOssermanHarmonic

@[expose] public section

/-!
# The three principal parts at a regular-end puncture

These are the literal local functions used to construct the Dirichlet-kernel
basis in the article: `-log |ζ|`, `Re (ζ⁻¹)`, and `Im (ζ⁻¹)`.  Their harmonicity
on the punctured plane and their exact cylinder readings are proved here before
any cutoff or compact Dirichlet correction is introduced.
-/

noncomputable section

open Real
open InnerProductSpace Laplacian

namespace SteklovLean.PuncturePrincipalParts

open HuberOssermanBridge
open HuberOssermanHarmonic

/-- The logarithmic principal part at the puncture. -/
def logarithmic (z : ℂ) : ℝ := -Real.log ‖z‖

/-- The real first-order pole at the puncture. -/
def realPole (z : ℂ) : ℝ := (z⁻¹).re

/-- The imaginary first-order pole at the puncture. -/
def imaginaryPole (z : ℂ) : ℝ := (z⁻¹).im

/-- The real three-parameter family of puncture principal parts. -/
def principalPart (c : Fin 3 → ℝ) (z : ℂ) : ℝ :=
  c 0 * logarithmic z + c 1 * realPole z + c 2 * imaginaryPole z

theorem harmonicAt_logarithmic {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt logarithmic z := by
  exact (analyticAt_id.harmonicAt_log_norm hz).neg

theorem harmonicAt_realPole {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt realPole z := by
  exact (analyticAt_id.inv hz).harmonicAt_re

theorem harmonicAt_imaginaryPole {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt imaginaryPole z := by
  exact (analyticAt_id.inv hz).harmonicAt_im

/-- Every real linear combination is harmonic away from the puncture. -/
theorem harmonicAt_principalPart (c : Fin 3 → ℝ) {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (principalPart c) z := by
  rw [show principalPart c =
      c 0 • logarithmic + c 1 • realPole + c 2 • imaginaryPole by
    funext w
    simp [principalPart]]
  exact (((harmonicAt_logarithmic hz).const_smul (c := c 0)).add
    ((harmonicAt_realPole hz).const_smul (c := c 1))).add
      ((harmonicAt_imaginaryPole hz).const_smul (c := c 2))

/-- The standard complex cylinder point `t + iθ`. -/
def cylinderPoint (t θ : ℝ) : ℂ := (t : ℂ) + Complex.I * (θ : ℂ)

theorem logarithmic_punctureExp (t θ : ℝ) :
    logarithmic (punctureExp (cylinderPoint t θ)) = t := by
  rw [logarithmic, norm_punctureExp]
  simp [cylinderPoint]

theorem inv_punctureExp (w : ℂ) : (punctureExp w)⁻¹ = Complex.exp w := by
  rw [punctureExp, Complex.exp_neg, inv_inv]

theorem realPole_punctureExp (t θ : ℝ) :
    realPole (punctureExp (cylinderPoint t θ)) = Real.exp t * Real.cos θ := by
  rw [realPole, inv_punctureExp, Complex.exp_re]
  simp [cylinderPoint]

theorem imaginaryPole_punctureExp (t θ : ℝ) :
    imaginaryPole (punctureExp (cylinderPoint t θ)) = Real.exp t * Real.sin θ := by
  rw [imaginaryPole, inv_punctureExp, Complex.exp_im]
  simp [cylinderPoint]

/-- Exact growing-mode reading of the combined principal part. -/
theorem principalPart_punctureExp (c : Fin 3 → ℝ) (t θ : ℝ) :
    principalPart c (punctureExp (cylinderPoint t θ)) =
      c 0 * t + c 1 * (Real.exp t * Real.cos θ) +
        c 2 * (Real.exp t * Real.sin θ) := by
  rw [principalPart, logarithmic_punctureExp, realPole_punctureExp,
    imaginaryPole_punctureExp]

/-- In reciprocal coordinates the singular family is the ordinary
logarithmic-plus-affine growing family. -/
theorem principalPart_inv (c : Fin 3 → ℝ) (z : ℂ) :
    principalPart c z⁻¹ =
      c 0 * Real.log ‖z‖ + c 1 * z.re + c 2 * z.im := by
  simp [principalPart, logarithmic, realPole, imaginaryPole, Real.log_inv]

/-- On the exterior of the unit disk every reciprocal principal part has at
most linear growth.  This is the pointwise input for the weighted value
integral at `-3 < δ < -2`. -/
theorem abs_principalPart_inv_le (c : Fin 3 → ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    |principalPart c z⁻¹| ≤ (|c 0| + |c 1| + |c 2|) * ‖z‖ := by
  rw [principalPart_inv]
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hlog0 : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz
  have hlog : Real.log ‖z‖ ≤ ‖z‖ :=
    (Real.log_le_sub_one_of_pos hzpos).trans (sub_le_self _ zero_le_one)
  calc
    |c 0 * Real.log ‖z‖ + c 1 * z.re + c 2 * z.im| ≤
        |c 0 * Real.log ‖z‖| + |c 1 * z.re| + |c 2 * z.im| := by
          exact abs_add_three _ _ _
    _ = |c 0| * Real.log ‖z‖ + |c 1| * |z.re| + |c 2| * |z.im| := by
      simp only [abs_mul, abs_of_nonneg hlog0]
    _ ≤ |c 0| * ‖z‖ + |c 1| * ‖z‖ + |c 2| * ‖z‖ := by
      gcongr
      · exact Complex.abs_re_le_norm z
      · exact Complex.abs_im_le_norm z
    _ = (|c 0| + |c 1| + |c 2|) * ‖z‖ := by ring

/-- The family is linear in its three coefficients. -/
theorem principalPart_add (c d : Fin 3 → ℝ) :
    principalPart (c + d) = principalPart c + principalPart d := by
  funext z
  simp [principalPart]
  ring

theorem principalPart_smul (a : ℝ) (c : Fin 3 → ℝ) :
    principalPart (a • c) = a • principalPart c := by
  funext z
  simp [principalPart]
  ring

end SteklovLean.PuncturePrincipalParts

section AxiomCheck

open SteklovLean.PuncturePrincipalParts

/-- info: 'SteklovLean.PuncturePrincipalParts.harmonicAt_logarithmic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonicAt_logarithmic

/-- info: 'SteklovLean.PuncturePrincipalParts.harmonicAt_realPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonicAt_realPole

/-- info: 'SteklovLean.PuncturePrincipalParts.harmonicAt_imaginaryPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonicAt_imaginaryPole

/-- info: 'SteklovLean.PuncturePrincipalParts.harmonicAt_principalPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonicAt_principalPart

/-- info: 'SteklovLean.PuncturePrincipalParts.principalPart_punctureExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalPart_punctureExp

/-- info: 'SteklovLean.PuncturePrincipalParts.principalPart_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalPart_inv

/-- info: 'SteklovLean.PuncturePrincipalParts.abs_principalPart_inv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_principalPart_inv_le

/-- info: 'SteklovLean.PuncturePrincipalParts.principalPart_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalPart_add

/-- info: 'SteklovLean.PuncturePrincipalParts.principalPart_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalPart_smul

end AxiomCheck
