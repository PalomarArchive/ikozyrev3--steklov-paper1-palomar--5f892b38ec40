module

public import SteklovLean.FraserSargentPhysicalRealizations

@[expose] public section

/-! # The radial Fourier extensions selected in the article

These are the literal profiles in equation efs_realization, before the
remaining assembly into a common physical Lagrangian operator.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped RealInnerProductSpace
namespace SteklovLean.FraserSargentFourierExtensions
open FraserSargentParametrization

/-- Boundary metric speed for the actual normalized EFS(k,1). -/
def boundarySpeed (k : ℕ) (T : ℝ) : ℝ :=
  Real.sqrt (metricFactor k 1 (boundaryScale k 1 T) T)

/-- The exact extension chosen in the article, including the constant mode. -/
def extension (k N n : ℕ) (T t : ℝ) : ℝ :=
  if n = 0 then 1 else if n = 1 then Real.sinh t / Real.sinh T
  else if n = k ∧ k ≤ N then Real.cosh ((k : ℝ)*t) / Real.cosh ((k : ℝ)*T)
  else Real.exp (-(n : ℝ)*(t-T))

def extensionDerivative (k N n : ℕ) (T t : ℝ) : ℝ :=
  if n = 0 then 0 else if n = 1 then Real.cosh t / Real.sinh T
  else if n = k ∧ k ≤ N then (k : ℝ)*Real.sinh ((k : ℝ)*t) / Real.cosh ((k : ℝ)*T)
  else -(n : ℝ)*Real.exp (-(n : ℝ)*(t-T))

theorem hasDerivAt_extension (k N n : ℕ) (T t : ℝ) :
    HasDerivAt (extension k N n T) (extensionDerivative k N n T t) t := by
  unfold extension extensionDerivative
  split_ifs with h0 h1 hk
  · exact hasDerivAt_const t 1
  · exact (Real.hasDerivAt_sinh t).div_const _
  · simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using ((Real.hasDerivAt_cosh ((k : ℝ)*t)).comp t
      ((hasDerivAt_id t).const_mul (k : ℝ))).div_const (Real.cosh ((k : ℝ)*T))
  · simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using (Real.hasDerivAt_exp (-(n : ℝ)*(t-T))).comp t
      (((hasDerivAt_id t).sub_const T).const_mul (-(n : ℝ)))

/-- Each selected profile solves the separated harmonic mode equation. -/
theorem hasDerivAt_extensionDerivative (k N n : ℕ) (T t : ℝ) :
    HasDerivAt (extensionDerivative k N n T)
      ((n : ℝ)^2 * extension k N n T t) t := by
  unfold extensionDerivative extension
  split_ifs with h0 h1 hk
  · simpa [h0] using hasDerivAt_const t (0 : ℝ)
  · simpa [h1] using (Real.hasDerivAt_cosh t).div_const (Real.sinh T)
  · have h := (((Real.hasDerivAt_sinh ((k : ℝ)*t)).comp t
      ((hasDerivAt_id t).const_mul (k : ℝ))).const_mul (k : ℝ)).div_const
        (Real.cosh ((k : ℝ)*T))
    simp only [Function.comp_def, id_eq, mul_one] at h
    convert h using 1 <;> first | rfl | rw [hk.1]; ring
  · have h := ((Real.hasDerivAt_exp (-(n : ℝ)*(t-T))).comp t
      (((hasDerivAt_id t).sub_const T).const_mul (-(n : ℝ)))).const_mul (-(n : ℝ))
    simp only [Function.comp_def, id_eq, mul_one] at h
    convert h using 1 <;> first | rfl | ring

theorem extension_mode_equation (k N n : ℕ) (T t : ℝ) :
    deriv (fun u => deriv (extension k N n T) u) t =
      (n : ℝ)^2 * extension k N n T t := by
  simp_rw [(hasDerivAt_extension k N n T _).deriv]
  exact (hasDerivAt_extensionDerivative k N n T t).deriv

theorem extension_boundary (k N n : ℕ) (T : ℝ) (hT : 0 < T) :
    extension k N n T T = 1 := by
  unfold extension
  split_ifs <;> simp [div_self (Real.sinh_pos_iff.mpr hT).ne',
    div_self (Real.cosh_pos ((k : ℝ)*T)).ne']

theorem boundarySpeed_pos (k : ℕ) (T : ℝ) (hk : k ≠ 0) :
    0 < boundarySpeed k T := by
  apply Real.sqrt_pos.mpr
  exact metricFactor_pos k 1 (boundaryScale k 1 T) T
    (Nat.cast_ne_zero.mpr hk) one_ne_zero (boundaryScale_pos k 1 T one_ne_zero).ne'

/-- This physical speed identity is derived from the actual induced metric
and normalized free-boundary root, not supplied as spectral data. -/
theorem boundarySpeed_eq_coth (k : ℕ) (T : ℝ) (hT : 0 < T)
    (hroot : (k : ℝ)*Real.tanh T*Real.tanh ((k : ℝ)*T) = 1) :
    boundarySpeed k T = Real.cosh T / Real.sinh T := by
  have hp := timeVector_parallel_of_boundary_equation (k : ℝ) 1
    (boundaryScale k 1 T) T 0 (by norm_num) hT (by simpa using hroot)
  have hm := time_squared_norm (k : ℝ) 1 (boundaryScale k 1 T) T 0
  rw [hp, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, boundary_position_norm_eq_one _ _ _ _ one_ne_zero] at hm
  have hm' : metricFactor k 1 (boundaryScale k 1 T) T =
      (Real.cosh T / Real.sinh T)^2 := by simpa [pow_two] using hm.symm
  unfold boundarySpeed
  rw [hm', Real.sqrt_sq_eq_abs, abs_of_pos
    (div_pos (Real.cosh_pos T) (Real.sinh_pos_iff.mpr hT))]

theorem boundarySpeed_eq_ktanh (k : ℕ) (T : ℝ) (hT : 0 < T)
    (hroot : (k : ℝ)*Real.tanh T*Real.tanh ((k : ℝ)*T) = 1) :
    boundarySpeed k T = (k : ℝ)*Real.tanh ((k : ℝ)*T) := by
  rw [boundarySpeed_eq_coth k T hT hroot]
  rw [div_eq_iff (Real.sinh_pos_iff.mpr hT).ne']
  rw [Real.tanh_eq_sinh_div_cosh T] at hroot
  field_simp [(Real.cosh_pos T).ne'] at hroot
  nlinarith [hroot]

/-- The radial conormal coefficient, using the actual boundary metric speed.
Its identification with the intrinsic conormal on arbitrary modes is tracked
separately from these scalar profile calculations. -/
def conormalCoefficient (k N n : ℕ) (T : ℝ) : ℝ :=
  -(boundarySpeed k T)⁻¹ * deriv (extension k N n T) T

theorem conormalCoefficient_eq (k N n : ℕ) (T : ℝ) :
    conormalCoefficient k N n T =
      if n = 0 then 0 else if n = 1 then
        - (Real.cosh T / Real.sinh T) / boundarySpeed k T
      else if n = k ∧ k ≤ N then
        - ((k : ℝ)*Real.tanh ((k : ℝ)*T)) / boundarySpeed k T
      else (n : ℝ) / boundarySpeed k T := by
  unfold conormalCoefficient
  rw [(hasDerivAt_extension k N n T T).deriv]
  unfold extensionDerivative
  split_ifs <;> simp [Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv] <;> ring

theorem conormalCoefficient_coordinate_low (k N : ℕ) (T : ℝ) (hk : 1 < k)
    (hT : 0 < T) (hroot : (k : ℝ)*Real.tanh T*Real.tanh ((k : ℝ)*T) = 1) :
    conormalCoefficient k N 1 T = -1 := by
  rw [conormalCoefficient_eq]
  simp only [one_ne_zero, ↓reduceIte]
  rw [← boundarySpeed_eq_coth k T hT hroot]
  exact neg_div_self (boundarySpeed_pos k T (by omega)).ne'

theorem conormalCoefficient_coordinate_high (k N : ℕ) (T : ℝ) (hk : 1 < k)
    (hkN : k ≤ N) (hT : 0 < T)
    (hroot : (k : ℝ)*Real.tanh T*Real.tanh ((k : ℝ)*T) = 1) :
    conormalCoefficient k N k T = -1 := by
  rw [conormalCoefficient_eq]
  simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, ↓reduceIte,
    and_self, hkN]
  rw [← boundarySpeed_eq_ktanh k T hT hroot]
  exact neg_div_self (boundarySpeed_pos k T (by omega)).ne'

theorem conormalCoefficient_zero (k N : ℕ) (T : ℝ) :
    conormalCoefficient k N 0 T = 0 := by simp [conormalCoefficient_eq]

theorem conormalCoefficient_decaying (k N n : ℕ) (T : ℝ)
    (h0 : n ≠ 0) (h1 : n ≠ 1) (hother : ¬ (n = k ∧ k ≤ N)) :
    conormalCoefficient k N n T = (n : ℝ) / boundarySpeed k T := by
  simp [conormalCoefficient_eq, h0, h1, hother]

/-- The alternative constant-sector profile in the article. -/
def shiftedConstant (κ T t : ℝ) : ℝ := 1 + κ*(t-T)

theorem shiftedConstant_boundary (κ T : ℝ) : shiftedConstant κ T T = 1 := by
  simp [shiftedConstant]

theorem hasDerivAt_shiftedConstant (κ T t : ℝ) :
    HasDerivAt (shiftedConstant κ T) κ t := by
  unfold shiftedConstant
  simpa only [id_eq, mul_one, zero_add, add_comm] using
    ((((hasDerivAt_id t).sub_const T).const_mul κ).const_add 1)

theorem shiftedConstant_conormal (k : ℕ) (κ T : ℝ) :
    -(boundarySpeed k T)⁻¹ * deriv (shiftedConstant κ T) T =
      -κ / boundarySpeed k T := by
  rw [(hasDerivAt_shiftedConstant κ T T).deriv]
  ring

theorem shiftedConstant_extra_negative (k : ℕ) (T : ℝ) (hk : k ≠ 0) :
    -(boundarySpeed k T)⁻¹ * deriv (shiftedConstant (boundarySpeed k T / 2) T) T =
      -(1/2 : ℝ) := by
  rw [shiftedConstant_conormal]
  field_simp [(boundarySpeed_pos k T hk).ne']

/-- The alternative growing sector; n=2 gives the paper's modification. -/
def growing (n : ℕ) (T t : ℝ) : ℝ := Real.exp ((n : ℝ)*(t-T))

theorem growing_boundary (n : ℕ) (T : ℝ) : growing n T T = 1 := by
  simp [growing]

theorem hasDerivAt_growing (n : ℕ) (T t : ℝ) :
    HasDerivAt (growing n T) ((n : ℝ)*growing n T t) t := by
  unfold growing
  simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using
    (Real.hasDerivAt_exp ((n : ℝ)*(t-T))).comp t
      (((hasDerivAt_id t).sub_const T).const_mul (n : ℝ))

theorem growing_conormal (k n : ℕ) (T : ℝ) :
    -(boundarySpeed k T)⁻¹ * deriv (growing n T) T =
      -(n : ℝ) / boundarySpeed k T := by
  rw [(hasDerivAt_growing n T T).deriv, growing_boundary]
  ring

end SteklovLean.FraserSargentFourierExtensions

/-- info: 'SteklovLean.FraserSargentFourierExtensions.hasDerivAt_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.hasDerivAt_extension

/-- info: 'SteklovLean.FraserSargentFourierExtensions.hasDerivAt_extensionDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.hasDerivAt_extensionDerivative

/-- info: 'SteklovLean.FraserSargentFourierExtensions.extension_mode_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.extension_mode_equation

/-- info: 'SteklovLean.FraserSargentFourierExtensions.extension_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.extension_boundary

/-- info: 'SteklovLean.FraserSargentFourierExtensions.boundarySpeed_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.boundarySpeed_pos

/-- info: 'SteklovLean.FraserSargentFourierExtensions.boundarySpeed_eq_coth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.boundarySpeed_eq_coth

/-- info: 'SteklovLean.FraserSargentFourierExtensions.boundarySpeed_eq_ktanh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.boundarySpeed_eq_ktanh

/-- info: 'SteklovLean.FraserSargentFourierExtensions.conormalCoefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.conormalCoefficient_eq

/-- info: 'SteklovLean.FraserSargentFourierExtensions.conormalCoefficient_coordinate_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.conormalCoefficient_coordinate_low

/-- info: 'SteklovLean.FraserSargentFourierExtensions.conormalCoefficient_coordinate_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.conormalCoefficient_coordinate_high

/-- info: 'SteklovLean.FraserSargentFourierExtensions.conormalCoefficient_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.conormalCoefficient_zero

/-- info: 'SteklovLean.FraserSargentFourierExtensions.conormalCoefficient_decaying' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.conormalCoefficient_decaying

/-- info: 'SteklovLean.FraserSargentFourierExtensions.shiftedConstant_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.shiftedConstant_boundary

/-- info: 'SteklovLean.FraserSargentFourierExtensions.hasDerivAt_shiftedConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.hasDerivAt_shiftedConstant

/-- info: 'SteklovLean.FraserSargentFourierExtensions.shiftedConstant_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.shiftedConstant_conormal

/-- info: 'SteklovLean.FraserSargentFourierExtensions.shiftedConstant_extra_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.shiftedConstant_extra_negative

/-- info: 'SteklovLean.FraserSargentFourierExtensions.growing_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.growing_boundary

/-- info: 'SteklovLean.FraserSargentFourierExtensions.hasDerivAt_growing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.hasDerivAt_growing

/-- info: 'SteklovLean.FraserSargentFourierExtensions.growing_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierExtensions.growing_conormal
