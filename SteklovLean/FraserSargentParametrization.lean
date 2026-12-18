module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw

@[expose] public section

/-! # Literal Fraser–Sargent parametrization and its conformal metric

The scale s equals 1/r_{k,l} in the article. No immersion, conformality or
metric formula is supplied as a field.
-/
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace ContDiff
namespace SteklovLean.FraserSargentParametrization

abbrev Ambient := EuclideanSpace ℝ (Fin 4)

def coordinates (k l s t θ : ℝ) : Fin 4 → ℝ :=
  ![s * k * Real.sinh (l * t) * Real.cos (l * θ),
    s * k * Real.sinh (l * t) * Real.sin (l * θ),
    s * l * Real.cosh (k * t) * Real.cos (k * θ),
    s * l * Real.cosh (k * t) * Real.sin (k * θ)]

def timeCoordinates (k l s t θ : ℝ) : Fin 4 → ℝ :=
  ![s * k * l * Real.cosh (l * t) * Real.cos (l * θ),
    s * k * l * Real.cosh (l * t) * Real.sin (l * θ),
    s * l * k * Real.sinh (k * t) * Real.cos (k * θ),
    s * l * k * Real.sinh (k * t) * Real.sin (k * θ)]

def angleCoordinates (k l s t θ : ℝ) : Fin 4 → ℝ :=
  ![-s * k * l * Real.sinh (l * t) * Real.sin (l * θ),
    s * k * l * Real.sinh (l * t) * Real.cos (l * θ),
    -s * l * k * Real.cosh (k * t) * Real.sin (k * θ),
    s * l * k * Real.cosh (k * t) * Real.cos (k * θ)]

def position (k l s t θ : ℝ) : Ambient := WithLp.toLp 2 (coordinates k l s t θ)
def timeVector (k l s t θ : ℝ) : Ambient := WithLp.toLp 2 (timeCoordinates k l s t θ)
def angleVector (k l s t θ : ℝ) : Ambient := WithLp.toLp 2 (angleCoordinates k l s t θ)
def metricFactor (k l s t : ℝ) : ℝ :=
  (s * k * l)^2 * (Real.cosh (l * t)^2 + Real.sinh (k * t)^2)

theorem hasDerivAt_timeCoordinates (k l s t θ : ℝ) :
    HasDerivAt (fun u ↦ coordinates k l s u θ) (timeCoordinates k l s t θ) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert ((((Real.hasDerivAt_sinh (l*t)).comp t
      ((hasDerivAt_id t).const_mul l)).const_mul (s*k)).mul_const (Real.cos (l*θ))) using 1 <;>
      first | rfl | simp [timeCoordinates, mul_assoc, mul_comm, mul_left_comm]
  · convert ((((Real.hasDerivAt_sinh (l*t)).comp t
      ((hasDerivAt_id t).const_mul l)).const_mul (s*k)).mul_const (Real.sin (l*θ))) using 1 <;>
      first | rfl | simp [timeCoordinates, mul_assoc, mul_comm, mul_left_comm]
  · convert ((((Real.hasDerivAt_cosh (k*t)).comp t
      ((hasDerivAt_id t).const_mul k)).const_mul (s*l)).mul_const (Real.cos (k*θ))) using 1 <;>
      first | rfl | simp [timeCoordinates, mul_assoc, mul_comm, mul_left_comm]
  · convert ((((Real.hasDerivAt_cosh (k*t)).comp t
      ((hasDerivAt_id t).const_mul k)).const_mul (s*l)).mul_const (Real.sin (k*θ))) using 1 <;>
      first | rfl | simp [timeCoordinates, mul_assoc, mul_comm, mul_left_comm]

theorem hasDerivAt_angleCoordinates (k l s t θ : ℝ) :
    HasDerivAt (fun u ↦ coordinates k l s t u) (angleCoordinates k l s t θ) θ := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (((Real.hasDerivAt_cos (l*θ)).comp θ
      ((hasDerivAt_id θ).const_mul l)).const_mul (s*k*Real.sinh (l*t))) using 1 <;>
      first | rfl | simp [angleCoordinates, mul_assoc, mul_comm, mul_left_comm]
  · convert (((Real.hasDerivAt_sin (l*θ)).comp θ
      ((hasDerivAt_id θ).const_mul l)).const_mul (s*k*Real.sinh (l*t))) using 1 <;>
      first | rfl | simp [angleCoordinates, mul_assoc, mul_comm, mul_left_comm]
  · convert (((Real.hasDerivAt_cos (k*θ)).comp θ
      ((hasDerivAt_id θ).const_mul k)).const_mul (s*l*Real.cosh (k*t))) using 1 <;>
      first | rfl | simp [angleCoordinates, mul_assoc, mul_comm, mul_left_comm]
  · convert (((Real.hasDerivAt_sin (k*θ)).comp θ
      ((hasDerivAt_id θ).const_mul k)).const_mul (s*l*Real.cosh (k*t))) using 1 <;>
      first | rfl | simp [angleCoordinates, mul_assoc, mul_comm, mul_left_comm]

theorem hasDerivAt_position_time (k l s t θ : ℝ) :
    HasDerivAt (fun u ↦ position k l s u θ) (timeVector k l s t θ) t :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_timeCoordinates k l s t θ)

theorem hasDerivAt_position_angle (k l s t θ : ℝ) :
    HasDerivAt (fun u ↦ position k l s t u) (angleVector k l s t θ) θ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    θ (hasDerivAt_angleCoordinates k l s t θ)

theorem time_angle_orthogonal (k l s t θ : ℝ) :
    inner ℝ (timeVector k l s t θ) (angleVector k l s t θ) = 0 := by
  simp [PiLp.inner_apply, timeVector, angleVector, timeCoordinates, angleCoordinates,
    Fin.sum_univ_four]
  ring

theorem time_squared_norm (k l s t θ : ℝ) :
    inner ℝ (timeVector k l s t θ) (timeVector k l s t θ) = metricFactor k l s t := by
  simp only [PiLp.inner_apply, timeVector, timeCoordinates,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  calc
    _ = (s*k*l)^2 * (Real.cosh (l*t)^2 *
        (Real.sin (l*θ)^2 + Real.cos (l*θ)^2) +
        Real.sinh (k*t)^2 * (Real.sin (k*θ)^2 + Real.cos (k*θ)^2)) := by ring
    _ = metricFactor k l s t := by
      rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq]
      simp [metricFactor]

theorem angle_squared_norm (k l s t θ : ℝ) :
    inner ℝ (angleVector k l s t θ) (angleVector k l s t θ) = metricFactor k l s t := by
  simp only [PiLp.inner_apply, angleVector, angleCoordinates,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  calc
    _ = (s*k*l)^2 * (Real.sinh (l*t)^2 *
        (Real.sin (l*θ)^2 + Real.cos (l*θ)^2) +
        Real.cosh (k*t)^2 * (Real.sin (k*θ)^2 + Real.cos (k*θ)^2)) := by ring
    _ = (s*k*l)^2 * (Real.sinh (l*t)^2 + Real.cosh (k*t)^2) := by
      rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq]; ring
    _ = metricFactor k l s t := by
      unfold metricFactor
      congr 1
      nlinarith [Real.cosh_sq_sub_sinh_sq (l*t), Real.cosh_sq_sub_sinh_sq (k*t)]

/-- The computed conformal factor is strictly positive at every parameter. -/
theorem metricFactor_pos (k l s t : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    0 < metricFactor k l s t := by
  unfold metricFactor
  apply mul_pos
  · exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hs hk) hl)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.cosh_pos _)) (sq_nonneg _)

/-- The actual pullback metric on arbitrary tangent combinations. -/
theorem inner_tangentCombination (k l s t θ : ℝ) (u v : ℝ × ℝ) :
    inner ℝ (u.1 • timeVector k l s t θ + u.2 • angleVector k l s t θ)
      (v.1 • timeVector k l s t θ + v.2 • angleVector k l s t θ) =
      metricFactor k l s t * (u.1 * v.1 + u.2 * v.2) := by
  have hcross : inner ℝ (angleVector k l s t θ) (timeVector k l s t θ) = 0 := by
    rw [real_inner_comm, time_angle_orthogonal]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    time_angle_orthogonal, hcross, time_squared_norm, angle_squared_norm]
  ring

/-- No tangent direction is lost when the scale and frequencies are nonzero. -/
theorem tangentCombination_injective (k l s t θ : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    Function.Injective (fun u : ℝ × ℝ ↦
      u.1 • timeVector k l s t θ + u.2 • angleVector k l s t θ) := by
  intro u v huv
  have hpos := metricFactor_pos k l s t hk hl hs
  have hfirst := congrArg (fun w ↦ inner ℝ w (timeVector k l s t θ)) huv
  have hsecond := congrArg (fun w ↦ inner ℝ w (angleVector k l s t θ)) huv
  have hcross : inner ℝ (angleVector k l s t θ) (timeVector k l s t θ) = 0 := by
    rw [real_inner_comm, time_angle_orthogonal]
  simp only [inner_add_left, real_inner_smul_left, time_squared_norm,
    angle_squared_norm, time_angle_orthogonal, hcross, mul_zero, add_zero, zero_add]
    at hfirst hsecond
  exact Prod.ext (by nlinarith) (by nlinarith)

def secondTimeCoordinates (k l s t θ : ℝ) : Fin 4 → ℝ :=
  ![s*k*l^2*Real.sinh (l*t)*Real.cos (l*θ),
    s*k*l^2*Real.sinh (l*t)*Real.sin (l*θ),
    s*l*k^2*Real.cosh (k*t)*Real.cos (k*θ),
    s*l*k^2*Real.cosh (k*t)*Real.sin (k*θ)]

theorem hasDerivAt_timeCoordinates_second (k l s t θ : ℝ) :
    HasDerivAt (fun u ↦ timeCoordinates k l s u θ) (secondTimeCoordinates k l s t θ) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert ((((Real.hasDerivAt_cosh (l*t)).comp t
      ((hasDerivAt_id t).const_mul l)).const_mul (s*k*l)).mul_const (Real.cos (l*θ))) using 1 <;>
      first | rfl | simp [secondTimeCoordinates, pow_two, mul_assoc, mul_comm, mul_left_comm]
  · convert ((((Real.hasDerivAt_cosh (l*t)).comp t
      ((hasDerivAt_id t).const_mul l)).const_mul (s*k*l)).mul_const (Real.sin (l*θ))) using 1 <;>
      first | rfl | simp [secondTimeCoordinates, pow_two, mul_assoc, mul_comm, mul_left_comm]
  · convert ((((Real.hasDerivAt_sinh (k*t)).comp t
      ((hasDerivAt_id t).const_mul k)).const_mul (s*l*k)).mul_const (Real.cos (k*θ))) using 1 <;>
      first | rfl | simp [secondTimeCoordinates, pow_two, mul_assoc, mul_comm, mul_left_comm]
  · convert ((((Real.hasDerivAt_sinh (k*t)).comp t
      ((hasDerivAt_id t).const_mul k)).const_mul (s*l*k)).mul_const (Real.sin (k*θ))) using 1 <;>
      first | rfl | simp [secondTimeCoordinates, pow_two, mul_assoc, mul_comm, mul_left_comm]

theorem hasDerivAt_angleCoordinates_second (k l s t θ : ℝ) :
    HasDerivAt (fun u ↦ angleCoordinates k l s t u) (-secondTimeCoordinates k l s t θ) θ := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (((Real.hasDerivAt_sin (l*θ)).comp θ
      ((hasDerivAt_id θ).const_mul l)).const_mul (-s*k*l*Real.sinh (l*t))) using 1 <;>
      first | rfl | simp [secondTimeCoordinates, pow_two, mul_assoc, mul_comm, mul_left_comm]
  · convert (((Real.hasDerivAt_cos (l*θ)).comp θ
      ((hasDerivAt_id θ).const_mul l)).const_mul (s*k*l*Real.sinh (l*t))) using 1 <;>
      first | rfl | simp [secondTimeCoordinates, pow_two, mul_assoc, mul_comm, mul_left_comm]
  · convert (((Real.hasDerivAt_sin (k*θ)).comp θ
      ((hasDerivAt_id θ).const_mul k)).const_mul (-s*l*k*Real.cosh (k*t))) using 1 <;>
      first | rfl | simp [secondTimeCoordinates, pow_two, mul_assoc, mul_comm, mul_left_comm]
  · convert (((Real.hasDerivAt_cos (k*θ)).comp θ
      ((hasDerivAt_id θ).const_mul k)).const_mul (s*l*k*Real.cosh (k*t))) using 1 <;>
      first | rfl | simp [secondTimeCoordinates, pow_two, mul_assoc, mul_comm, mul_left_comm]

/-- The literal vector of four coordinates has zero flat conformal Laplacian. -/
theorem flatLaplace_coordinates_eq_zero (k l s t θ : ℝ) :
    deriv (fun u ↦ deriv (fun v ↦ coordinates k l s v θ) u) t +
      deriv (fun u ↦ deriv (fun v ↦ coordinates k l s t v) u) θ = 0 := by
  simp_rw [(hasDerivAt_timeCoordinates k l s _ θ).deriv,
    (hasDerivAt_angleCoordinates k l s t _).deriv]
  rw [(hasDerivAt_timeCoordinates_second k l s t θ).deriv,
    (hasDerivAt_angleCoordinates_second k l s t θ).deriv]
  exact add_neg_cancel _

/-- The ambient radius is also computed from the literal four coordinates. -/
theorem position_squared_norm (k l s t θ : ℝ) :
    inner ℝ (position k l s t θ) (position k l s t θ) =
      s^2 * (k^2 * Real.sinh (l*t)^2 + l^2 * Real.cosh (k*t)^2) := by
  simp only [PiLp.inner_apply, position, coordinates, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  calc
    _ = s^2 * (k^2 * Real.sinh (l*t)^2 * (Real.sin (l*θ)^2 + Real.cos (l*θ)^2) +
        l^2 * Real.cosh (k*t)^2 * (Real.sin (k*θ)^2 + Real.cos (k*θ)^2)) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq]; ring

def boundaryScale (k l T : ℝ) : ℝ :=
  (Real.sqrt (k^2 * Real.sinh (l*T)^2 + l^2 * Real.cosh (k*T)^2))⁻¹

theorem boundaryScale_pos (k l T : ℝ) (hl : l ≠ 0) : 0 < boundaryScale k l T := by
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_pos (sq_pos_of_ne_zero hl) (sq_pos_of_pos (Real.cosh_pos _)))

/-- The article's normalization places the boundary on the unit sphere. -/
theorem boundary_position_norm_eq_one (k l T θ : ℝ) (hl : l ≠ 0) :
    ‖position k l (boundaryScale k l T) T θ‖ = 1 := by
  have hD : 0 < k^2 * Real.sinh (l*T)^2 + l^2 * Real.cosh (k*T)^2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_pos (sq_pos_of_ne_zero hl) (sq_pos_of_pos (Real.cosh_pos _)))
  have hinner := position_squared_norm k l (boundaryScale k l T) T θ
  have hsq : ‖position k l (boundaryScale k l T) T θ‖^2 = 1 := by
    rw [real_inner_self_eq_norm_sq] at hinner
    rw [hinner]
    unfold boundaryScale
    rw [inv_pow, Real.sq_sqrt hD.le]
    exact inv_mul_cancel₀ hD.ne'
  nlinarith [norm_nonneg (position k l (boundaryScale k l T) T θ)]

/-- The scale-independent orthogonality equation implies radial tangency
at the boundary; existence of its root is a separate obligation. -/
theorem timeVector_parallel_of_boundary_equation (k l s T θ : ℝ)
    (hl : 0 < l) (hT : 0 < T)
    (hroot : k * Real.tanh (l*T) * Real.tanh (k*T) = l) :
    timeVector k l s T θ = (l * Real.cosh (l*T) / Real.sinh (l*T)) • position k l s T θ := by
  have hsinh : Real.sinh (l*T) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hl hT)).ne'
  have hcross : k * Real.sinh (l*T) * Real.sinh (k*T) =
      l * Real.cosh (l*T) * Real.cosh (k*T) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh] at hroot
    field_simp [(Real.cosh_pos (l*T)).ne', (Real.cosh_pos (k*T)).ne'] at hroot
    nlinarith [hroot]
  have hfirst : l * Real.cosh (l*T) =
      (l * Real.cosh (l*T) / Real.sinh (l*T)) * Real.sinh (l*T) := by
    field_simp
  have hsecond : k * Real.sinh (k*T) =
      (l * Real.cosh (l*T) / Real.sinh (l*T)) * Real.cosh (k*T) := by
    field_simp
    simpa [mul_assoc, mul_comm, mul_left_comm] using hcross
  ext i
  change timeCoordinates k l s T θ i =
    (l * Real.cosh (l*T) / Real.sinh (l*T)) * coordinates k l s T θ i
  fin_cases i <;> norm_num [timeCoordinates, coordinates]
  · linear_combination (s*k*Real.cos (l*θ))*hfirst
  · linear_combination (s*k*Real.sin (l*θ))*hfirst
  · linear_combination (s*l*Real.cos (k*θ))*hsecond
  · linear_combination (s*l*Real.sin (k*θ))*hsecond

/-- Exact exponential readings of the low and high coordinate pairs. -/
theorem coordinates_exponential (k l s t θ : ℝ) :
    coordinates k l s t θ =
      ![s*k/2 * (Real.exp (l*t) - Real.exp (-l*t)) * Real.cos (l*θ),
        s*k/2 * (Real.exp (l*t) - Real.exp (-l*t)) * Real.sin (l*θ),
        s*l/2 * (Real.exp (k*t) + Real.exp (-k*t)) * Real.cos (k*θ),
        s*l/2 * (Real.exp (k*t) + Real.exp (-k*t)) * Real.sin (k*θ)] := by
  ext i
  fin_cases i <;> norm_num [coordinates, Real.sinh_eq, Real.cosh_eq] <;> ring_nf <;> simp

private theorem cosh_squared_exponential (x : ℝ) :
    Real.cosh x^2 = (Real.exp (2*x) + 2 + Real.exp (-2*x))/4 := by
  have hp : Real.exp x^2 = Real.exp (2*x) := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hm : Real.exp (-x)^2 = Real.exp (-2*x) := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hx : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.cosh_eq]
  nlinarith [hp, hm, hx]

private theorem sinh_squared_exponential (x : ℝ) :
    Real.sinh x^2 = (Real.exp (2*x) - 2 + Real.exp (-2*x))/4 := by
  have hp : Real.exp x^2 = Real.exp (2*x) := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hm : Real.exp (-x)^2 = Real.exp (-2*x) := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hx : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.sinh_eq]
  nlinarith [hp, hm, hx]

def metricRelativeError (k l t : ℝ) : ℝ :=
  Real.exp (-2*(k-l)*t) + Real.exp (-2*(k+l)*t) + Real.exp (-4*k*t)

/-- Exact metric expansion with its genuine relative error. -/
theorem metricFactor_exponential (k l s t : ℝ) :
    metricFactor k l s t = (s*k*l)^2/4 * Real.exp (2*k*t) * (1 + metricRelativeError k l t) := by
  have h1 : Real.exp (2*k*t) * Real.exp (-2*(k-l)*t) = Real.exp (2*(l*t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (2*k*t) * Real.exp (-2*(k+l)*t) = Real.exp (-2*(l*t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (2*k*t) * Real.exp (-4*k*t) = Real.exp (-2*(k*t)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold metricFactor metricRelativeError
  rw [cosh_squared_exponential, sinh_squared_exponential]
  have h0 : Real.exp (2*(k*t)) = Real.exp (2*k*t) := by congr 1; ring
  rw [h0, ← h1, ← h2, ← h3]
  ring

/-- A uniform angular-independent relative metric bound on the whole tail. -/
theorem metricRelativeError_bound (k l t : ℝ) (hkl : l < k) (hl : 0 ≤ l) (ht : 0 ≤ t) :
    |metricRelativeError k l t| ≤ 3 * Real.exp (-2*(k-l)*t) := by
  have h2 : Real.exp (-2*(k+l)*t) ≤ Real.exp (-2*(k-l)*t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : Real.exp (-4*k*t) ≤ Real.exp (-2*(k-l)*t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hpos : 0 ≤ metricRelativeError k l t := by unfold metricRelativeError; positivity
  rw [abs_of_nonneg hpos]
  unfold metricRelativeError
  linarith

/-- The literal parametrization is smooth on its real cylinder cover. -/
theorem position_contDiff (k l s : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ position k l s q.1 q.2) := by
  have hc : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ coordinates k l s q.1 q.2) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> norm_num [coordinates] <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff.comp hc

/-- The outward unit conormal on the normalized exterior boundary points
radially inward, with the article's exact sign. -/
theorem normalized_conormal_eq_neg_position (k l T θ : ℝ)
    (hl : 0 < l) (hT : 0 < T)
    (hroot : k * Real.tanh (l*T) * Real.tanh (k*T) = l) :
    (-(Real.sqrt (metricFactor k l (boundaryScale k l T) T))⁻¹) •
        timeVector k l (boundaryScale k l T) T θ =
      -position k l (boundaryScale k l T) T θ := by
  let a := l * Real.cosh (l*T) / Real.sinh (l*T)
  have ha : 0 < a := div_pos (mul_pos hl (Real.cosh_pos _))
    (Real.sinh_pos_iff.mpr (mul_pos hl hT))
  have hp := timeVector_parallel_of_boundary_equation k l (boundaryScale k l T) T θ hl hT hroot
  change timeVector k l (boundaryScale k l T) T θ = a •
    position k l (boundaryScale k l T) T θ at hp
  have hm := time_squared_norm k l (boundaryScale k l T) T θ
  rw [hp, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    boundary_position_norm_eq_one k l T θ hl.ne'] at hm
  have hm' : metricFactor k l (boundaryScale k l T) T = a^2 := by nlinarith [hm]
  have hmu : Real.sqrt (metricFactor k l (boundaryScale k l T) T) = a := by
    rw [hm', Real.sqrt_sq_eq_abs, abs_of_pos ha]
  rw [hmu, hp, smul_smul]
  simp [ha.ne']

end SteklovLean.FraserSargentParametrization

/-- info: 'SteklovLean.FraserSargentParametrization.hasDerivAt_position_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.hasDerivAt_position_time

/-- info: 'SteklovLean.FraserSargentParametrization.hasDerivAt_position_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.hasDerivAt_position_angle

/-- info: 'SteklovLean.FraserSargentParametrization.time_angle_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.time_angle_orthogonal

/-- info: 'SteklovLean.FraserSargentParametrization.time_squared_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.time_squared_norm

/-- info: 'SteklovLean.FraserSargentParametrization.angle_squared_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.angle_squared_norm

/-- info: 'SteklovLean.FraserSargentParametrization.metricFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.metricFactor_pos

/-- info: 'SteklovLean.FraserSargentParametrization.inner_tangentCombination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.inner_tangentCombination

/-- info: 'SteklovLean.FraserSargentParametrization.tangentCombination_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.tangentCombination_injective

/-- info: 'SteklovLean.FraserSargentParametrization.flatLaplace_coordinates_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.flatLaplace_coordinates_eq_zero

/-- info: 'SteklovLean.FraserSargentParametrization.boundary_position_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.boundary_position_norm_eq_one

/-- info: 'SteklovLean.FraserSargentParametrization.timeVector_parallel_of_boundary_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.timeVector_parallel_of_boundary_equation

/-- info: 'SteklovLean.FraserSargentParametrization.coordinates_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.coordinates_exponential

/-- info: 'SteklovLean.FraserSargentParametrization.metricFactor_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.metricFactor_exponential

/-- info: 'SteklovLean.FraserSargentParametrization.metricRelativeError_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.metricRelativeError_bound

/-- info: 'SteklovLean.FraserSargentParametrization.position_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.position_contDiff

/-- info: 'SteklovLean.FraserSargentParametrization.normalized_conormal_eq_neg_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentParametrization.normalized_conormal_eq_neg_position
