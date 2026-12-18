module

public import SteklovLean.RegularEndPolarFlux

@[expose] public section

/-! # First derivative decay from the original residual data
The source regular end provides value and second derivative bounds. A local
mean value estimate derives the missing first derivative bound.
-/
noncomputable section
open Set Metric
namespace SteklovLean.RegularEndResidualDerivative
open RegularEndGraph RegularEndCompactCore ImmersionCoordinates

private theorem norm_fderiv_le_of_ball_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} {ρ B H : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hf : ∀ y ∈ closedBall x ρ, ContDiffAt ℝ 2 f y)
    (hvalue : ∀ y ∈ closedBall x ρ, ‖f y‖ ≤ B)
    (hsecond : ∀ y ∈ closedBall x ρ, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ H) :
    ‖fderiv ℝ f x‖ ≤ 2 * B / ρ + H * ρ := by
  have hx : x ∈ closedBall x ρ := mem_closedBall_self hρ.le
  have hgrad (y : E) (hy : y ∈ closedBall x ρ) :
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ H * ρ := by
    have h := (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ ((hf z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      hsecond hx hy
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hy) hH)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + ρ • v
  have hdist : ‖y - x‖ = ρ := by simp [y, norm_smul, hv, abs_of_pos hρ]
  have hy : y ∈ closedBall x ρ := by simp [mem_closedBall, dist_eq_norm, hdist]
  have herr := (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz ↦ (hf z hz).differentiableAt (by norm_num)) hgrad hx hy
  have hnorm : ‖fderiv ℝ f x (y - x)‖ ≤ 2 * B + H * ρ * ρ := by
    calc
      _ = ‖(f y - f x) - (f y - f x - fderiv ℝ f x (y - x))‖ := by congr 1; ring
      _ ≤ ‖f y - f x‖ + ‖f y - f x - fderiv ℝ f x (y - x)‖ := norm_sub_le _ _
      _ ≤ (‖f y‖ + ‖f x‖) + H * ρ * ‖y - x‖ :=
        add_le_add (norm_sub_le _ _) herr
      _ ≤ 2 * B + H * ρ * ρ := by rw [hdist]; linarith [hvalue y hy, hvalue x hx]
  have heq : ‖fderiv ℝ f x (y - x)‖ = ρ * ‖fderiv ℝ f x v‖ := by
    simp [y, abs_of_pos hρ]
  rw [heq] at hnorm
  apply (mul_le_mul_iff_right₀ hρ).mp
  have hbound : (2 * B / ρ + H * ρ) * ρ = 2 * B + H * ρ * ρ := by field_simp
  nlinarith [hnorm, hbound]

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The missing first derivative decay follows from the original residual value
and second derivative bounds on the exterior; it is not a new end hypothesis. -/
theorem norm_residual_fderiv (D : ExteriorRegularGraphEnd F)
    {x : WithLp 2 (ℝ × ℝ)} (hx : 2 * D.R < ‖x‖) :
    ‖fderiv ℝ (cartesianRegularResidual D.f D.a D.b D.C) x‖ ≤
      (16 * D.A₀ + 8 * D.A₂) / ‖x‖ ^ 3 := by
  let r := ‖x‖
  let f := cartesianRegularResidual D.f D.a D.b D.C
  have hA₀ := D.hA₀
  have hA₂ := D.hA₂
  have hr : 0 < r := by dsimp [r]; linarith [D.hR]
  have hρ : 0 < r / 2 := by positivity
  have hnorm (y : WithLp 2 (ℝ × ℝ)) (hy : y ∈ closedBall x (r / 2)) : r / 2 ≤ ‖y‖ := by
    have hb : ‖y - x‖ ≤ r / 2 := by simpa [mem_closedBall, dist_eq_norm] using hy
    have ht := norm_sub_norm_le x y
    rw [norm_sub_rev] at ht
    dsimp [r] at *
    linarith
  have hext (y : WithLp 2 (ℝ × ℝ)) (hy : y ∈ closedBall x (r / 2)) : D.R < ‖y‖ := by
    have := hnorm y hy
    dsimp [r] at *
    linarith
  have hf (y : WithLp 2 (ℝ × ℝ)) (hy : y ∈ closedBall x (r / 2)) : ContDiffAt ℝ 2 f y :=
    contDiffAt_cartesianRegularResidual
      (D.hf.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hext y hy)))
      (norm_pos_iff.mp (D.hR.trans (hext y hy)))
  have hvalue (y : WithLp 2 (ℝ × ℝ)) (hy : y ∈ closedBall x (r / 2)) :
      ‖f y‖ ≤ 4 * D.A₀ / r ^ 2 := by
    calc
      _ ≤ D.A₀ / ‖y‖ ^ 2 := D.residual_value ⟨y, hext y hy⟩
      _ ≤ D.A₀ / (r / 2) ^ 2 := by gcongr; exact hnorm y hy
      _ = _ := by field_simp; ring
  have hsecond (y : WithLp 2 (ℝ × ℝ)) (hy : y ∈ closedBall x (r / 2)) :
      ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ 16 * D.A₂ / r ^ 4 := by
    have hlocal : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ D.A₂ / ‖y‖ ^ 4 := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro v hv
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro w hw
      have hb := D.residual_second ⟨y, hext y hy⟩ ![v, w]
      rw [iteratedFDeriv_two_apply] at hb
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hv, hw, mul_one,
        Real.norm_eq_abs] using hb
    calc
      _ ≤ D.A₂ / ‖y‖ ^ 4 := hlocal
      _ ≤ D.A₂ / (r / 2) ^ 4 := by gcongr; exact hnorm y hy
      _ = _ := by field_simp; ring
  have hb := norm_fderiv_le_of_ball_bounds hρ (by positivity : 0 ≤ 4 * D.A₀ / r ^ 2)
    (by positivity : 0 ≤ 16 * D.A₂ / r ^ 4) hf hvalue hsecond
  convert hb using 1
  dsimp only [r]
  field_simp
  ring

/-- A fixed constant derived entirely from the original residual and dipole data. -/
def heightDerivativeConstant (D : ExteriorRegularGraphEnd F) : ℝ :=
  16 * D.A₀ + 8 * D.A₂ + |D.C.1| + |D.C.2|

theorem heightDerivativeConstant_nonneg (D : ExteriorRegularGraphEnd F) :
    0 ≤ heightDerivativeConstant D := by
  dsimp only [heightDerivativeConstant]
  have := D.hA₀
  have := D.hA₂
  positivity

/-- Uniform polar first derivative bounds on the original exterior height, all
derived from its stated value and second derivative residual assumptions. -/
theorem polar_derivative_bounds (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : 2 * D.R < r) (hr : 1 ≤ r) (θ : ℝ) :
    |fderiv ℝ D.f (polarBase r θ) (polarRadial θ) - D.a / r| ≤
        heightDerivativeConstant D / r ^ 2 ∧
      |fderiv ℝ D.f (polarBase r θ) (polarRadial θ)| ≤
        (|D.a| + heightDerivativeConstant D) / r ∧
      |fderiv ℝ D.f (polarBase r θ) (polarAngular r θ)| ≤
        heightDerivativeConstant D / r := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hx : D.R < ‖polarBase r θ‖ := by rw [norm_polarBase r θ hr₀]; linarith [D.hR]
  have hf := D.hf.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
  have hres := contDiffAt_cartesianRegularResidual (a := D.a) (b := D.b) (C := D.C)
    hf (norm_pos_iff.mp (D.hR.trans hx))
  have hb := norm_residual_fderiv D (x := polarBase r θ)
    (by simpa only [norm_polarBase r θ hr₀] using hRr)
  rw [norm_polarBase r θ hr₀] at hb
  have hA : 0 ≤ 16 * D.A₀ + 8 * D.A₂ := by
    have := D.hA₀
    have := D.hA₂
    positivity
  have hrad := abs_radial_deriv_sub_log_le_of_literalCartesianRegularResidual hr hA
    (hf.differentiableAt (by norm_num)).hasFDerivAt
    (hres.differentiableAt (by norm_num)).hasFDerivAt hb
  refine ⟨hrad, ?_, ?_⟩
  · exact abs_radial_deriv_le_of_remainder_div_sq _ D.a r θ (heightDerivativeConstant D)
      hr (heightDerivativeConstant_nonneg D) hrad
  · exact abs_angular_deriv_le_of_literalCartesianRegularResidual hr hA
      (hf.differentiableAt (by norm_num)).hasFDerivAt
      (hres.differentiableAt (by norm_num)).hasFDerivAt hb

end SteklovLean.RegularEndResidualDerivative

/-- info: 'SteklovLean.RegularEndResidualDerivative.norm_residual_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndResidualDerivative.norm_residual_fderiv

/-- info: 'SteklovLean.RegularEndResidualDerivative.heightDerivativeConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndResidualDerivative.heightDerivativeConstant

/-- info: 'SteklovLean.RegularEndResidualDerivative.heightDerivativeConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndResidualDerivative.heightDerivativeConstant_nonneg

/-- info: 'SteklovLean.RegularEndResidualDerivative.polar_derivative_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndResidualDerivative.polar_derivative_bounds
