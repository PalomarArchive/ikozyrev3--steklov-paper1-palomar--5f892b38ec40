module

public import SteklovLean.HorizontalConjugateMetric
public import SteklovLean.RegularEndResidualDerivative

@[expose] public section

/-! # Quantitative error of the actual horizontal conjugate differential

The explicit graph form differs from the second horizontal coordinate form
by a quadratic error in the original height gradient. Original residual bounds
then give O(r^-2) on the whole original end, with an explicit data-dependent
constant and no harmonic expansion or assumed conjugate asymptotics.
-/
noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace Topology
namespace SteklovLean.HorizontalConjugateError
open RegularEndGraph RegularEndHorizontalPeriod RegularEndHorizontalClosedForm
open HorizontalConjugateMetric RegularEndResidualDerivative

private theorem coordinate_bound (i : Fin 2) (a : WithLp 2 (ℝ × ℝ)) :
    |polarCoordinateOrthonormalBasis.repr a i| ≤ ‖a‖ := by
  rw [OrthonormalBasis.repr_apply_apply]
  simpa only [polarCoordinateOrthonormalBasis.norm_eq_one, one_mul] using
    abs_real_inner_le_norm (polarCoordinateOrthonormalBasis i) a

private theorem scalar_bounds (p q : ℝ) :
    |p * q / Real.sqrt (1 + p ^ 2 + q ^ 2)| ≤ p ^ 2 + q ^ 2 ∧
      |(1 + q ^ 2) / Real.sqrt (1 + p ^ 2 + q ^ 2) - 1| ≤ p ^ 2 + 2 * q ^ 2 := by
  let S := Real.sqrt (1 + p ^ 2 + q ^ 2)
  have hS : 1 ≤ S := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + p ^ 2 + q ^ 2 by nlinarith [sq_nonneg p, sq_nonneg q])
    simpa [S] using h
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hsq : S ^ 2 = 1 + p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have herr : S - 1 ≤ p ^ 2 + q ^ 2 := by nlinarith [sq_nonneg (S - 1)]
  have hpq : |p * q| ≤ p ^ 2 + q ^ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (p - q), sq_nonneg (p + q)]
  constructor
  · change |p * q / S| ≤ _
    rw [abs_div, abs_of_pos hSpos]
    exact (div_le_self (abs_nonneg _) hS).trans hpq
  · change |(1 + q ^ 2) / S - 1| ≤ _
    have he : (1 + q ^ 2) / S - 1 = (q ^ 2 - (S - 1)) / S := by field_simp; ring
    rw [he, abs_div, abs_of_pos hSpos]
    calc
      _ ≤ (q ^ 2 + (S - 1)) / S := by
        apply div_le_div_of_nonneg_right _ hSpos.le
        calc
          _ ≤ |q ^ 2| + |S - 1| := abs_sub _ _
          _ = _ := by rw [abs_of_nonneg (sq_nonneg q), abs_of_nonneg (sub_nonneg.mpr hS)]
      _ ≤ q ^ 2 + (S - 1) := div_le_self (by positivity) hS
      _ ≤ p ^ 2 + 2 * q ^ 2 := by linarith

/-- Quadratic operator-norm error for the literal original horizontal form. -/
theorem norm_form_sub_second_le (f : WithLp 2 (ℝ × ℝ) → ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    ‖horizontalConjugateForm f x - secondHorizontal‖ ≤
      3 * ((fderiv ℝ f x (polarCoordinateOrthonormalBasis 0)) ^ 2 +
        (fderiv ℝ f x (polarCoordinateOrthonormalBasis 1)) ^ 2) := by
  let p := fderiv ℝ f x (polarCoordinateOrthonormalBasis 0)
  let q := fderiv ℝ f x (polarCoordinateOrthonormalBasis 1)
  obtain ⟨h0, h1⟩ := scalar_bounds p q
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  have he : (horizontalConjugateForm f x - secondHorizontal) a =
      (p * q / Real.sqrt (1 + p ^ 2 + q ^ 2)) * polarCoordinateOrthonormalBasis.repr a 0 +
        ((1 + q ^ 2) / Real.sqrt (1 + p ^ 2 + q ^ 2) - 1) * polarCoordinateOrthonormalBasis.repr a 1 := by
    rw [sub_apply, horizontalConjugateForm_apply]
    simp [secondHorizontal, p, q]
    ring
  rw [he, Real.norm_eq_abs]
  calc
    _ ≤ |p * q / Real.sqrt (1 + p ^ 2 + q ^ 2)| * |polarCoordinateOrthonormalBasis.repr a 0| +
        |(1 + q ^ 2) / Real.sqrt (1 + p ^ 2 + q ^ 2) - 1| * |polarCoordinateOrthonormalBasis.repr a 1| := by
      have h := abs_add_le
        ((p * q / Real.sqrt (1 + p ^ 2 + q ^ 2)) * polarCoordinateOrthonormalBasis.repr a 0)
        (((1 + q ^ 2) / Real.sqrt (1 + p ^ 2 + q ^ 2) - 1) * polarCoordinateOrthonormalBasis.repr a 1)
      rw [abs_mul, abs_mul] at h
      exact h
    _ ≤ (p ^ 2 + q ^ 2) * ‖a‖ + (p ^ 2 + 2 * q ^ 2) * ‖a‖ := by
      exact add_le_add (mul_le_mul h0 (coordinate_bound 0 a) (abs_nonneg _) (by positivity))
        (mul_le_mul h1 (coordinate_bound 1 a) (abs_nonneg _) (by positivity))
    _ ≤ 3 * (p ^ 2 + q ^ 2) * ‖a‖ := by nlinarith [sq_nonneg p, norm_nonneg a]

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : ImmersionCoordinates.C2Immersion (M := M) I}

/-- A quantitative constant using only the original end's height data. -/
def errorConstant (D : RegularEndCompactCore.ExteriorRegularGraphEnd F) : ℝ :=
  3 * ((|D.a| + heightDerivativeConstant D) ^ 2 + heightDerivativeConstant D ^ 2)

theorem errorConstant_nonneg (D : RegularEndCompactCore.ExteriorRegularGraphEnd F) :
    0 ≤ errorConstant D := by unfold errorConstant; positivity

private theorem polar_norm_form_error (D : RegularEndCompactCore.ExteriorRegularGraphEnd F)
    {r : ℝ} (hfar : 2 * D.R < r) (hr : 1 ≤ r) (θ : ℝ) :
    ‖horizontalConjugateForm D.f (polarBase r θ) - secondHorizontal‖ ≤ errorConstant D / r ^ 2 := by
  let L := fderiv ℝ D.f (polarBase r θ)
  let p := L (polarCoordinateOrthonormalBasis 0)
  let q := L (polarCoordinateOrthonormalBasis 1)
  let fr := L (polarRadial θ)
  let ft := L (polarAngular r θ)
  let C := heightDerivativeConstant D
  let A := |D.a| + C
  have hC : 0 ≤ C := heightDerivativeConstant_nonneg D
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) hC
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hrne := ne_of_gt hrpos
  obtain ⟨_, hrad, hang⟩ := polar_derivative_bounds D hfar hr θ
  have hft : |ft / r| ≤ C / r := by
    rw [abs_div, abs_of_pos hrpos]
    exact (div_le_self (abs_nonneg ft) hr).trans hang
  have hradSq : fr ^ 2 ≤ (A / r) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg fr) hrad 2
    rw [sq_abs] at h
    exact h
  have hangSq : (ft / r) ^ 2 ≤ (C / r) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (ft / r)) hft 2
    rw [sq_abs] at h
    exact h
  have hdet := polarGraphMetricDet_eq_sq_mul_cartesianDet L r θ
  rw [polarGraphMetricDet, graphPullbackMetric_polar_det, graphPullbackMetric_cartesian_det] at hdet
  change r ^ 2 * (1 + fr ^ 2) + ft ^ 2 = r ^ 2 * (1 + p ^ 2 + q ^ 2) at hdet
  have hT : p ^ 2 + q ^ 2 = fr ^ 2 + (ft / r) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hrne)
    calc
      r ^ 2 * (p ^ 2 + q ^ 2) = r ^ 2 * fr ^ 2 + ft ^ 2 := by nlinarith only [hdet]
      _ = r ^ 2 * (fr ^ 2 + (ft / r) ^ 2) := by field_simp
  calc
    _ ≤ 3 * (p ^ 2 + q ^ 2) := norm_form_sub_second_le D.f (polarBase r θ)
    _ = 3 * (fr ^ 2 + (ft / r) ^ 2) := by rw [hT]
    _ ≤ 3 * ((A / r) ^ 2 + (C / r) ^ 2) := by gcongr
    _ = errorConstant D / r ^ 2 := by dsimp only [errorConstant, A, C]; field_simp

/-- The actual conjugate form differs from the second horizontal differential
by O(norm x^-2), uniformly at every point of the original far end. -/
theorem norm_form_error (D : RegularEndCompactCore.ExteriorRegularGraphEnd F)
    {x : WithLp 2 (ℝ × ℝ)} (hfar : 2 * D.R < ‖x‖) (hr : 1 ≤ ‖x‖) :
    ‖horizontalConjugateForm D.f x - secondHorizontal‖ ≤ errorConstant D / ‖x‖ ^ 2 := by
  have hx : polarBase ‖x‖ (PolarCoverGeometry.polarLift x).2 = x :=
    PolarCoverGeometry.polarMap_polarLift x
  have h := polar_norm_form_error D hfar hr (PolarCoverGeometry.polarLift x).2
  rw [hx] at h
  exact h

/-- Every conjugate with the exact original differential inherits the proved
operator-norm decay. The derivative estimate itself is not an input. -/
theorem norm_derivative_error (D : RegularEndCompactCore.ExteriorRegularGraphEnd F)
    {u : WithLp 2 (ℝ × ℝ) → ℝ} {x : WithLp 2 (ℝ × ℝ)}
    (hu : HasFDerivAt u (horizontalConjugateForm D.f x) x)
    (hfar : 2 * D.R < ‖x‖) (hr : 1 ≤ ‖x‖) :
    ‖fderiv ℝ u x - secondHorizontal‖ ≤ errorConstant D / ‖x‖ ^ 2 := by
  rw [hu.fderiv]
  exact norm_form_error D hfar hr

end SteklovLean.HorizontalConjugateError

/-- info: 'SteklovLean.HorizontalConjugateError.norm_form_sub_second_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateError.norm_form_sub_second_le

/-- info: 'SteklovLean.HorizontalConjugateError.errorConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateError.errorConstant

/-- info: 'SteklovLean.HorizontalConjugateError.errorConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateError.errorConstant_nonneg

/-- info: 'SteklovLean.HorizontalConjugateError.norm_form_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateError.norm_form_error

/-- info: 'SteklovLean.HorizontalConjugateError.norm_derivative_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateError.norm_derivative_error
