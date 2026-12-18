module

public import SteklovLean.RegularEndConformalEmbedding

@[expose] public section

/-! # Bounds for the original conformal metric factor

The squared Cartesian height gradient is bounded using the original residual
estimates. On the constructed far tail this yields explicit two-sided bounds
for the actual conformal factor, without a prescribed metric asymptotic.
-/
noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace Topology
namespace SteklovLean.RegularEndConformalFactor
open RegularEndGraph RegularEndHorizontalPeriod RegularEndHorizontalClosedForm
open HorizontalConjugateMetric HorizontalConjugateError RegularEndResidualDerivative
open RegularEndConformalEmbedding

/-- The actual coordinate conformal factor is at most one. -/
theorem metricFactor_le_one (f : WithLp 2 (ℝ × ℝ) → ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    metricFactor f x ≤ 1 := by
  unfold metricFactor
  apply (div_le_one (by positivity)).mpr
  nlinarith [sq_nonneg (fderiv ℝ f x (polarCoordinateOrthonormalBasis 0))]

/-- The factor has the regularity supplied by the original C2 height. -/
theorem contDiffOn_metricFactor {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {U : Set (WithLp 2 (ℝ × ℝ))} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (metricFactor f) U := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have h0 := hd.clm_apply (contDiffOn_const (c := polarCoordinateOrthonormalBasis 0))
  have h1 := hd.clm_apply (contDiffOn_const (c := polarCoordinateOrthonormalBasis 1))
  exact (contDiffOn_const.add (h1.pow 2)).div
    ((contDiffOn_const.add (h0.pow 2)).add (h1.pow 2)) (fun _ _ ↦ by positivity)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : ImmersionCoordinates.C2Immersion (M := M) I}

private theorem polar_gradient_bound (D : RegularEndCompactCore.ExteriorRegularGraphEnd F)
    {r : ℝ} (hfar : 2 * D.R < r) (hr : 1 ≤ r) (θ : ℝ) :
    (fderiv ℝ D.f (polarBase r θ) (polarCoordinateOrthonormalBasis 0)) ^ 2 +
      (fderiv ℝ D.f (polarBase r θ) (polarCoordinateOrthonormalBasis 1)) ^ 2 ≤
      ((|D.a| + heightDerivativeConstant D) ^ 2 + heightDerivativeConstant D ^ 2) / r ^ 2 := by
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
    _ = fr ^ 2 + (ft / r) ^ 2 := hT
    _ ≤ (A / r) ^ 2 + (C / r) ^ 2 := add_le_add hradSq hangSq
    _ = _ := by dsimp only [A, C]; field_simp

/-- Original radial and angular height estimates control the true Cartesian gradient. -/
theorem gradient_sq_bound (D : RegularEndCompactCore.ExteriorRegularGraphEnd F)
    {x : WithLp 2 (ℝ × ℝ)} (hfar : 2 * D.R < ‖x‖) (hr : 1 ≤ ‖x‖) :
    (fderiv ℝ D.f x (polarCoordinateOrthonormalBasis 0)) ^ 2 +
      (fderiv ℝ D.f x (polarCoordinateOrthonormalBasis 1)) ^ 2 ≤
      ((|D.a| + heightDerivativeConstant D) ^ 2 + heightDerivativeConstant D ^ 2) / ‖x‖ ^ 2 := by
  have hx : polarBase ‖x‖ (PolarCoverGeometry.polarLift x).2 = x :=
    PolarCoverGeometry.polarMap_polarLift x
  have h := polar_gradient_bound D hfar hr (PolarCoverGeometry.polarLift x).2
  rw [hx] at h
  exact h

/-- Uniform two-sided bounds hold on the already constructed original far tail. -/
theorem metricFactor_bounds (D : RegularEndCompactCore.ExteriorRegularGraphEnd F)
    {x : WithLp 2 (ℝ × ℝ)} (hx : derivativeRadius D < ‖x‖) :
    1 / 2 ≤ metricFactor D.f x ∧ metricFactor D.f x ≤ 1 := by
  have hr1 : 1 < ‖x‖ := (le_max_right (2 * D.R) 1).trans_lt ((le_max_left _ _).trans_lt hx)
  have hfar : 2 * D.R < ‖x‖ := (le_max_left (2 * D.R) 1).trans_lt ((le_max_left _ _).trans_lt hx)
  have hrC : 2 * errorConstant D + 2 < ‖x‖ := (le_max_right _ _).trans_lt hx
  have hsq := gradient_sq_bound D hfar hr1.le
  have hC := errorConstant_nonneg D
  have hgrad : (fderiv ℝ D.f x (polarCoordinateOrthonormalBasis 0)) ^ 2 +
      (fderiv ℝ D.f x (polarCoordinateOrthonormalBasis 1)) ^ 2 ≤ 1 := by
    apply hsq.trans
    apply (div_le_one (sq_pos_of_pos (zero_lt_one.trans hr1))).mpr
    unfold errorConstant at hrC hC
    nlinarith [sq_nonneg (‖x‖ - 1)]
  refine ⟨?_, metricFactor_le_one D.f x⟩
  unfold metricFactor
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (fderiv ℝ D.f x (polarCoordinateOrthonormalBasis 1))]

end SteklovLean.RegularEndConformalFactor

/-- info: 'SteklovLean.RegularEndConformalFactor.metricFactor_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConformalFactor.metricFactor_le_one

/-- info: 'SteklovLean.RegularEndConformalFactor.contDiffOn_metricFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConformalFactor.contDiffOn_metricFactor

/-- info: 'SteklovLean.RegularEndConformalFactor.gradient_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConformalFactor.gradient_sq_bound

/-- info: 'SteklovLean.RegularEndConformalFactor.metricFactor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConformalFactor.metricFactor_bounds
