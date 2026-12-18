module

public import SteklovLean.HorizontalConjugateMetric

@[expose] public section

/-! # The actual Euclidean error of the horizontal coordinate pair

The coordinate map differs from the identity by the scalar conjugate error
in the unit second-axis direction. This transfers actual value and derivative
bounds to the Euclidean map used for global inverse construction.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace SteklovLean.HorizontalCoordinateError
open RegularEndGraph RegularEndHorizontalPeriod HorizontalConjugateMetric

private theorem first_apply (x : WithLp 2 (ℝ × ℝ)) : firstHorizontal x = x.fst := by
  change polarCoordinateOrthonormalBasis.toBasis.repr x 0 = x.fst
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    polarCoordinateOrthonormalBasis_zero]
  simp [WithLp.prod_inner_apply]

private theorem second_apply (x : WithLp 2 (ℝ × ℝ)) : secondHorizontal x = x.snd := by
  change polarCoordinateOrthonormalBasis.toBasis.repr x 1 = x.snd
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    polarCoordinateOrthonormalBasis_one]
  simp [WithLp.prod_inner_apply]

/-- The error is exactly the scalar error in the original unit second direction. -/
theorem coordinate_error_eq (u : WithLp 2 (ℝ × ℝ) → ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    coordinateMap u x - x = (u x - secondHorizontal x) • polarCoordinateOrthonormalBasis 1 := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
  simp only [map_sub, map_smul, coordinateMap, ContinuousLinearEquiv.apply_symm_apply,
    first_apply, second_apply, polarCoordinateOrthonormalBasis_one]
  ext <;> simp

/-- Value error in the actual Euclidean plane is exactly the scalar error. -/
theorem norm_coordinate_error (u : WithLp 2 (ℝ × ℝ) → ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    ‖coordinateMap u x - x‖ = |u x - secondHorizontal x| := by
  rw [coordinate_error_eq, norm_smul, polarCoordinateOrthonormalBasis.norm_eq_one,
    mul_one, Real.norm_eq_abs]

/-- The ordinary derivative of the Euclidean error is the actual scalar error
differential in the original unit second direction. -/
theorem hasFDerivAt_coordinate_error {u : WithLp 2 (ℝ × ℝ) → ℝ}
    {x : WithLp 2 (ℝ × ℝ)} {L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ} (hu : HasFDerivAt u L x) :
    HasFDerivAt (fun y ↦ coordinateMap u y - y)
      ((L - secondHorizontal).smulRight (polarCoordinateOrthonormalBasis 1)) x := by
  have h := (hu.sub secondHorizontal.hasFDerivAt).smul_const (polarCoordinateOrthonormalBasis 1)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (coordinate_error_eq u))

/-- The Euclidean error derivative inherits the scalar operator-norm bound. -/
theorem norm_fderiv_coordinate_error {u : WithLp 2 (ℝ × ℝ) → ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (hu : DifferentiableAt ℝ u x) :
    ‖fderiv ℝ (fun y ↦ coordinateMap u y - y) x‖ ≤ ‖fderiv ℝ u x - secondHorizontal‖ := by
  rw [(hasFDerivAt_coordinate_error hu.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul,
    polarCoordinateOrthonormalBasis.norm_eq_one, mul_one]
  exact (fderiv ℝ u x - secondHorizontal).le_opNorm a

end SteklovLean.HorizontalCoordinateError

/-- info: 'SteklovLean.HorizontalCoordinateError.coordinate_error_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalCoordinateError.coordinate_error_eq

/-- info: 'SteklovLean.HorizontalCoordinateError.norm_coordinate_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalCoordinateError.norm_coordinate_error

/-- info: 'SteklovLean.HorizontalCoordinateError.hasFDerivAt_coordinate_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalCoordinateError.hasFDerivAt_coordinate_error

/-- info: 'SteklovLean.HorizontalCoordinateError.norm_fderiv_coordinate_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalCoordinateError.norm_fderiv_coordinate_error
