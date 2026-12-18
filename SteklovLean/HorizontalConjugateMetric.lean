module

public import SteklovLean.RegularEndHorizontalConjugate
public import SteklovLean.PlanarLocalInverse

@[expose] public section

/-! # The exact graph metric of the constructed horizontal coordinate pair

The coordinate pair takes values in the actual Euclidean WithLp plane.
Its ordinary differential pulls the Euclidean metric back to a positive
multiple of the original graph metric. All coefficients are the true first
derivatives of the exterior height, and the signed Jacobian is positive.
-/
noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace BigOperators
namespace SteklovLean.HorizontalConjugateMetric
open RegularEndGraph RegularEndHorizontalPeriod RegularEndHorizontalClosedForm

/-- The original second horizontal Cartesian coordinate functional. -/
def secondHorizontal : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  (polarCoordinateOrthonormalBasis.toBasis.coord 1).toContinuousLinearMap

/-- The first horizontal coordinate paired with its conjugate, in the Euclidean plane. -/
def coordinateMap (u : WithLp 2 (ℝ × ℝ) → ℝ) (x : WithLp 2 (ℝ × ℝ)) : WithLp 2 (ℝ × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (firstHorizontal x, u x)

/-- The explicit positive factor comparing the Euclidean coordinate metric
with the original graph metric. -/
def metricFactor (f : WithLp 2 (ℝ × ℝ) → ℝ) (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  (1 + (fderiv ℝ f x (polarCoordinateOrthonormalBasis 1)) ^ 2) /
    (1 + (fderiv ℝ f x (polarCoordinateOrthonormalBasis 0)) ^ 2 +
      (fderiv ℝ f x (polarCoordinateOrthonormalBasis 1)) ^ 2)

/-- The factor is strictly positive at every point. -/
theorem metricFactor_pos (f : WithLp 2 (ℝ × ℝ) → ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    0 < metricFactor f x := by unfold metricFactor; positivity

private theorem linear_coordinates (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ)
    (a : WithLp 2 (ℝ × ℝ)) :
    L a = L (polarCoordinateOrthonormalBasis 0) * firstHorizontal a +
      L (polarCoordinateOrthonormalBasis 1) * secondHorizontal a := by
  conv_lhs => rw [← polarCoordinateOrthonormalBasis.toBasis.sum_repr a, map_sum]
  simp [Fin.sum_univ_two, firstHorizontal, secondHorizontal]
  ring

private theorem inner_coordinates (a b : WithLp 2 (ℝ × ℝ)) :
    inner ℝ a b = firstHorizontal a * firstHorizontal b + secondHorizontal a * secondHorizontal b := by
  change inner ℝ a b =
    polarCoordinateOrthonormalBasis.toBasis.repr a 0 * polarCoordinateOrthonormalBasis.toBasis.repr b 0 +
    polarCoordinateOrthonormalBasis.toBasis.repr a 1 * polarCoordinateOrthonormalBasis.toBasis.repr b 1
  rw [← polarCoordinateOrthonormalBasis.sum_inner_mul_inner a b]
  simp only [Fin.sum_univ_two, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rw [show inner ℝ a (polarCoordinateOrthonormalBasis 0) =
      inner ℝ (polarCoordinateOrthonormalBasis 0) a from real_inner_comm _ _,
    show inner ℝ a (polarCoordinateOrthonormalBasis 1) =
      inner ℝ (polarCoordinateOrthonormalBasis 1) a from real_inner_comm _ _]

private theorem form_coordinates (f : WithLp 2 (ℝ × ℝ) → ℝ) (x a : WithLp 2 (ℝ × ℝ)) :
    let p := fderiv ℝ f x (polarCoordinateOrthonormalBasis 0)
    let q := fderiv ℝ f x (polarCoordinateOrthonormalBasis 1)
    horizontalConjugateForm f x a = p * q / Real.sqrt (1 + p ^ 2 + q ^ 2) * firstHorizontal a +
      (1 + q ^ 2) / Real.sqrt (1 + p ^ 2 + q ^ 2) * secondHorizontal a := by
  simpa [firstHorizontal, secondHorizontal] using horizontalConjugateForm_apply f x a

/-- The actual coordinate pair preserves C2 regularity on the same domain. -/
theorem contDiffOn_coordinateMap {u : WithLp 2 (ℝ × ℝ) → ℝ} {U : Set (WithLp 2 (ℝ × ℝ))}
    (hu : ContDiffOn ℝ 2 u U) : ContDiffOn ℝ 2 (coordinateMap u) U :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.comp_contDiffOn
    (firstHorizontal.contDiff.contDiffOn.prodMk hu)

/-- The derivative of the actual coordinate map has the original horizontal
functional and the exact conjugate one-form as its two components. -/
theorem fderiv_coordinateMap {f u : WithLp 2 (ℝ × ℝ) → ℝ} {x : WithLp 2 (ℝ × ℝ)}
    (hu : HasFDerivAt u (horizontalConjugateForm f x) x) (a : WithLp 2 (ℝ × ℝ)) :
    fderiv ℝ (coordinateMap u) x a =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
        (firstHorizontal a, horizontalConjugateForm f x a) := by
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp x
    (firstHorizontal.hasFDerivAt.prodMk hu)
  have hd := (h.congr_of_eventuallyEq (f₁ := coordinateMap u)
    (Filter.Eventually.of_forall (fun _ ↦ rfl))).fderiv
  rw [hd]
  rfl

/-- Exact conformality with respect to the actual graph metric, for all
Cartesian tangent vectors, including the mixed metric term. -/
theorem inner_fderiv_coordinateMap {f u : WithLp 2 (ℝ × ℝ) → ℝ} {x : WithLp 2 (ℝ × ℝ)}
    (hu : HasFDerivAt u (horizontalConjugateForm f x) x) (a b : WithLp 2 (ℝ × ℝ)) :
    inner ℝ (fderiv ℝ (coordinateMap u) x a) (fderiv ℝ (coordinateMap u) x b) =
      metricFactor f x * graphPullbackMetric (fderiv ℝ f x) a b := by
  rw [fderiv_coordinateMap hu, fderiv_coordinateMap hu]
  simp only [WithLp.prod_inner_apply, WithLp.prodContinuousLinearEquiv_symm_apply,
    Real.inner_apply]
  rw [form_coordinates, form_coordinates, graphPullbackMetric_apply, inner_coordinates,
    linear_coordinates (fderiv ℝ f x) a, linear_coordinates (fderiv ℝ f x) b]
  dsimp only [metricFactor]
  have hpos : 0 < 1 + (fderiv ℝ f x (polarCoordinateOrthonormalBasis 0)) ^ 2 +
      (fderiv ℝ f x (polarCoordinateOrthonormalBasis 1)) ^ 2 := by positivity
  have hsne := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq := Real.sq_sqrt hpos.le
  field_simp
  rw [hsq]
  ring

/-- The signed Jacobian of the original first coordinate and its conjugate
is everywhere positive, from their actual ordinary derivatives. -/
theorem jacobian_pos {f u : WithLp 2 (ℝ × ℝ) → ℝ} {x : WithLp 2 (ℝ × ℝ)}
    (hu : HasFDerivAt u (horizontalConjugateForm f x) x) :
    0 < PlanarLocalInverse.jacobian polarCoordinateOrthonormalBasis.toBasis firstHorizontal u x := by
  rw [PlanarLocalInverse.jacobian, firstHorizontal.fderiv, hu.fderiv]
  simp [firstHorizontal, horizontalConjugateForm_apply]
  positivity

end SteklovLean.HorizontalConjugateMetric

/-- info: 'SteklovLean.HorizontalConjugateMetric.secondHorizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateMetric.secondHorizontal

/-- info: 'SteklovLean.HorizontalConjugateMetric.coordinateMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateMetric.coordinateMap

/-- info: 'SteklovLean.HorizontalConjugateMetric.metricFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateMetric.metricFactor

/-- info: 'SteklovLean.HorizontalConjugateMetric.metricFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateMetric.metricFactor_pos

/-- info: 'SteklovLean.HorizontalConjugateMetric.contDiffOn_coordinateMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateMetric.contDiffOn_coordinateMap

/-- info: 'SteklovLean.HorizontalConjugateMetric.fderiv_coordinateMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateMetric.fderiv_coordinateMap

/-- info: 'SteklovLean.HorizontalConjugateMetric.inner_fderiv_coordinateMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateMetric.inner_fderiv_coordinateMap

/-- info: 'SteklovLean.HorizontalConjugateMetric.jacobian_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HorizontalConjugateMetric.jacobian_pos
