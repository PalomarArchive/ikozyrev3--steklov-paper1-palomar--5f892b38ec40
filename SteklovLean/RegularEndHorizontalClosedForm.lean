module

public import SteklovLean.RegularEndMinimalHeightTrace
public import SteklovLean.PlanarFluxPrimitive
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! # The closed horizontal conjugate form of an original minimal end

The coefficients are the explicit Cartesian graph flux of the first horizontal
coordinate. Their divergence vanishes by the original height equation, obtained
from geometric minimality. Thus the actual rotated form is C1 and closed on the
whole exterior domain. Existence of a single-valued global primitive is not
asserted here; it additionally requires the period argument.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace BigOperators Topology
namespace SteklovLean.RegularEndHorizontalClosedForm
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndGraph
open RegularEndCoordinateGrowth RegularEndCompactCore HuberOssermanGraphCarrier
open RegularEndSmoothParametrization

/-- The two Cartesian flux coefficients of the first horizontal coordinate
for the graph of the given height, with the actual area denominator. -/
def horizontalFlux (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (i : Fin 2) (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  let p := fderiv ℝ f z (polarCoordinateOrthonormalBasis 0)
  let q := fderiv ℝ f z (polarCoordinateOrthonormalBasis 1)
  if i = 0 then (1 + q ^ 2) / Real.sqrt (1 + p ^ 2 + q ^ 2)
  else -(p * q) / Real.sqrt (1 + p ^ 2 + q ^ 2)

/-- The rotated Cartesian horizontal graph flux. -/
def horizontalConjugateForm (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (z : WithLp 2 (ℝ × ℝ)) : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  PlanarFluxPrimitive.rotatedForm polarCoordinateOrthonormalBasis.toBasis (horizontalFlux f) z

/-- Literal first-derivative coefficients, with the orientation in which a
flat horizontal plane has conjugate coordinate equal to its second coordinate. -/
theorem horizontalConjugateForm_apply (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (z v : WithLp 2 (ℝ × ℝ)) :
    let p := fderiv ℝ f z (polarCoordinateOrthonormalBasis 0)
    let q := fderiv ℝ f z (polarCoordinateOrthonormalBasis 1)
    horizontalConjugateForm f z v =
      (p * q / Real.sqrt (1 + p ^ 2 + q ^ 2)) * polarCoordinateOrthonormalBasis.repr v 0 +
      ((1 + q ^ 2) / Real.sqrt (1 + p ^ 2 + q ^ 2)) * polarCoordinateOrthonormalBasis.repr v 1 := by
  simp [horizontalConjugateForm, PlanarFluxPrimitive.rotatedForm_apply, horizontalFlux, neg_div]

private theorem contDiffAt_flux {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {z : WithLp 2 (ℝ × ℝ)} (hf : ContDiffAt ℝ 2 f z) (i : Fin 2) :
    ContDiffAt ℝ 1 (horizontalFlux f i) z := by
  have hd := hf.fderiv_right (m := 1) (by norm_num)
  have hp := hd.clm_apply (contDiffAt_const (c := polarCoordinateOrthonormalBasis 0))
  have hq := hd.clm_apply (contDiffAt_const (c := polarCoordinateOrthonormalBasis 1))
  have hpos : 0 < 1 + (fderiv ℝ f z (polarCoordinateOrthonormalBasis 0)) ^ 2 +
      (fderiv ℝ f z (polarCoordinateOrthonormalBasis 1)) ^ 2 := by positivity
  have hs := ((contDiffAt_const.add (hp.pow 2)).add (hq.pow 2)).sqrt (ne_of_gt hpos)
  unfold horizontalFlux
  split
  · exact (contDiffAt_const.add (hq.pow 2)).div hs (ne_of_gt (Real.sqrt_pos.mpr hpos))
  · exact (hp.mul hq).neg.div hs (ne_of_gt (Real.sqrt_pos.mpr hpos))

private theorem divergence_zero {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {z : WithLp 2 (ℝ × ℝ)} (hf : ContDiffAt ℝ 2 f z)
    (heq : let p := fderiv ℝ f z (polarCoordinateOrthonormalBasis 0)
      let q := fderiv ℝ f z (polarCoordinateOrthonormalBasis 1)
      let B := fderiv ℝ (fderiv ℝ f) z
      (1 + q ^ 2) * B (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 0) -
        2 * p * q * B (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 1) +
        (1 + p ^ 2) * B (polarCoordinateOrthonormalBasis 1) (polarCoordinateOrthonormalBasis 1) = 0) :
    (∑ i : Fin 2, fderiv ℝ (horizontalFlux f i) z (polarCoordinateOrthonormalBasis i)) = 0 := by
  let P := fun x ↦ fderiv ℝ f x (polarCoordinateOrthonormalBasis 0)
  let Q := fun x ↦ fderiv ℝ f x (polarCoordinateOrthonormalBasis 1)
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (polarCoordinateOrthonormalBasis 0) z)
  have hq := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (polarCoordinateOrthonormalBasis 1) z)
  have hpos : 0 < 1 + P z ^ 2 + Q z ^ 2 := by positivity
  have hs := (((hasFDerivAt_const (1 : ℝ) z).add (hp.pow 2)).add (hq.pow 2)).sqrt (ne_of_gt hpos)
  have hsinv := (hasDerivAt_inv (ne_of_gt (Real.sqrt_pos.mpr hpos))).comp_hasFDerivAt z hs
  have h0 := ((hasFDerivAt_const (1 : ℝ) z).add (hq.pow 2)).mul hsinv
  have h1 := (hp.mul hq).neg.mul hsinv
  have hd0 := (h0.congr_of_eventuallyEq (f₁ := horizontalFlux f 0) (by
    filter_upwards [] with y
    simp [horizontalFlux, div_eq_mul_inv])).fderiv
  have hd1 := (h1.congr_of_eventuallyEq (f₁ := horizontalFlux f 1) (by
    filter_upwards [] with y
    simp [horizontalFlux, div_eq_mul_inv])).fderiv
  rw [Fin.sum_univ_two, hd0, hd1]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, Nat.cast_ofNat, pow_one, ContinuousLinearMap.flip_apply,
    Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Function.comp_apply, Nat.reduceSub, nsmul_eq_mul]
  rw [hf.isSymmSndFDerivAt (by norm_num) (polarCoordinateOrthonormalBasis 1)
    (polarCoordinateOrthonormalBasis 0)]
  have hsne : Real.sqrt (1 + P z ^ 2 + Q z ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq := Real.sq_sqrt hpos.le
  dsimp only at heq
  change Real.sqrt (1 + P z ^ 2 + Q z ^ 2) ^ 2 = 1 + P z ^ 2 + Q z ^ 2 at hsq
  dsimp only [P, Q] at hsne hsq ⊢
  field_simp
  rw [hsq]
  linear_combination -fderiv ℝ f z (polarCoordinateOrthonormalBasis 0) * heq

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold I ∞ M] in
/-- C1 regularity of the actual form on the entire original exterior base. -/
theorem contDiffOn_horizontalConjugateForm (D : ExteriorRegularGraphEnd F) :
    ContDiffOn ℝ 1 (horizontalConjugateForm D.f) {x | D.R < ‖x‖ ∧ 1 < ‖x‖} := by
  apply PlanarFluxPrimitive.contDiffOn_rotatedForm
  intro i z hz
  exact (contDiffAt_flux (D.hf.contDiffAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hz.1)) i).contDiffWithinAt

/-- The exact minimal graph equation implies closedness at every point of the
whole exterior base. -/
theorem fderiv_horizontalConjugateForm_symmetric_of_minimalGraphEquation
    (D : ExteriorRegularGraphEnd F)
    (hgraph : RegularEndMinimalHeightTrace.MinimalGraphEquation D)
    (x : positiveExteriorBase D.R)
    (v w : WithLp 2 (ℝ × ℝ)) :
    fderiv ℝ (horizontalConjugateForm D.f) x.1 v w =
      fderiv ℝ (horizontalConjugateForm D.f) x.1 w v := by
  have hf := D.hf.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds x.2.1)
  apply PlanarFluxPrimitive.fderiv_rotatedForm_symmetric
  · intro i
    exact (contDiffAt_flux hf i).differentiableAt (by norm_num)
  · exact divergence_zero hf (hgraph x)

/-- Original geometric minimality implies closedness at every point of the
whole exterior base. Neither a coordinate PDE nor closedness is supplied. -/
theorem fderiv_horizontalConjugateForm_symmetric (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) (x : positiveExteriorBase D.R)
    (v w : WithLp 2 (ℝ × ℝ)) :
    fderiv ℝ (horizontalConjugateForm D.f) x.1 v w =
      fderiv ℝ (horizontalConjugateForm D.f) x.1 w v :=
  fderiv_horizontalConjugateForm_symmetric_of_minimalGraphEquation D
    (RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal D hE hminimal)
    x v w

end SteklovLean.RegularEndHorizontalClosedForm

/-- info: 'SteklovLean.RegularEndHorizontalClosedForm.horizontalFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalClosedForm.horizontalFlux

/-- info: 'SteklovLean.RegularEndHorizontalClosedForm.horizontalConjugateForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalClosedForm.horizontalConjugateForm

/-- info: 'SteklovLean.RegularEndHorizontalClosedForm.horizontalConjugateForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalClosedForm.horizontalConjugateForm_apply

/-- info: 'SteklovLean.RegularEndHorizontalClosedForm.contDiffOn_horizontalConjugateForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalClosedForm.contDiffOn_horizontalConjugateForm

/-- info: 'SteklovLean.RegularEndHorizontalClosedForm.fderiv_horizontalConjugateForm_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalClosedForm.fderiv_horizontalConjugateForm_symmetric

/-- info: 'SteklovLean.RegularEndHorizontalClosedForm.fderiv_horizontalConjugateForm_symmetric_of_minimalGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalClosedForm.fderiv_horizontalConjugateForm_symmetric_of_minimalGraphEquation
