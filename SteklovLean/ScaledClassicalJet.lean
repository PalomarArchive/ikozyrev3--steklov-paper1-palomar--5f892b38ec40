module

public import SteklovLean.FullChartPlateauJetMultiplier
public import SteklovLean.HalfSpaceSmoothGreenWitness

@[expose] public section

/-!
# Exact classical two-jet under the physical inverse-angle scaling

The physical tangential coordinate `t` enters a periodic collar scalar at angle `t / scale + π`.
This module proves the complete first- and ordered-second derivative chain rule for that affine map.
It supplies the pointwise derivative identification needed before applying the periodic window
energy bounds to a chart-pushed Poisson representative.
-/

noncomputable section

open Function

namespace SteklovLean.ScaledClassicalJet

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceSmoothGreenWitness
open FullChartPlateauJetMultiplier

/-- The affine map from the physical coordinate plane to normal-angle coordinates. -/
def physicalAngleMap (scale : ℝ) (x : CoordinatePlane) : CoordinatePlane :=
  cle.symm (x 0, x 1 / scale + Real.pi)

/-- Its constant derivative: identity in the normal direction and inverse scale tangentially. -/
def physicalAngleDerivative (scale : ℝ) : CoordinatePlane →L[ℝ] CoordinatePlane :=
  cle.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj 0).prod
      (scale⁻¹ • (ContinuousLinearMap.proj 1)))

/-- The derivative of the physical inverse-angle map is the declared diagonal linear map. -/
theorem physicalAngleMap_hasFDerivAt (scale : ℝ) (x : CoordinatePlane) :
    HasFDerivAt (physicalAngleMap scale) (physicalAngleDerivative scale) x := by
  unfold physicalAngleMap physicalAngleDerivative
  apply cle.symm.hasFDerivAt.comp x
  apply HasFDerivAt.prodMk
  · exact (ContinuousLinearMap.proj 0 : CoordinatePlane →L[ℝ] ℝ).hasFDerivAt
  · convert (((ContinuousLinearMap.proj 1 : CoordinatePlane →L[ℝ] ℝ).hasFDerivAt.const_smul
      scale⁻¹).add_const Real.pi) using 1
    funext y
    simp [div_eq_mul_inv, mul_comm]

/-- Coordinatewise chain-rule factor. -/
def factor (scale : ℝ) (i : Fin 2) : ℝ := if i = 0 then 1 else scale⁻¹

/-- The affine derivative acts diagonally on the canonical coordinate axes. -/
theorem physicalAngleDerivative_axis (scale : ℝ) (i : Fin 2) :
    physicalAngleDerivative scale (coordinateAxis i) =
      factor scale i • coordinateAxis i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [physicalAngleDerivative, factor, coordinateAxis_apply]

/-- Rescale every slot of a classical ordered two-jet by its exact chain-rule factor. -/
def rescaleJet (scale : ℝ) (u : PlaneScalarJet) : PlaneScalarJet where
  value := u.value
  first i := factor scale i * u.first i
  second i j := factor scale i * factor scale j * u.second i j

/-- Full classical two-jet chain rule for the physical inverse-angle affine map. -/
theorem classicalJet_comp_physicalAngleMap {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ 2 f)
    (scale : ℝ) (x : CoordinatePlane) :
    classicalJet (f ∘ physicalAngleMap scale) x =
      rescaleJet scale (classicalJet f (physicalAngleMap scale x)) := by
  have hm (y : CoordinatePlane) := physicalAngleMap_hasFDerivAt scale y
  have haxis (i : Fin 2) := physicalAngleDerivative_axis scale i
  have hfirst (i : Fin 2) :
      (fun y => fderiv ℝ (f ∘ physicalAngleMap scale) y (coordinateAxis i)) =
      fun y => factor scale i *
        fderiv ℝ f (physicalAngleMap scale y) (coordinateAxis i) := by
    funext y
    rw [fderiv_comp y (hf.differentiable (by norm_num)).differentiableAt
      (hm y).differentiableAt, (hm y).fderiv,
      ContinuousLinearMap.comp_apply, haxis]
    simp
  ext i j
  · rfl
  · exact congrFun (hfirst i) x
  · simp only [classicalJet, rescaleJet]
    rw [hfirst i]
    let fi := fun z => fderiv ℝ f z (coordinateAxis i)
    change fderiv ℝ (fun y => (fun _ : CoordinatePlane => factor scale i) y *
      (fi ∘ physicalAngleMap scale) y) x (coordinateAxis j) =
      factor scale i * factor scale j *
        fderiv ℝ fi (physicalAngleMap scale x) (coordinateAxis j)
    have hfi : ContDiff ℝ 1 fi :=
      (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
    rw [fderiv_fun_mul (differentiableAt_const (c := factor scale i))
      ((hfi.differentiable one_ne_zero).differentiableAt.comp x (hm x).differentiableAt)]
    rw [fderiv_comp x (hfi.differentiable one_ne_zero).differentiableAt
      (hm x).differentiableAt, (hm x).fderiv]
    simp [ContinuousLinearMap.comp_apply, haxis, fi]
    ring

/-- The exact seven-slot energy after inverse-angle rescaling. -/
theorem energy_rescaleJet (scale : ℝ) (u : PlaneScalarJet) :
    energy (rescaleJet scale u) =
      u.value ^ 2 + u.first 0 ^ 2 + scale⁻¹ ^ 2 * u.first 1 ^ 2 +
      u.second 0 0 ^ 2 + scale⁻¹ ^ 2 * u.second 0 1 ^ 2 +
      scale⁻¹ ^ 2 * u.second 1 0 ^ 2 + scale⁻¹ ^ 4 * u.second 1 1 ^ 2 := by
  simp [energy, rescaleJet, factor, Fin.sum_univ_two]
  ring

/-- The rescaled pointwise jet energy has the same fixed scale factor as the circle-slice bound. -/
theorem energy_rescaleJet_le (scale : ℝ) (u : PlaneScalarJet) :
    energy (rescaleJet scale u) ≤
      (1 + scale⁻¹ ^ 2 + scale⁻¹ ^ 4) * energy u := by
  rw [energy_rescaleJet]
  simp only [energy, Fin.sum_univ_two]
  nlinarith [sq_nonneg scale⁻¹, sq_nonneg (scale⁻¹ ^ 2),
    sq_nonneg u.value, sq_nonneg (u.first 0), sq_nonneg (u.first 1),
    sq_nonneg (u.second 0 0), sq_nonneg (u.second 0 1),
    sq_nonneg (u.second 1 0), sq_nonneg (u.second 1 1)]

end SteklovLean.ScaledClassicalJet

section AxiomCheck

/-- info: 'SteklovLean.ScaledClassicalJet.physicalAngleMap_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ScaledClassicalJet.physicalAngleMap_hasFDerivAt

/-- info: 'SteklovLean.ScaledClassicalJet.physicalAngleDerivative_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ScaledClassicalJet.physicalAngleDerivative_axis

/-- info: 'SteklovLean.ScaledClassicalJet.classicalJet_comp_physicalAngleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ScaledClassicalJet.classicalJet_comp_physicalAngleMap

/-- info: 'SteklovLean.ScaledClassicalJet.energy_rescaleJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ScaledClassicalJet.energy_rescaleJet

/-- info: 'SteklovLean.ScaledClassicalJet.energy_rescaleJet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ScaledClassicalJet.energy_rescaleJet_le

end AxiomCheck
