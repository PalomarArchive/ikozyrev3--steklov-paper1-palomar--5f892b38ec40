module

public import SteklovLean.HalfSpaceGreenMultiplier

@[expose] public section

/-!
# Tangential line cutoffs as half-plane Green multipliers

A smooth compact line cutoff is lifted constantly in the normal direction.
Its derivatives are explicit, and it is essentially bounded for every plane
or boundary measure despite having an unbounded normal support.
-/

noncomputable section

open MeasureTheory Set Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceTangentialGreenMultiplier

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceGreenMultiplier

/-- Extend a line coefficient constantly along the normal coordinate. -/
def tangentialLift (chi : ℝ → ℝ) : CoordinatePlane → ℝ := fun x ↦ chi (x 1)

theorem tangentialLift_contDiff {chi : ℝ → ℝ} (hchi : ContDiff ℝ ∞ chi) :
    ContDiff ℝ ∞ (tangentialLift chi) :=
  hchi.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1)

theorem fderiv_tangentialLift {chi : ℝ → ℝ} (hchi : ContDiff ℝ ∞ chi)
    (x : CoordinatePlane) (i : Fin 2) :
    fderiv ℝ (tangentialLift chi) x (coordinateAxis i) =
      if i = 1 then deriv chi (x 1) else 0 := by
  let p : CoordinatePlane →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hout : HasFDerivAt chi (fderiv ℝ chi (x 1)) (x 1) :=
    (hchi.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hin : HasFDerivAt (fun y : CoordinatePlane ↦ y 1) p x := p.hasFDerivAt
  have hc := hout.comp x hin
  rw [show tangentialLift chi = chi ∘ fun y : CoordinatePlane ↦ y 1 from rfl, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, p, ContinuousLinearMap.proj_apply, deriv]
  fin_cases i <;> simp [coordinateAxis_apply]

theorem second_fderiv_tangentialLift {chi : ℝ → ℝ} (hchi : ContDiff ℝ ∞ chi)
    (x : CoordinatePlane) (i j : Fin 2) :
    fderiv ℝ (fun y ↦ fderiv ℝ (tangentialLift chi) y (coordinateAxis i)) x
        (coordinateAxis j) =
      if i = 1 then if j = 1 then deriv (deriv chi) (x 1) else 0 else 0 := by
  have hdchi : ContDiff ℝ ∞ (deriv chi) := by
    simpa only [fderiv_eq_smul_deriv, one_smul] using
      (hchi.fderiv_right (by simp)).clm_apply (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ (1 : ℝ))
  have he : (fun y ↦ fderiv ℝ (tangentialLift chi) y (coordinateAxis i)) =
      if i = 1 then tangentialLift (deriv chi) else (0 : CoordinatePlane → ℝ) := by
    funext y
    rw [fderiv_tangentialLift hchi]
    by_cases hi : i = 1 <;> simp [hi, tangentialLift]
  rw [he]
  by_cases hi : i = 1
  · subst i
    simp only [ite_true]
    exact fderiv_tangentialLift hdchi x j
  · simp [hi]

theorem tangentialLift_boundary (chi : ℝ → ℝ) (t : ℝ) :
    tangentialLift chi (boundaryPoint t) = chi t := by
  simp [tangentialLift, boundaryPoint]

/-- A continuous compact line field remains essentially bounded after
constant extension in the normal direction, for an arbitrary plane measure. -/
theorem tangentialLift_memLp_top {chi : ℝ → ℝ} (hchi : Continuous chi)
    (hchic : HasCompactSupport chi) (nu : Measure CoordinatePlane) :
    MemLp (tangentialLift chi) ∞ nu := by
  obtain ⟨C, hC⟩ := hchic.isCompact.exists_bound_of_continuousOn hchi.continuousOn
  apply memLp_top_of_bound (hchi.comp (continuous_apply 1)).aestronglyMeasurable (max C 0)
  exact .of_forall fun x ↦ by
    by_cases hx : x 1 ∈ tsupport chi
    · exact (hC _ hx).trans (le_max_left _ _)
    · change ‖chi (x 1)‖ ≤ max C 0
      rw [show chi (x 1) = 0 from image_eq_zero_of_notMem_tsupport hx]
      simpa using (le_max_right C (0 : ℝ))

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- The canonical normal-constant lift of a smooth compact line weight is
an admissible exact Green multiplier, with no boundedness premise left to
the caller. -/
def UpperGreenW22Data.mulTangential
    (G : UpperGreenW22Data f g h) {chi : ℝ → ℝ}
    (hchi : ContDiff ℝ ∞ chi) (hchic : HasCompactSupport chi) :
    UpperGreenW22Data
      (mulValue (tangentialLift chi) f)
      (mulFirst (tangentialLift chi) f g)
      (mulSecond (tangentialLift chi) f g h) := by
  have hdchi : ContDiff ℝ ∞ (deriv chi) := by
    simpa only [fderiv_eq_smul_deriv, one_smul] using
      (hchi.fderiv_right (by simp)).clm_apply (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ (1 : ℝ))
  have hddchi : ContDiff ℝ ∞ (deriv (deriv chi)) := by
    simpa only [fderiv_eq_smul_deriv, one_smul] using
      (hdchi.fderiv_right (by simp)).clm_apply (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ (1 : ℝ))
  apply UpperGreenW22Data.mulSmoothOfMemLpTop G (tangentialLift_contDiff hchi)
  · exact tangentialLift_memLp_top hchi.continuous hchic _
  · intro i
    rw [show (fun x ↦ fderiv ℝ (tangentialLift chi) x (coordinateAxis i)) =
        if i = 1 then tangentialLift (deriv chi) else 0 by
      funext x; rw [fderiv_tangentialLift hchi]; by_cases hi : i = 1 <;> simp [hi, tangentialLift]]
    by_cases hi : i = 1
    · rw [if_pos hi]
      exact tangentialLift_memLp_top hdchi.continuous (hchic.deriv) _
    · rw [if_neg hi]
      exact MemLp.zero
  · intro i j
    rw [show (fun x ↦ fderiv ℝ
        (fun y ↦ fderiv ℝ (tangentialLift chi) y (coordinateAxis i)) x
          (coordinateAxis j)) =
        if i = 1 then if j = 1 then tangentialLift (deriv (deriv chi)) else 0 else 0 by
      funext x; rw [second_fderiv_tangentialLift hchi]
      by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> simp [hi, hj, tangentialLift]]
    by_cases hi : i = 1 <;> by_cases hj : j = 1
    · rw [if_pos hi, if_pos hj]
      exact tangentialLift_memLp_top hddchi.continuous (hchic.deriv.deriv) _
    · simp [hi, hj]
    · simp [hi]
    · simp [hi]
  · simpa only [tangentialLift_boundary] using
      hchi.continuous.memLp_top_of_hasCompactSupport hchic volume
  · intro i
    rw [show (fun t ↦ fderiv ℝ (tangentialLift chi) (boundaryPoint t)
        (coordinateAxis i)) = if i = 1 then deriv chi else 0 by
      funext t; rw [fderiv_tangentialLift hchi]
      simp only [boundaryPoint]
      by_cases hi : i = 1 <;> simp [hi]]
    by_cases hi : i = 1
    · rw [if_pos hi]
      exact hdchi.continuous.memLp_top_of_hasCompactSupport hchic.deriv volume
    · rw [if_neg hi]
      exact MemLp.zero

end SteklovLean.HalfSpaceTangentialGreenMultiplier

/-- info: 'SteklovLean.HalfSpaceTangentialGreenMultiplier.fderiv_tangentialLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTangentialGreenMultiplier.fderiv_tangentialLift

/-- info: 'SteklovLean.HalfSpaceTangentialGreenMultiplier.UpperGreenW22Data.mulTangential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTangentialGreenMultiplier.UpperGreenW22Data.mulTangential
