module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CircleFourierL2
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Actual real L² spaces on a finite union of round circles

The generic Hilbert carrier in `Paper1AnalyticInput` need not be infinite-dimensional.
This module supplies the concrete carrier used for a boundary with finitely many
circle components and proves its infinite-dimensionality from actual Haar-`L²`
cosine modes.

The proof complexifies those real modes and reads their positive coordinates using
Mathlib's genuine `AddCircle` Fourier Hilbert basis.  It does not assume a
function-space/coefficient-space equivalence or any Paper 1 analytic field.
-/

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace SteklovLean.BoundaryRealL2

abbrev CircleMeasure := @AddCircle.haarAddCircle (2 * Real.pi) inferInstance
abbrev CircleL2 := Lp ℝ 2 CircleMeasure
abbrev ComplexCircleL2 := Lp ℂ 2 CircleMeasure
abbrev BoundaryL2 (κ : Type*) := PiLp 2 (fun _ : κ ↦ CircleL2)

/-- Twice the usual real cosine mode, normalized so that its positive complex
Fourier coefficient is one. -/
noncomputable def cosineLp (n : ℕ) : CircleL2 :=
  (2 : ℝ) • Complex.reCLM.compLpL 2 CircleMeasure
    (@fourierLp (2 * Real.pi) inferInstance 2 inferInstance ((n + 1 : ℕ) : ℤ))

/-- Pointwise inclusion of a real `L²` class into complex `L²`. -/
noncomputable def complexify : CircleL2 →L[ℝ] ComplexCircleL2 :=
  (@RCLike.ofRealCLM ℂ _).compLpL 2 CircleMeasure

theorem complexify_cosineLp (n : ℕ) :
    complexify (cosineLp n) =
      @fourierLp (2 * Real.pi) inferInstance 2 inferInstance ((n + 1 : ℕ) : ℤ) +
      @fourierLp (2 * Real.pi) inferInstance 2 inferInstance (-((n + 1 : ℕ) : ℤ)) := by
  simp only [complexify, cosineLp]
  apply Lp.ext
  filter_upwards [
    ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _)
      ((2 : ℝ) • Complex.reCLM.compLpL 2 CircleMeasure
        (@fourierLp (2 * Real.pi) inferInstance 2 inferInstance ((n + 1 : ℕ) : ℤ))),
    Lp.coeFn_smul (2 : ℝ)
      (Complex.reCLM.compLpL 2 CircleMeasure
        (@fourierLp (2 * Real.pi) inferInstance 2 inferInstance ((n + 1 : ℕ) : ℤ))),
    ContinuousLinearMap.coeFn_compLpL Complex.reCLM
      (@fourierLp (2 * Real.pi) inferInstance 2 inferInstance ((n + 1 : ℕ) : ℤ)),
    coeFn_fourierLp 2 (((n + 1 : ℕ) : ℤ)),
    coeFn_fourierLp 2 (-((n + 1 : ℕ) : ℤ)),
    Lp.coeFn_add
      (@fourierLp (2 * Real.pi) inferInstance 2 inferInstance ((n + 1 : ℕ) : ℤ))
      (@fourierLp (2 * Real.pi) inferInstance 2 inferInstance (-((n + 1 : ℕ) : ℤ)))]
    with x hcx hsmul hre hpos hneg hadd
  rw [hcx, hadd, hsmul, Pi.smul_apply, Pi.add_apply, hre, hpos, hneg, fourier_neg]
  exact (Complex.add_conj _).symm

/-- The positive Fourier coordinate of the complexification of a real `L²`
class.  It is explicitly real-linear; no real/complex Fourier equivalence is
assumed. -/
noncomputable def positiveFourierCoord (i : ℕ) : CircleL2 →ₗ[ℝ] ℂ :=
  ((lp.evalₗ (fun _ : ℤ ↦ ℂ) 2 (((i + 1 : ℕ) : ℤ)) :
      lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] ℂ).restrictScalars ℝ).comp
    ((SteklovLean.CircleFourierL2.circleFourierEquiv.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp
      complexify.toLinearMap)

theorem positiveFourierCoord_cosineLp (i n : ℕ) :
    positiveFourierCoord i (cosineLp n) = if n = i then 1 else 0 := by
  simp only [positiveFourierCoord, LinearMap.comp_apply]
  change SteklovLean.CircleFourierL2.circleFourierEquiv
      (complexify (cosineLp n)) (((i + 1 : ℕ) : ℤ)) = if n = i then 1 else 0
  rw [complexify_cosineLp, map_add]
  change
    SteklovLean.CircleFourierL2.circleFourierEquiv
        (@fourierLp (2 * Real.pi) inferInstance 2 inferInstance ((n + 1 : ℕ) : ℤ))
          (((i + 1 : ℕ) : ℤ)) +
      SteklovLean.CircleFourierL2.circleFourierEquiv
        (@fourierLp (2 * Real.pi) inferInstance 2 inferInstance (-((n + 1 : ℕ) : ℤ)))
          (((i + 1 : ℕ) : ℤ)) = if n = i then 1 else 0
  rw [
    SteklovLean.CircleFourierL2.circleFourierEquiv_fourierLp,
    SteklovLean.CircleFourierL2.circleFourierEquiv_fourierLp]
  have hnegNorm : ¬ ((i : ℤ) + 1 = -1 + -(n : ℤ)) := by omega
  by_cases hni : n = i
  · subst n
    simp [hnegNorm]
  · have hin : i ≠ n := Ne.symm hni
    simp [hnegNorm, hin, hni]

theorem cosineModes_linearIndependent :
    LinearIndependent ℝ (fun n : ℕ ↦ cosineLp n) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hcoeff := congrArg (positiveFourierCoord i) hsum
  have hcoeff' :
      ∑ j ∈ s, g j • positiveFourierCoord i (cosineLp j) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using hcoeff
  rw [show (∑ j ∈ s, g j • positiveFourierCoord i (cosineLp j)) = (g i : ℂ) from by
    rw [Finset.sum_eq_single i]
    · rw [positiveFourierCoord_cosineLp]
      simp
    · intro j hj hji
      rw [positiveFourierCoord_cosineLp]
      simp [hji]
    · intro hnis
      exact (hnis hi).elim] at hcoeff'
  exact_mod_cast hcoeff'

theorem circleL2_not_finiteDimensional :
    ¬ FiniteDimensional ℝ CircleL2 := by
  intro hfinite
  have hcard := cosineModes_linearIndependent.lt_aleph0_of_finiteDimensional
  have hnot : ¬ Cardinal.mk ℕ < Cardinal.aleph0 := by simp
  exact hnot hcard

/-- Put a real circle cosine mode on one selected boundary component and zero
on all other components. -/
noncomputable def boundaryCosineLp {κ : Type*} [DecidableEq κ]
    (k₀ : κ) (n : ℕ) : BoundaryL2 κ :=
  PiLp.single 2 k₀ (cosineLp n)

theorem boundaryCosineModes_linearIndependent {κ : Type*} [Fintype κ]
    [DecidableEq κ] (k₀ : κ) :
    LinearIndependent ℝ (fun n : ℕ ↦ boundaryCosineLp k₀ n) := by
  apply LinearIndependent.of_comp
    (PiLp.projₗ 2 (fun _ : κ ↦ CircleL2) k₀ : BoundaryL2 κ →ₗ[ℝ] CircleL2)
  change LinearIndependent ℝ (fun n : ℕ ↦ (boundaryCosineLp k₀ n) k₀)
  simpa [boundaryCosineLp] using cosineModes_linearIndependent

theorem boundaryL2_not_finiteDimensional {κ : Type*} [Fintype κ]
    [DecidableEq κ] [Nonempty κ] :
    ¬ FiniteDimensional ℝ (BoundaryL2 κ) := by
  intro hfinite
  let k₀ : κ := Classical.choice ‹Nonempty κ›
  have hli := boundaryCosineModes_linearIndependent k₀
  have hcard := hli.lt_aleph0_of_finiteDimensional
  have hnot : ¬ Cardinal.mk ℕ < Cardinal.aleph0 := by simp
  exact hnot hcard

end SteklovLean.BoundaryRealL2

section AxiomCheck

/-- info: 'SteklovLean.BoundaryRealL2.boundaryL2_not_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryRealL2.boundaryL2_not_finiteDimensional

end AxiomCheck
