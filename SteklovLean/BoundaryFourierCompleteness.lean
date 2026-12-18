module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.ActualBoundarySobolevScale
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Completeness of the real Fourier Sobolev carriers

Conjugate-symmetric weighted Fourier coefficients form a closed real-linear subspace of the
ambient complex weighted `L²` space.  The proof uses genuine continuous coefficient evaluations
at the positive-mass atoms of the weighted counting measure.  Completeness of the real Fourier
Sobolev carriers then follows from Mathlib's closed-submodule instance.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace SteklovLean.BoundaryCircle

variable {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ]

/-- Every singleton has finite weighted Fourier measure. -/
theorem finiteHsMeasure_singleton_ne_top {s : ℝ} (p : κ × ℤ) :
    finiteHsMeasure κ s {p} ≠ ∞ := by
  rw [finiteHsMeasure, withDensity_apply _ (measurableSet_singleton p)]
  rw [lintegral_singleton]
  simp [finiteJapDensity]

/-- The real mass of every weighted Fourier atom is nonzero. -/
theorem finiteHsMeasureReal_singleton_ne_zero {s : ℝ} (p : κ × ℤ) :
    (finiteHsMeasure κ s).real {p} ≠ 0 := by
  rw [measureReal_ne_zero_iff (finiteHsMeasure_singleton_ne_top p)]
  exact finiteHsMeasure_singleton_ne_zero p

/-- Continuous coefficient evaluation on the atomic weighted Fourier `L²` carrier. -/
noncomputable def finiteHsEvalCLM {s : ℝ} (p : κ × ℤ) :
    FiniteHs κ s →L[ℝ] ℂ :=
  let hp : finiteHsMeasure κ s {p} ≠ ∞ := finiteHsMeasure_singleton_ne_top p
  ((finiteHsMeasure κ s).real {p})⁻¹ •
    (innerSL ℂ (indicatorConstLp 2 (measurableSet_singleton p) hp (1 : ℂ))).restrictScalars ℝ

@[simp] theorem finiteHsEvalCLM_apply {s : ℝ} (p : κ × ℤ) (f : FiniteHs κ s) :
    finiteHsEvalCLM p f = f p := by
  rw [finiteHsEvalCLM]
  change ((finiteHsMeasure κ s).real {p})⁻¹ •
      (inner ℂ
        (indicatorConstLp 2 (measurableSet_singleton p)
          (finiteHsMeasure_singleton_ne_top p) (1 : ℂ)) f) = f p
  rw [L2.inner_indicatorConstLp_one, integral_singleton]
  simp [finiteHsMeasureReal_singleton_ne_zero p]

/-- The conjugate-symmetry equations cut out a closed real-linear subspace. -/
theorem isClosed_conjugateSymmetricSubmodule {s : ℝ} :
    IsClosed (conjugateSymmetricSubmodule (κ := κ) (s := s) : Set (FiniteHs κ s)) := by
  change IsClosed {f : FiniteHs κ s | ∀ p : κ × ℤ, f (p.1, -p.2) = conj (f p)}
  convert isClosed_iInter (fun p : κ × ℤ =>
    isClosed_eq (finiteHsEvalCLM (s := s) (p.1, -p.2)).continuous
      (Complex.conjCLE.continuous.comp (finiteHsEvalCLM (s := s) p).continuous)) using 1
  ext f
  simp [finiteHsEvalCLM_apply]

instance conjugateSymmetricFiniteHsCompleteSpace {s : ℝ} :
    CompleteSpace (ConjugateSymmetricFiniteHs κ s) := by
  letI : IsClosed
      (conjugateSymmetricSubmodule (κ := κ) (s := s) : Set (FiniteHs κ s)) :=
    isClosed_conjugateSymmetricSubmodule
  infer_instance

end SteklovLean.BoundaryCircle

section AxiomCheck

/-- info: 'SteklovLean.BoundaryCircle.finiteHsEvalCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.finiteHsEvalCLM_apply

/-- info: 'SteklovLean.BoundaryCircle.isClosed_conjugateSymmetricSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.isClosed_conjugateSymmetricSubmodule

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsCompleteSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsCompleteSpace

end AxiomCheck
