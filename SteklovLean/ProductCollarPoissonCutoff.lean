module

public import SteklovLean.ProductCollarFinitePoissonField
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-!
# Inner-edge cutoff of the finite product-collar Poisson fields

Each finite smooth Poisson representative is multiplied by a radial bump which is identically one
near the physical boundary `t = 0` and vanishes before the inner collar edge `t = a`.  Hence the
cutoff preserves the boundary Fourier data exactly and supplies the compact radial support needed
for extension by zero.
-/

open MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

namespace SteklovLean.ProductCollarPoissonCutoff

open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale
open SteklovLean.ProductCollarFinitePoissonField

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- A radial bump equal to one on `|t| ≤ a/4` and zero on `|t| ≥ a/2`. -/
def collarCutoff {a : ℝ} (ha : 0 < a) : ContDiffBump (0 : ℝ) where
  rIn := a / 4
  rOut := a / 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

@[simp] theorem collarCutoff_zero {a : ℝ} (ha : 0 < a) : collarCutoff ha 0 = 1 :=
  (collarCutoff ha).one_of_mem_closedBall
    (Metric.mem_closedBall_self (collarCutoff ha).rIn_pos.le)

theorem collarCutoff_eq_zero_of_abs_ge {a t : ℝ} (ha : 0 < a) (ht : a / 2 ≤ |t|) :
    collarCutoff ha t = 0 := by
  apply (collarCutoff ha).zero_of_le_dist
  simpa [collarCutoff, Real.dist_eq] using ht

/-- The smooth real finite Poisson scalar after radial cutoff. -/
def cutoffPoissonRealPlaneField {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ)
    (N : ℕ) (p : ℝ × ℝ) : ℝ :=
  collarCutoff ha p.1 * finitePoissonRealPlaneField f k N p

theorem cutoffPoissonRealPlaneField_contDiff {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) :
    ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (cutoffPoissonRealPlaneField ha f k N) := by
  unfold cutoffPoissonRealPlaneField
  exact ((collarCutoff ha).contDiff.comp contDiff_fst).mul
    (finitePoissonRealPlaneField_contDiff f k N)

theorem cutoffPoissonRealPlaneField_boundary {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (θ : ℝ) :
    cutoffPoissonRealPlaneField ha f k N (0, θ) =
      finitePoissonRealPlaneField f k N (0, θ) := by
  simp [cutoffPoissonRealPlaneField]

theorem cutoffPoissonRealPlaneField_eq_zero_of_abs_ge {a t θ : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (ht : a / 2 ≤ |t|) :
    cutoffPoissonRealPlaneField ha f k N (t, θ) = 0 := by
  rw [cutoffPoissonRealPlaneField, collarCutoff_eq_zero_of_abs_ge ha ht, zero_mul]

/-- The cutoff scalar on the product circle, used to read its physical boundary trace. -/
def cutoffPoissonRealField {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ)
    (N : ℕ) (t : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  collarCutoff ha t * finitePoissonRealField f k N t θ

/-- Radial cutoff leaves every boundary Fourier coefficient exactly unchanged. -/
theorem fourierCoeff_cutoffPoissonRealField_zero {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (m : ℤ) :
    fourierCoeff (fun θ => (cutoffPoissonRealField ha f k N 0 θ : ℂ)) m =
      if m ∈ frequencyWindow N then f.1 (k, m) else 0 := by
  simp only [cutoffPoissonRealField, collarCutoff_zero, one_mul]
  rw [fourierCoeff_finitePoissonRealField, poissonCoeff_zero]

end SteklovLean.ProductCollarPoissonCutoff

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarPoissonCutoff.cutoffPoissonRealPlaneField_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoff.cutoffPoissonRealPlaneField_contDiff

/-- info: 'SteklovLean.ProductCollarPoissonCutoff.fourierCoeff_cutoffPoissonRealField_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoff.fourierCoeff_cutoffPoissonRealField_zero

end AxiomCheck
