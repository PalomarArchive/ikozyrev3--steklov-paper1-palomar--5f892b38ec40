module

public import SteklovLean.ProductCollarPoissonPrincipalSymbol
public import SteklovLean.ProductCollarPoissonCutoffJet
public import SteklovLean.ProductCollarFiniteCutoffPhysicalEnergy

@[expose] public section

/-!
# Flat Laplacian residual of the cut-off collar Poisson lift

The uncut profile with decay `sqrt (1+n²)` has flat Laplacian residual equal
to its value.  After multiplication by the fixed collar cutoff, the apparent
second-order terms still cancel: only the value and the first two derivatives
of the cutoff remain.  This is the coefficient identity needed to estimate the
forcing of the zero-trace harmonic correction from one fewer boundary
derivative.
-/

noncomputable section

namespace SteklovLean.ProductCollarPoissonCutoffResidual

open BoundaryCircle
open BoundaryCircle.ActualBoundarySobolevScale
open ProductCollarPoissonCutoff
open ProductCollarPoissonCutoffJet
open ProductCollarFiniteCutoffPhysicalEnergy
open GeometricCompactCollarDecomposition

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- The fixed collar cutoff has zero first derivative at the physical
boundary because it is identically one on a neighborhood there. -/
@[simp] theorem collarCutoffDeriv_zero {a : ℝ} (ha : 0 < a) :
    collarCutoffDeriv ha 0 = 0 := by
  unfold collarCutoffDeriv
  rw [(collarCutoff ha).eventuallyEq_one.deriv_eq]
  simp

/-- The same local constancy kills the second derivative at the boundary. -/
@[simp] theorem collarCutoffSecondDeriv_zero {a : ℝ} (ha : 0 < a) :
    collarCutoffSecondDeriv ha 0 = 0 := by
  unfold collarCutoffSecondDeriv collarCutoffDeriv
  have h := (collarCutoff ha).eventuallyEq_one.deriv
  rw [h.deriv_eq]
  simp

/-- The actual cut-off coefficient has the same boundary conormal as the
uncut Poisson profile: the leading `|n|` multiplier plus the bounded
order-zero remainder. -/
theorem neg_deriv_cutoffPoissonCoeff_zero
    {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (n : ℤ) :
    -deriv (cutoffPoissonCoeff ha f k n) 0 =
      (absN n : ℂ) * f.1 (k, n) - (remSym n : ℂ) * f.1 (k, n) := by
  rw [congrFun (cutoffPoissonCoeff_deriv ha f k n) 0]
  simp only [collarCutoffDeriv_zero, Complex.ofReal_zero, zero_mul,
    collarCutoff_zero, Complex.ofReal_one, one_mul, zero_add]
  change -((-poissonRate n : ℝ) • poissonMode n (f.1 (k, n)) 0) = _
  rw [← congrFun (poissonMode_deriv n (f.1 (k, n))) 0]
  exact ProductCollarPoissonPrincipalSymbol.neg_deriv_poissonMode_zero_principal_remainder
    n (f.1 (k, n))

/-- The finite physical approximation has the same exact conormal formula on
its Fourier window and vanishes outside that window. -/
theorem neg_deriv_finiteCutoffPoissonCoeff_zero
    {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ) (n : ℤ) :
    -deriv (finiteCutoffPoissonCoeff ha f k N n) 0 =
      if n ∈ ProductCollarFinitePoissonField.frequencyWindow N then
        (absN n : ℂ) * f.1 (k, n) - (remSym n : ℂ) * f.1 (k, n)
      else 0 := by
  rw [finiteCutoffPoissonCoeff_deriv]
  by_cases hn : n ∈ ProductCollarFinitePoissonField.frequencyWindow N
  · simp only [hn, ↓reduceIte]
    exact neg_deriv_cutoffPoissonCoeff_zero ha f k n
  · simp [hn]

/-- Exact coefficient formula for the flat Laplacian residual of the cut-off
Poisson profile.  In particular, no second derivative of the Poisson profile
remains on the right-hand side. -/
theorem cutoffPoissonCoeff_flatLaplacian_residual
    {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (n : ℤ) (t : ℝ) :
    deriv (deriv (cutoffPoissonCoeff ha f k n)) t -
        ((n : ℝ) ^ 2 : ℝ) • cutoffPoissonCoeff ha f k n t =
      (collarCutoffSecondDeriv ha t : ℂ) * poissonCoeff f k n t +
        2 * (collarCutoffDeriv ha t : ℂ) *
          ((-poissonRate n : ℝ) • poissonCoeff f k n t) +
        cutoffPoissonCoeff ha f k n t := by
  rw [congrFun (cutoffPoissonCoeff_second_deriv ha f k n) t]
  unfold cutoffPoissonCoeff
  simp only [Complex.real_smul]
  push_cast
  ring_nf
  have hrate := congrArg (fun x : ℝ ↦ (x : ℂ)) (poissonRate_sq n)
  push_cast at hrate
  rw [hrate]
  ring

/-- The cancellation survives the symmetric finite Fourier truncation used by
the genuine smooth collar approximants. -/
theorem finiteCutoffPoissonCoeff_flatLaplacian_residual
    {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ) (n : ℤ) (t : ℝ) :
    deriv (deriv (finiteCutoffPoissonCoeff ha f k N n)) t -
        ((n : ℝ) ^ 2 : ℝ) • finiteCutoffPoissonCoeff ha f k N n t =
      if n ∈ ProductCollarFinitePoissonField.frequencyWindow N then
        (collarCutoffSecondDeriv ha t : ℂ) * poissonCoeff f k n t +
          2 * (collarCutoffDeriv ha t : ℂ) *
            ((-poissonRate n : ℝ) • poissonCoeff f k n t) +
          cutoffPoissonCoeff ha f k n t
      else 0 := by
  by_cases hn : n ∈ ProductCollarFinitePoissonField.frequencyWindow N
  · rw [finiteCutoffPoissonCoeff_second_deriv]
    simp only [hn, ↓reduceIte, finiteCutoffPoissonCoeff]
    exact cutoffPoissonCoeff_flatLaplacian_residual ha f k n t
  · rw [finiteCutoffPoissonCoeff_second_deriv]
    simp [finiteCutoffPoissonCoeff, hn]

end SteklovLean.ProductCollarPoissonCutoffResidual

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarPoissonCutoffResidual.cutoffPoissonCoeff_flatLaplacian_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffResidual.cutoffPoissonCoeff_flatLaplacian_residual

/-- info: 'SteklovLean.ProductCollarPoissonCutoffResidual.neg_deriv_finiteCutoffPoissonCoeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffResidual.neg_deriv_finiteCutoffPoissonCoeff_zero

/-- info: 'SteklovLean.ProductCollarPoissonCutoffResidual.finiteCutoffPoissonCoeff_flatLaplacian_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonCutoffResidual.finiteCutoffPoissonCoeff_flatLaplacian_residual

end AxiomCheck
