module

public import SteklovLean.WeakC1Tests

@[expose] public section

/-! # Scalar second-test identity from an actual weak harmonic gradient

The original weak first derivatives move the derivatives onto the test. Both
second-test pairings are integrable by compact-local L2, not just formal total
integral equalities. The directions need not be an orthonormal basis here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators
namespace SteklovLean.WeakHarmonicScalarTests
open WeakDeriv EuclideanClosable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The scalar Laplace-test identity follows from the original first weak
graph and harmonic gradient identity, with no classical scalar derivative. -/
theorem scalar_identity {f : E → ℝ} {g : Fin 2 → E → ℝ} {v : Fin 2 → E} {U : Set E}
    (hU : IsOpen U) (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 μ f (g i) (v i) U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (v i) ∂μ) = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x ↦ f x * ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ φ y (v i)) x (v i)) μ ∧
      (∫ x, f x * ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ φ y (v i)) x (v i) ∂μ) = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hd (i : Fin 2) : ContDiff ℝ 1 (fun y ↦ fderiv ℝ φ y (v i)) :=
    (contDiff_fderiv_apply hφ (v i)).of_le (by simp)
  have hc (i : Fin 2) := hasCompactSupport_fderiv_apply hφc (v i)
  have hs (i : Fin 2) := (tsupport_fderiv_apply_subset (φ := φ) (v i)).trans hφU
  have hi (i : Fin 2) := WeakC1Tests.integrable_mul_fderiv_test (v i)
    ((H i).2 (tsupport φ) hφc hφU).1 (hd i) (hc i) (tsupport_fderiv_apply_subset (v i))
  have hg (i : Fin 2) := WeakC1Tests.integrable_mul_fderiv_test (v i)
    ((H i).2 (tsupport φ) hφc hφU).2 hφ1 hφc Subset.rfl
  have he (i : Fin 2) := WeakC1Tests.weak_identity (H i) hU (hd i) (hc i) (hs i)
  have hh' := hh φ hφ1 hφc hφU
  simp only [Fin.sum_univ_two, mul_add] at hh' ⊢
  refine ⟨(hi 0).add (hi 1), ?_⟩
  rw [integral_add (hi 0) (hi 1), he 0, he 1]
  rw [integral_add (hg 0) (hg 1)] at hh'
  linarith

end SteklovLean.WeakHarmonicScalarTests

/-- info: 'SteklovLean.WeakHarmonicScalarTests.scalar_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakHarmonicScalarTests.scalar_identity
