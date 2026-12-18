module

public import SteklovLean.ConformalBoundarySobolevPresentation

@[expose] public section

/-! # Compare physical H¹ presentations by their actual coordinate readings

This comparison uses a physical L² isometry and literal equality of chart
points and partition weights. Neither H¹ membership nor domain equality is
assumed. Geometric filling constructions supply these equalities separately.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalSobolevReadingComparison
open ConformalBoundarySobolevPresentation
variable {M N : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [ChartedSpace (EuclideanHalfSpace 2) N]
  (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
  (e : Model2 ≃L[ℝ] Model2) (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
  [IsManifold I ∞ M] [IsManifold I ∞ N]
  (ν : Measure M) (μ : Measure N)
  (A : Presentation I e hI ν) (B : Presentation I e hI μ)
  (f : M → N) (U : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 ν)
  (hU : ∀ v : Lp ℝ 2 μ, (U v : M → ℝ) =ᵐ[ν] (v : N → ℝ) ∘ f)
  (index : Fin A.size ≃ Fin B.size)
  (hpoint : ∀ i θ, B.point (index i) θ = f (A.point i θ))
  (hweight : ∀ i θ, A.weight i θ = B.weight (index i) θ)

include hU hpoint hweight

/-- The local fields coincide as actual circle L² classes. -/
theorem localize_eq (v : Lp ℝ 2 μ) (i : Fin A.size) :
    A.localize (U v) i = B.localize v (index i) := by
  apply Lp.ext
  have ha := A.reading (U v) ((v : N → ℝ) ∘ f) (hU v) i
  have hb := B.reading v (v : N → ℝ) Filter.EventuallyEq.rfl (index i)
  filter_upwards [ha, hb] with θ ha hb
  rw [ha, hb, hpoint, hweight]
  rfl

/-- The genuine independent Fourier H¹ conditions are equivalent under the
physical isometry; the equivalence covers every local patch in both systems. -/
theorem isH1_iff (v : Lp ℝ 2 μ) : A.IsH1 (U v) ↔ B.IsH1 v := by
  constructor
  · intro h j
    obtain ⟨i, rfl⟩ := index.surjective j
    obtain ⟨a, ha⟩ := h i
    exact ⟨a, ha.trans (localize_eq I e hI ν μ A B f U hU index hpoint hweight v i)⟩
  · intro h i
    obtain ⟨a, ha⟩ := h (index i)
    exact ⟨a, ha.trans (localize_eq I e hI ν μ A B f U hU index hpoint hweight v i).symm⟩

/-- On the original physical space this compares H¹ with the inverse image
under the physical isometry. -/
theorem isH1_symm_iff (x : Lp ℝ 2 ν) : A.IsH1 x ↔ B.IsH1 (U.symm x) := by
  simpa only [U.apply_symm_apply] using
    isH1_iff I e hI ν μ A B f U hU index hpoint hweight (U.symm x)

end SteklovLean.ConformalSobolevReadingComparison

/-- info: 'SteklovLean.ConformalSobolevReadingComparison.isH1_symm_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSobolevReadingComparison.isH1_symm_iff
