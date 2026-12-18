module

public import SteklovLean.LinearWeakHarmonicTransport
public import SteklovLean.BasisPairJacobian
public import Mathlib.Analysis.InnerProductSpace.Laplacian

@[expose] public section

/-! # Actual Euclidean weak harmonic data from the normed coordinate pair

The linear identification is built from the standard orthonormal basis.
Its true Haar factor is handled by the proved transport theorem. The final
scalar identity uses Mathlib's Euclidean Laplacian, with actual integrability.
-/

noncomputable section
open MeasureTheory Set Filter Module
open scoped ContDiff Topology BigOperators Laplacian Matrix
namespace SteklovLean.EuclideanWeakHarmonic
open WeakDeriv

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "o" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The actual linear change from the default normed pair to the Euclidean plane. -/
def fromPair : (ℝ × ℝ) ≃L[ℝ] P := (BasisPairJacobian.toPair (o).toBasis).symm

/-- The two literal pair directions become the standard orthonormal basis. -/
theorem fromPair_axis (i : Fin 2) :
    fromPair (if i = 0 then (1, 0) else (0, 1)) = o i := by
  apply (BasisPairJacobian.toPair (o).toBasis).injective
  fin_cases i <;> simp [fromPair, BasisPairJacobian.toPair_apply]

private theorem laplacian_test_eq {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : P) :
    (Δ φ) x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ φ y (o i)) x (o i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ o]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  have hD : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hd := (ContinuousLinearMap.apply ℝ ℝ (o i)).hasFDerivAt.comp x
    (hD.differentiable (by simp) x).hasFDerivAt
  exact (congrArg (fun D : P →L[ℝ] ℝ ↦ D (o i)) hd.fderiv).symm

/-- All original local weak directions and L2 slots transport to the genuine
Euclidean plane; the original harmonic identity yields the scalar Laplace-test
identity there without assuming a volume-preserving identification. -/
theorem weak_graph_and_laplacian {f : (ℝ × ℝ) → ℝ}
    {d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (H : ∀ w, HasWeakLineDerivAtOnLocallyL2 volume f (d w) w U)
    (hh : ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun y ↦ d (1, 0) y * fderiv ℝ φ y (1, 0) +
        d (0, 1) y * fderiv ℝ φ y (0, 1)) ∧
      (∫ y, d (1, 0) y * fderiv ℝ φ y (1, 0) + d (0, 1) y * fderiv ℝ φ y (0, 1)) = 0) :
    (∀ w : P, HasWeakLineDerivAtOnLocallyL2 volume (f ∘ fromPair.symm)
      (d (fromPair.symm w) ∘ fromPair.symm) w (fromPair '' U)) ∧
    (∀ φ : P → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ fromPair '' U →
      Integrable (fun y ↦ ∑ i, d (fromPair.symm (o i)) (fromPair.symm y) * fderiv ℝ φ y (o i)) ∧
      (∫ y, ∑ i, d (fromPair.symm (o i)) (fromPair.symm y) * fderiv ℝ φ y (o i)) = 0) ∧
    ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ fromPair '' U →
      Integrable (fun y ↦ f (fromPair.symm y) * (Δ φ) y) ∧
      (∫ y, f (fromPair.symm y) * (Δ φ) y) = 0 := by
  have hw (w : P) := LinearWeakHarmonicTransport.weak_graph volume volume fromPair
    (H (fromPair.symm w))
  simp only [fromPair.apply_symm_apply] at hw
  have haxis (i : Fin 2) : fromPair.symm (o i) = if i = 0 then (1, 0) else (0, 1) := by
    have h := congrArg fromPair.symm (fromPair_axis i)
    simpa only [fromPair.symm_apply_apply] using h.symm
  have hsource : ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun y ↦ ∑ i, d (fromPair.symm (o i)) y * fderiv ℝ φ y (fromPair.symm (o i))) ∧
      (∫ y, ∑ i, d (fromPair.symm (o i)) y * fderiv ℝ φ y (fromPair.symm (o i))) = 0 := by
    simpa only [Fin.sum_univ_two, haxis, ite_true, Fin.reduceEq, ite_false] using hh
  have hg := LinearWeakHarmonicTransport.gradient_identity volume volume fromPair hsource
  simp only [fromPair.apply_symm_apply] at hg
  refine ⟨hw, hg, ?_⟩
  intro φ hφ hφc hφU
  have hs := WeakHarmonicScalarTests.scalar_identity (fromPair.toHomeomorph.isOpenMap _ hU)
    (fun i ↦ hw (o i)) (fun φ hφ hφc hφU ↦ (hg φ hφ hφc hφU).2) hφ hφc hφU
  simpa only [Function.comp_apply, laplacian_test_eq hφ] using hs

end SteklovLean.EuclideanWeakHarmonic

/-- info: 'SteklovLean.EuclideanWeakHarmonic.fromPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanWeakHarmonic.fromPair

/-- info: 'SteklovLean.EuclideanWeakHarmonic.fromPair_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanWeakHarmonic.fromPair_axis

/-- info: 'SteklovLean.EuclideanWeakHarmonic.weak_graph_and_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanWeakHarmonic.weak_graph_and_laplacian
