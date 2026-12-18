module

public import SteklovLean.RiemannianConnectionCoefficientBounds
public import SteklovLean.PhysicalHessianNormComparison

@[expose] public section

/-!
# Compact intrinsic Hessian norm bounds from coordinate coefficients

This module combines the four compact frame-reading estimates for the actual
intrinsic Levi--Civita connection with the arbitrary-metric Hilbert--Schmidt
frame comparison.
-/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Module
open scoped ContDiff Manifold Topology ENNReal BigOperators RealInnerProductSpace

namespace SteklovLean.RiemannianHessianNormCoefficientBounds

open GenuineWeakW22 InvariantWeakW22 ConnectionCompatibleWeakW22
open RiemannianConnectionCoefficientBounds
open InvariantWeakCoefficientBounds

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)

/-- On a compact part of one atlas patch, the intrinsic Hilbert--Schmidt
Hessian norm is controlled by all four raw ordered second coefficients and
the global gradient slot. -/
theorem exists_hessianNorm_L2_bound_by_rawSecond_on_compact
    (rho : M → ℝ) (delta : ℝ) (hE : finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I mu b rho delta hE A u →
      HasConnectionHessian I b (RiemannianChartHessian.coefficients I)
        (MS.mu2 I mu b rho delta) A u →
      weakLpTerm (invariantHessianNorm I hE u)
          ((MS.mu2 I mu b rho delta).restrict S) ≤
        C * (∑ i : Fin 2, ∑ j : Fin 2,
          weakLpTerm (u.rawSecondCoeff n i j)
            ((MS.mu2 I mu b rho delta).restrict S)) +
        D * weakLpTerm (invariantGradientNorm I u)
          ((MS.mu1 I mu b rho delta).restrict S) := by
  have hSext : S ⊆ (extChartAt I (A.centres n)).source :=
    hSA.trans (A.patch_subset_source n)
  have hSsource : S ⊆ (chartAt H (A.centres n)).source := by
    simpa only [extChartAt_source] using hSext
  obtain ⟨D00, hD00, h00⟩ :=
    exists_hessianFrame_L2_bound_by_rawSecond_on_compact
      I mu b rho delta hE hrho hpos A n 0 0 hS hSA
  obtain ⟨D01, hD01, h01⟩ :=
    exists_hessianFrame_L2_bound_by_rawSecond_on_compact
      I mu b rho delta hE hrho hpos A n 0 1 hS hSA
  obtain ⟨D10, hD10, h10⟩ :=
    exists_hessianFrame_L2_bound_by_rawSecond_on_compact
      I mu b rho delta hE hrho hpos A n 1 0 hS hSA
  obtain ⟨D11, hD11, h11⟩ :=
    exists_hessianFrame_L2_bound_by_rawSecond_on_compact
      I mu b rho delta hE hrho hpos A n 1 1 hS hSA
  obtain ⟨B, hB, hframe⟩ :=
    PhysicalHessianNormComparison.exists_weakLpTerm_le_four_frame
      I hE (A.centres n) b (MS.mu2 I mu b rho delta) hS hSsource
  let Dsum := D00 + D01 + D10 + D11
  refine ⟨B, B * Dsum, hB,
    mul_nonneg hB (add_nonneg (add_nonneg (add_nonneg hD00 hD01) hD10) hD11),
    fun u hu hconn ↦ ?_⟩
  have hmem : ∀ i j, MemLp
      (fun p ↦ u.hessian p
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace I (M := M)) (A.centres n)) b i p)
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace I (M := M)) (A.centres n)) b j p))
      2 ((MS.mu2 I mu b rho delta).restrict S) := by
    intro i j
    have hm := InducedLeviCoefficientBounds.hessianFrame_memLp_on_compact
      I mu b hu n i j hS hSA
    apply hm.ae_eq
    filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
    simp_rw [← chartFrameFib_basis_eq_frame I b (A.centres n) p (hSext hp)]
  have hp := hframe u.hessian hu.hessian_symmetric hmem hu.hessian_mem.aestronglyMeasurable.restrict
  have heq (i j : Fin 2) : weakLpTerm
      (fun p ↦ u.hessian p
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace I (M := M)) (A.centres n)) b i p)
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace I (M := M)) (A.centres n)) b j p))
      ((MS.mu2 I mu b rho delta).restrict S) =
      weakLpTerm
        (fun p ↦ u.hessian p (chartFrameFib I (A.centres n) p (b i))
          (chartFrameFib I (A.centres n) p (b j)))
        ((MS.mu2 I mu b rho delta).restrict S) := by
    unfold weakLpTerm
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hS.measurableSet] with p hpS
    simp_rw [← chartFrameFib_basis_eq_frame I b (A.centres n) p (hSext hpS)]
  simp only [Fin.sum_univ_two] at hp ⊢
  rw [heq 0 0, heq 0 1, heq 1 0, heq 1 1] at hp
  have hc := add_le_add (add_le_add (h00 u hu hconn) (h01 u hu hconn))
    (add_le_add (h10 u hu hconn) (h11 u hu hconn))
  apply hp.trans
  apply (mul_le_mul_of_nonneg_left hc hB).trans
  dsimp only [Dsum]
  ring_nf
  exact le_rfl

#print axioms exists_hessianNorm_L2_bound_by_rawSecond_on_compact

end SteklovLean.RiemannianHessianNormCoefficientBounds
