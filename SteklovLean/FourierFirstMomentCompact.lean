module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.BoundedLipschitzCompact
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Low-frequency compactness from a bounded first moment

An integrable function with finite first spatial moment has a Lipschitz Fourier transform.  This is
the quantitative input for Arzelà--Ascoli on a compact frequency ball.
-/

open MeasureTheory Metric Set
open scoped BoundedContinuousFunction FourierTransform Real RealInnerProductSpace Topology

noncomputable section

namespace SteklovLean.FourierFirstMomentCompact

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Integrable functions with bounded `L¹` norm and bounded first spatial moment. -/
def admissible (B D : ℝ) : Set (Lp (α := V) ℂ 1) :=
  {f | ‖f‖ ≤ B ∧ Integrable (fun v : V ↦ ‖v‖ * ‖f v‖) ∧
    (∫ v : V, ‖v‖ * ‖f v‖) ≤ D}

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- Restriction of the continuous Fourier transform to a compact frequency parameter space. -/
def restrictedFourier (j : C(X, V)) (f : Lp (α := V) ℂ 1) : X →ᵇ ℂ :=
  (Real.Lp.fourierTransform f).compContinuous j

/-- The derivative of the Fourier transform is controlled by the first spatial moment. -/
theorem norm_fderiv_fourier_le (f : Lp (α := V) ℂ 1)
    (hmom : Integrable (fun v : V ↦ ‖v‖ * ‖f v‖)) (w : V) :
    ‖fderiv ℝ (𝓕 (f : V → ℂ)) w‖ ≤
      2 * π * ∫ v : V, ‖v‖ * ‖f v‖ := by
  change ‖fderiv ℝ (VectorFourier.fourierIntegral 𝐞 volume
    (innerSL ℝ).toLinearMap₁₂ (f : V → ℂ)) w‖ ≤ _
  rw [VectorFourier.fderiv_fourierIntegral (innerSL ℝ) (L1.integrable_coeFn f) hmom]
  calc
    ‖𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) (f : V → ℂ)) w‖ ≤
        ∫ v : V, ‖VectorFourier.fourierSMulRight (innerSL ℝ) (f : V → ℂ) v‖ :=
      by
        change ‖VectorFourier.fourierIntegral Real.fourierChar volume
          (innerSL ℝ).toLinearMap₁₂
          (VectorFourier.fourierSMulRight (innerSL ℝ) (f : V → ℂ)) w‖ ≤ _
        exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
          (innerSL ℝ).toLinearMap₁₂
          (VectorFourier.fourierSMulRight (innerSL ℝ) (f : V → ℂ)) w
    _ ≤ ∫ v : V, 2 * π * ‖v‖ * ‖f v‖ := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _)
      · simpa only [mul_assoc] using hmom.const_mul (2 * π)
      · filter_upwards with v
        calc
          ‖VectorFourier.fourierSMulRight (innerSL ℝ) (f : V → ℂ) v‖ ≤
              2 * π * ‖innerSL ℝ (E := V)‖ * ‖v‖ * ‖f v‖ :=
            VectorFourier.norm_fourierSMulRight_le _ _ _
          _ ≤ 2 * π * ‖v‖ * ‖f v‖ := by
            have hc : 0 ≤ 2 * π := by positivity
            have hv : 0 ≤ ‖v‖ * ‖f v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
            calc
              2 * π * ‖innerSL ℝ (E := V)‖ * ‖v‖ * ‖f v‖ =
                  (2 * π * ‖innerSL ℝ (E := V)‖) * (‖v‖ * ‖f v‖) := by ring
              _ ≤ (2 * π * 1) * (‖v‖ * ‖f v‖) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (norm_innerSL_le ℝ) hc) hv
              _ = 2 * π * ‖v‖ * ‖f v‖ := by ring
    _ = 2 * π * ∫ v : V, ‖v‖ * ‖f v‖ := by
      rw [← integral_const_mul]
      congr 1
      funext v
      ring

/-- A finite first moment makes the Fourier transform globally Lipschitz. -/
theorem fourier_lipschitzWith (f : Lp (α := V) ℂ 1)
    (hmom : Integrable (fun v : V ↦ ‖v‖ * ‖f v‖)) :
    LipschitzWith (Real.toNNReal (2 * π * (∫ v : V, ‖v‖ * ‖f v‖)))
      (𝓕 (f : V → ℂ)) := by
  have hmoment_nonneg : 0 ≤ ∫ v : V, ‖v‖ * ‖f v‖ :=
    integral_nonneg (fun v : V ↦ mul_nonneg (norm_nonneg v) (norm_nonneg (f v)))
  have hconstant_nonneg : 0 ≤ 2 * π * ∫ v : V, ‖v‖ * ‖f v‖ := by positivity
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · exact VectorFourier.differentiable_fourierIntegral (innerSL ℝ) (L1.integrable_coeFn f) hmom
  · intro w
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hconstant_nonneg]
    exact norm_fderiv_fourier_le f hmom w

/-- Fourier transforms with uniformly bounded `L¹` norm and first moment are relatively compact
after restriction to a compact frequency space by a `1`-Lipschitz parametrization. -/
theorem isCompact_closure_restrictedFourier (j : C(X, V)) (hj : LipschitzWith 1 j)
    (B D : ℝ) :
    IsCompact (closure (restrictedFourier j '' admissible (V := V) B D)) := by
  have hsubset : restrictedFourier j '' admissible (V := V) B D ⊆
      SteklovLean.BoundedLipschitzCompact.family (X := X) (F := ℂ) B (2 * π * D) := by
    rintro g ⟨f, hf, rfl⟩
    refine ⟨?_, ?_⟩
    · calc
        ‖restrictedFourier j f‖ ≤ ‖Real.Lp.fourierTransform f‖ :=
          BoundedContinuousFunction.norm_compContinuous_le _ _
        _ ≤ ‖f‖ := by
          rw [BoundedContinuousFunction.norm_le (norm_nonneg f)]
          intro w
          rw [Real.Lp.fourierTransform_apply, Real.fourier_eq]
          calc
            ‖∫ v : V, 𝐞 (-⟪v, w⟫) • f v‖ ≤
                ∫ v : V, ‖𝐞 (-⟪v, w⟫) • f v‖ := norm_integral_le_integral_norm _
            _ = ∫ v : V, ‖f v‖ := by simp_rw [Circle.norm_smul]
            _ = ‖f‖ := (L1.norm_eq_integral_norm f).symm
        _ ≤ B := hf.1
    · have hcomp := (fourier_lipschitzWith f hf.2.1).comp hj
      have hmoment_nonneg : 0 ≤ ∫ v : V, ‖v‖ * ‖f v‖ :=
        integral_nonneg (fun v : V ↦ mul_nonneg (norm_nonneg v) (norm_nonneg (f v)))
      apply hcomp.weaken
      rw [mul_one, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (le_max_right (2 * π * D) 0)]
      exact (mul_le_mul_of_nonneg_left hf.2.2 (by positivity)).trans
        (le_max_left (2 * π * D) 0)
  exact (SteklovLean.BoundedLipschitzCompact.isCompact_closure_family
    (X := X) (F := ℂ) B (2 * π * D)).of_isClosed_subset isClosed_closure
      (closure_minimal (hsubset.trans subset_closure) isClosed_closure)

end SteklovLean.FourierFirstMomentCompact

section AxiomCheck

/-- info: 'SteklovLean.FourierFirstMomentCompact.fourier_lipschitzWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FourierFirstMomentCompact.fourier_lipschitzWith

/-- info: 'SteklovLean.FourierFirstMomentCompact.isCompact_closure_restrictedFourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FourierFirstMomentCompact.isCompact_closure_restrictedFourier

end AxiomCheck
