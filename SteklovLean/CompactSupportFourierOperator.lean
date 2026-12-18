module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CompactSupportL2ToL1
public import SteklovLean.FourierFirstMomentCompact
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section

/-!
# Compact low-frequency Fourier operator for a common spatial support

Restricted `L²` data are included into `L¹`, extended by zero, Fourier transformed, and restricted
to a compact frequency space.  A common bound on the spatial support turns the first moment
estimate into an Arzelà--Ascoli proof that this composed operator is compact.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped BoundedContinuousFunction

namespace SteklovLean.CompactSupportFourierOperator

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [PseudoMetricSpace X] [CompactSpace X] {K : Set V} (hK : MeasurableSet K)
  [IsFiniteMeasure (volume.restrict K)]

/-- The compact-support Fourier transform restricted to a compact frequency parameter space. -/
def lowFrequencyOperator (j : C(X, V)) :
    Lp ℂ 2 (volume.restrict K) →L[ℂ] X →ᵇ ℂ :=
  (BoundedContinuousFunction.compContinuousCLM ℂ ℂ j).comp
    ((Real.Lp.fourierTransformCLM V ℂ).comp
      (CompactSupportL2ToL1.compactSupport (𝕜 := ℂ) volume hK))

@[simp]
theorem lowFrequencyOperator_apply (j : C(X, V)) (f : Lp ℂ 2 (volume.restrict K)) :
    lowFrequencyOperator hK j f =
      FourierFirstMomentCompact.restrictedFourier j
        (CompactSupportL2ToL1.compactSupport (𝕜 := ℂ) volume hK f) := rfl

/-- The low-frequency Fourier operator for a common bounded spatial support is compact. -/
theorem isCompactOperator_lowFrequency (j : C(X, V)) (hj : LipschitzWith 1 j)
    {R : ℝ} (hR : 0 ≤ R) (hKR : ∀ x ∈ K, ‖x‖ ≤ R) :
    IsCompactOperator (lowFrequencyOperator hK j) := by
  let C : ℝ := ENNReal.toReal ((volume.restrict K) Set.univ ^ (1 / 2 : ℝ))
  change IsCompactOperator (lowFrequencyOperator hK j).toLinearMap
  rw [isCompactOperator_iff_image_ball_subset_compact
    (lowFrequencyOperator hK j).toLinearMap one_pos]
  refine ⟨closure (FourierFirstMomentCompact.restrictedFourier j ''
      FourierFirstMomentCompact.admissible (V := V) C (R * C)),
    FourierFirstMomentCompact.isCompact_closure_restrictedFourier j hj C (R * C), ?_⟩
  rintro g ⟨f, hf, rfl⟩
  apply subset_closure
  refine ⟨CompactSupportL2ToL1.compactSupport (𝕜 := ℂ) volume hK f, ?_, rfl⟩
  have hf_one : ‖f‖ ≤ 1 := by
    have hf' : ‖f‖ < 1 := by simpa [mem_ball, dist_zero_right] using hf
    exact hf'.le
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hnorm : ‖CompactSupportL2ToL1.compactSupport (𝕜 := ℂ) volume hK f‖ ≤ C :=
    (CompactSupportL2ToL1.norm_compactSupport_le (𝕜 := ℂ) volume hK f).trans
      (by simpa [C] using mul_le_mul_of_nonneg_left hf_one hC)
  refine ⟨hnorm, CompactSupportL2ToL1.integrable_moment_compactSupport hK hKR f, ?_⟩
  exact (CompactSupportL2ToL1.integral_moment_compactSupport_le hK hKR f).trans
    (mul_le_mul_of_nonneg_left hnorm hR)

section LpTarget

variable [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]

/-- The low-frequency operator followed by the canonical continuous inclusion from the uniform
norm into `L²` on a finite Borel measure. -/
def lowFrequencyLpOperator (j : C(X, V)) :
    Lp ℂ 2 (volume.restrict K) →L[ℂ] Lp ℂ 2 ν :=
  (BoundedContinuousFunction.toLp (E := ℂ) 2 ν ℂ).comp (lowFrequencyOperator hK j)

/-- Compactness persists when the uniform low-frequency target is read in finite-measure `L²`. -/
theorem isCompactOperator_lowFrequencyLp (j : C(X, V)) (hj : LipschitzWith 1 j)
    {R : ℝ} (hR : 0 ≤ R) (hKR : ∀ x ∈ K, ‖x‖ ≤ R) :
    IsCompactOperator (lowFrequencyLpOperator hK ν j) := by
  change IsCompactOperator
    ((BoundedContinuousFunction.toLp (E := ℂ) 2 ν ℂ).comp (lowFrequencyOperator hK j)).toLinearMap
  exact (isCompactOperator_lowFrequency hK j hj hR hKR).clm_comp
    (BoundedContinuousFunction.toLp (E := ℂ) 2 ν ℂ)

end LpTarget

end SteklovLean.CompactSupportFourierOperator

section AxiomCheck

/-- info: 'SteklovLean.CompactSupportFourierOperator.isCompactOperator_lowFrequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportFourierOperator.isCompactOperator_lowFrequency

/-- info: 'SteklovLean.CompactSupportFourierOperator.isCompactOperator_lowFrequencyLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportFourierOperator.isCompactOperator_lowFrequencyLp

end AxiomCheck
