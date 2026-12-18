module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.FiniteMeasureL2ToL1
public import SteklovLean.RestrictedLpZeroExtension
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# From restricted L² to compactly supported global L¹

On a finite-measure set, first include `L²` into `L¹` and then extend by zero.  The resulting
continuous linear operator is the spatial input required by the low-frequency Fourier compactness
theorem.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SteklovLean.CompactSupportL2ToL1

variable {α 𝕜 F : Type*} [MeasurableSpace α] [NormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] (μ : Measure α) {K : Set α}
  (hK : MeasurableSet K) [IsFiniteMeasure (μ.restrict K)]

/-- Include a restricted `L²` class into restricted `L¹`, then extend it by zero. -/
def compactSupport : Lp F 2 (μ.restrict K) →L[𝕜] Lp F 1 μ :=
  (RestrictedLpZeroExtension.zeroExtension (𝕜 := 𝕜) (p := 1) μ hK).toContinuousLinearMap.comp
    (FiniteMeasureL2ToL1.inclusion (𝕜 := 𝕜) (E := F) (μ.restrict K))

/-- The global class produced by `compactSupport` is the indicator of its restricted `L¹`
representative. -/
theorem compactSupport_coe_ae (f : Lp F 2 (μ.restrict K)) :
    (compactSupport (𝕜 := 𝕜) (F := F) μ hK f : α → F) =ᵐ[μ]
      K.indicator (FiniteMeasureL2ToL1.inclusion (𝕜 := 𝕜) (E := F) (μ.restrict K) f : α → F) :=
  RestrictedLpZeroExtension.zeroExtension_coe_ae (𝕜 := 𝕜) (p := 1) μ hK _
    Filter.EventuallyEq.rfl

/-- The finite-measure Hölder bound survives zero extension unchanged. -/
theorem norm_compactSupport_le (f : Lp F 2 (μ.restrict K)) :
    ‖compactSupport (𝕜 := 𝕜) (F := F) μ hK f‖ ≤
      ENNReal.toReal ((μ.restrict K) Set.univ ^ (1 / 2 : ℝ)) * ‖f‖ := by
  change ‖RestrictedLpZeroExtension.zeroExtension (𝕜 := 𝕜) (p := 1) μ hK
      (FiniteMeasureL2ToL1.inclusion (𝕜 := 𝕜) (E := F) (μ.restrict K) f)‖ ≤ _
  rw [RestrictedLpZeroExtension.norm_zeroExtension]
  exact FiniteMeasureL2ToL1.norm_inclusionLinear_le (𝕜 := 𝕜) (μ.restrict K) f

end SteklovLean.CompactSupportL2ToL1

namespace SteklovLean.CompactSupportL2ToL1

section Moment

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {K : Set V} (hK : MeasurableSet K) [IsFiniteMeasure (volume.restrict K)]
  {R : ℝ} (hKR : ∀ x ∈ K, ‖x‖ ≤ R)

include hKR

private theorem moment_ae_le (f : Lp ℂ 2 (volume.restrict K)) :
    (fun x : V ↦ ‖x‖ * ‖compactSupport (𝕜 := ℂ) volume hK f x‖) ≤ᵐ[volume]
      (fun x : V ↦ R * ‖compactSupport (𝕜 := ℂ) volume hK f x‖) := by
  filter_upwards [compactSupport_coe_ae (𝕜 := ℂ) volume hK f] with x hx
  by_cases hxK : x ∈ K
  · exact mul_le_mul_of_nonneg_right (hKR x hxK) (norm_nonneg _)
  · have hzero : compactSupport (𝕜 := ℂ) volume hK f x = 0 := by
      rw [hx, indicator_of_notMem hxK]
    simp [hzero]

/-- Compact spatial support and an `L¹` class imply integrability of the first moment. -/
theorem integrable_moment_compactSupport (f : Lp ℂ 2 (volume.restrict K)) :
    Integrable (fun x : V ↦ ‖x‖ * ‖compactSupport (𝕜 := ℂ) volume hK f x‖) := by
  apply ((L1.integrable_coeFn (compactSupport (𝕜 := ℂ) volume hK f)).norm.const_mul R).mono'
  · exact continuous_norm.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (compactSupport (𝕜 := ℂ) volume hK f)).norm
  · filter_upwards [moment_ae_le hK hKR f] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg _))]
    exact hx

/-- The first moment of the global zero extension is bounded by the support radius times its
`L¹` norm. -/
theorem integral_moment_compactSupport_le (f : Lp ℂ 2 (volume.restrict K)) :
    (∫ x : V, ‖x‖ * ‖compactSupport (𝕜 := ℂ) volume hK f x‖) ≤
      R * ‖compactSupport (𝕜 := ℂ) volume hK f‖ := by
  calc
    (∫ x : V, ‖x‖ * ‖compactSupport (𝕜 := ℂ) volume hK f x‖) ≤
        ∫ x : V, R * ‖compactSupport (𝕜 := ℂ) volume hK f x‖ := by
      apply integral_mono_of_nonneg
      · filter_upwards with x
        exact mul_nonneg (norm_nonneg x) (norm_nonneg _)
      · exact (L1.integrable_coeFn (compactSupport (𝕜 := ℂ) volume hK f)).norm.const_mul R
      · exact moment_ae_le hK hKR f
    _ = R * ‖compactSupport (𝕜 := ℂ) volume hK f‖ := by
      rw [integral_const_mul, L1.norm_eq_integral_norm]

end Moment

end SteklovLean.CompactSupportL2ToL1

section AxiomCheck

/-- info: 'SteklovLean.CompactSupportL2ToL1.compactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportL2ToL1.compactSupport

/-- info: 'SteklovLean.CompactSupportL2ToL1.compactSupport_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportL2ToL1.compactSupport_coe_ae

/-- info: 'SteklovLean.CompactSupportL2ToL1.norm_compactSupport_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportL2ToL1.norm_compactSupport_le

/-- info: 'SteklovLean.CompactSupportL2ToL1.integrable_moment_compactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportL2ToL1.integrable_moment_compactSupport

/-- info: 'SteklovLean.CompactSupportL2ToL1.integral_moment_compactSupport_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportL2ToL1.integral_moment_compactSupport_le

end AxiomCheck
