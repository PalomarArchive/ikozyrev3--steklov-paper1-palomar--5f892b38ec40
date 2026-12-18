module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CompactSupportFourierOperator
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-!
# The finite H¹-frequency measure on a closed ball

The low-frequency part of the Bessel `H¹` norm is ordinary `L²` for the measure with density
`1 + ‖ξ‖²` on a closed frequency ball.  This file constructs that measure on the ball subtype,
proves it finite, and instantiates the compact-support Fourier operator with this exact target.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal

namespace SteklovLean.FrequencyBallH1Measure

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The closed frequency ball, regarded as a compact parameter type. -/
abbrev Ball (S : ℝ) := {ξ : V // ξ ∈ closedBall (0 : V) S}

noncomputable instance (S : ℝ) : CompactSpace (Ball V S) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V) S)

/-- The continuous inclusion of the frequency ball into the ambient frequency space. -/
def inclusion (S : ℝ) : C(Ball V S, V) := ⟨Subtype.val, continuous_subtype_val⟩

theorem inclusion_lipschitz (S : ℝ) : LipschitzWith 1 (inclusion V S) :=
  LipschitzWith.subtype_val _

/-- Ambient volume pulled back to the closed-ball subtype. -/
def ballVolume (S : ℝ) : Measure (Ball V S) := Measure.comap Subtype.val volume

noncomputable instance (S : ℝ) : IsFiniteMeasure (ballVolume V S) where
  measure_univ_lt_top := by
    rw [ballVolume, comap_subtype_coe_apply measurableSet_closedBall]
    rw [image_univ, Subtype.range_val]
    exact (isCompact_closedBall (0 : V) S).measure_lt_top (μ := (volume : Measure V))

/-- The real Bessel `H¹` weight on the frequency ball. -/
def weight (S : ℝ) : Ball V S →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ ↦ 1 + ‖(ξ : V)‖ ^ 2) (by fun_prop) (1 + (max S 0) ^ 2) (fun ξ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      have hξ : ‖(ξ : V)‖ ≤ S := by
        have hx := ξ.property
        rw [mem_closedBall, dist_zero_right] at hx
        exact hx
      have hS : S ≤ max S 0 := le_max_left _ _
      nlinarith [norm_nonneg (ξ : V)])

/-- The finite measure whose `L²` norm is the low-frequency Bessel `H¹` norm. -/
def measure (S : ℝ) : Measure (Ball V S) :=
  (ballVolume V S).withDensity (fun ξ ↦ ENNReal.ofReal (weight V S ξ))

noncomputable instance (S : ℝ) : IsFiniteMeasure (measure V S) := by
  apply isFiniteMeasure_withDensity_ofReal
  exact ((weight V S).integrable (ballVolume V S)).2

/-- Integration against `measure` is exactly integration with the Bessel `H¹` density. -/
theorem lintegral_measure_eq (S : ℝ) (g : Ball V S → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ξ, g ξ ∂measure V S) =
      ∫⁻ ξ, ENNReal.ofReal (1 + ‖(ξ : V)‖ ^ 2) * g ξ ∂ballVolume V S := by
  rw [measure, lintegral_withDensity_eq_lintegral_mul]
  · rfl
  · fun_prop
  · exact hg

variable {V}

/-- Compactly supported spatial `L²` data have a compact Fourier image in the exact weighted
low-frequency `H¹` space on every closed frequency ball. -/
theorem isCompactOperator_weightedBall
    {K : Set V} (hK : MeasurableSet K) [IsFiniteMeasure (volume.restrict K)]
    (S : ℝ) {R : ℝ} (hR : 0 ≤ R) (hKR : ∀ x ∈ K, ‖x‖ ≤ R) :
    IsCompactOperator
      (CompactSupportFourierOperator.lowFrequencyLpOperator hK (measure V S) (inclusion V S)) :=
  CompactSupportFourierOperator.isCompactOperator_lowFrequencyLp hK (measure V S)
    (inclusion V S) (inclusion_lipschitz V S) hR hKR

end SteklovLean.FrequencyBallH1Measure

section AxiomCheck

/-- info: 'SteklovLean.FrequencyBallH1Measure.isCompactOperator_weightedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrequencyBallH1Measure.isCompactOperator_weightedBall

/-- info: 'SteklovLean.FrequencyBallH1Measure.lintegral_measure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrequencyBallH1Measure.lintegral_measure_eq

end AxiomCheck
