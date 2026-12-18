module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.LpMeasureRestriction
public import SteklovLean.RestrictedLpZeroExtension

@[expose] public section

/-!
# Splitting an Lp norm across a measurable set

Restriction to a measurable set and to its complement reconstructs the original class after zero
extension.  The norm is therefore bounded by the sum of the two restricted norms.  This is the
low-frequency plus tail estimate used in the compactness gluing argument.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SteklovLean.LpMeasureSplit

variable {α 𝕜 E : Type*} [MeasurableSpace α] [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (μ : Measure α) {K : Set α} (hK : MeasurableSet K)

/-- The original class is the sum of the zero-extended restrictions to `K` and `Kᶜ`. -/
theorem zeroExtension_add_compl (f : Lp E p μ) :
    RestrictedLpZeroExtension.zeroExtension (𝕜 := 𝕜) μ hK
        (LpMeasureRestriction.continuous (𝕜 := 𝕜) (E := E) (p := p)
          (Measure.restrict_le_self : μ.restrict K ≤ μ) f) +
      RestrictedLpZeroExtension.zeroExtension (𝕜 := 𝕜) μ hK.compl
        (LpMeasureRestriction.continuous (𝕜 := 𝕜) (E := E) (p := p)
          (Measure.restrict_le_self : μ.restrict Kᶜ ≤ μ) f) = f := by
  apply Lp.ext
  let rK := LpMeasureRestriction.continuous (𝕜 := 𝕜) (E := E) (p := p)
    (Measure.restrict_le_self : μ.restrict K ≤ μ) f
  let rC := LpMeasureRestriction.continuous (𝕜 := 𝕜) (E := E) (p := p)
    (Measure.restrict_le_self : μ.restrict Kᶜ ≤ μ) f
  have hrK : (rK : α → E) =ᵐ[μ.restrict K] (f : α → E) :=
    LpMeasureRestriction.continuous_coe_ae (𝕜 := 𝕜)
      (Measure.restrict_le_self : μ.restrict K ≤ μ) f
  have hrC : (rC : α → E) =ᵐ[μ.restrict Kᶜ] (f : α → E) :=
    LpMeasureRestriction.continuous_coe_ae (𝕜 := 𝕜)
      (Measure.restrict_le_self : μ.restrict Kᶜ ≤ μ) f
  filter_upwards [RestrictedLpZeroExtension.zeroExtension_coe_ae
      (𝕜 := 𝕜) μ hK rK hrK,
    RestrictedLpZeroExtension.zeroExtension_coe_ae
      (𝕜 := 𝕜) μ hK.compl rC hrC,
    Lp.coeFn_add
      (RestrictedLpZeroExtension.zeroExtension (𝕜 := 𝕜) μ hK rK)
      (RestrictedLpZeroExtension.zeroExtension (𝕜 := 𝕜) μ hK.compl rC)]
      with x hxK hxC hadd
  rw [hadd]
  change
    (RestrictedLpZeroExtension.zeroExtension (𝕜 := 𝕜) μ hK rK : α → E) x +
      (RestrictedLpZeroExtension.zeroExtension (𝕜 := 𝕜) μ hK.compl rC : α → E) x =
        (f : α → E) x
  rw [hxK, hxC]
  by_cases hx : x ∈ K <;> simp [hx]

include hK

/-- The full `Lᵖ` norm is at most the sum of its part on `K` and its part on `Kᶜ`. -/
theorem norm_le_restriction_add_compl (f : Lp E p μ) :
    ‖f‖ ≤
      ‖LpMeasureRestriction.continuous (𝕜 := 𝕜) (E := E) (p := p)
        (Measure.restrict_le_self : μ.restrict K ≤ μ) f‖ +
      ‖LpMeasureRestriction.continuous (𝕜 := 𝕜) (E := E) (p := p)
        (Measure.restrict_le_self : μ.restrict Kᶜ ≤ μ) f‖ := by
  let rK := LpMeasureRestriction.continuous (𝕜 := 𝕜) (E := E) (p := p)
    (Measure.restrict_le_self : μ.restrict K ≤ μ) f
  let rC := LpMeasureRestriction.continuous (𝕜 := 𝕜) (E := E) (p := p)
    (Measure.restrict_le_self : μ.restrict Kᶜ ≤ μ) f
  calc
    ‖f‖ = ‖RestrictedLpZeroExtension.zeroExtension (𝕜 := 𝕜) μ hK rK +
        RestrictedLpZeroExtension.zeroExtension (𝕜 := 𝕜) μ hK.compl rC‖ :=
      congrArg norm (zeroExtension_add_compl (𝕜 := 𝕜) μ hK f).symm
    _ ≤ ‖RestrictedLpZeroExtension.zeroExtension (𝕜 := 𝕜) μ hK rK‖ +
        ‖RestrictedLpZeroExtension.zeroExtension (𝕜 := 𝕜) μ hK.compl rC‖ := norm_add_le _ _
    _ = ‖rK‖ + ‖rC‖ := by
      rw [RestrictedLpZeroExtension.norm_zeroExtension,
        RestrictedLpZeroExtension.norm_zeroExtension]

end SteklovLean.LpMeasureSplit

section AxiomCheck

/-- info: 'SteklovLean.LpMeasureSplit.zeroExtension_add_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LpMeasureSplit.zeroExtension_add_compl

/-- info: 'SteklovLean.LpMeasureSplit.norm_le_restriction_add_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LpMeasureSplit.norm_le_restriction_add_compl

end AxiomCheck
