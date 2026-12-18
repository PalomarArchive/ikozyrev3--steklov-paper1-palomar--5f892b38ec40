module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-!
# The finite-measure inclusion from L² to L¹

This file bundles the canonical inclusion on a finite measure space as a linear map.  It is the
first operator in the compact-support Fourier route to local Rellich compactness.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SteklovLean.FiniteMeasureL2ToL1

variable {α 𝕜 E : Type*} [MeasurableSpace α] [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] (μ : Measure α) [IsFiniteMeasure μ]

public def includedClass (f : Lp E 2 μ) : Lp E 1 μ :=
  ⟨(f : α →ₘ[μ] E), Lp.antitone (E := E) (μ := μ) (by norm_num) f.prop⟩

private theorem includedClass_coe (f : Lp E 2 μ) :
    (includedClass μ f : α → E) = (f : α → E) := rfl

/-- The canonical linear inclusion `L²(μ) → L¹(μ)` for a finite measure. -/
def inclusionLinear : Lp E 2 μ →ₗ[𝕜] Lp E 1 μ where
  toFun := includedClass μ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The exact finite-measure Hölder bound for the bundled inclusion. -/
theorem norm_inclusionLinear_le (f : Lp E 2 μ) :
    ‖inclusionLinear (𝕜 := 𝕜) (E := E) μ f‖ ≤
      ENNReal.toReal (μ Set.univ ^ (1 / 2 : ℝ)) * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  rw [← ENNReal.toReal_mul]
  apply (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _)
    (ENNReal.mul_ne_top (by finiteness) (Lp.eLpNorm_ne_top _))).2
  change eLpNorm (f : α → E) 1 μ ≤ μ Set.univ ^ (1 / 2 : ℝ) * eLpNorm f 2 μ
  calc
    eLpNorm (f : α → E) 1 μ ≤ eLpNorm f 2 μ * μ Set.univ ^ (1 / 2 : ℝ) := by
      convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (f := (f : α → E)) (μ := μ) (p := 1) (q := 2) (by norm_num)
        (Lp.aestronglyMeasurable f) using 1 <;> norm_num
    _ = μ Set.univ ^ (1 / 2 : ℝ) * eLpNorm f 2 μ := mul_comm _ _

/-- The canonical continuous inclusion `L²(μ) → L¹(μ)`. -/
def inclusion : Lp E 2 μ →L[𝕜] Lp E 1 μ :=
  LinearMap.mkContinuous (inclusionLinear (𝕜 := 𝕜) (E := E) μ)
    (ENNReal.toReal (μ Set.univ ^ (1 / 2 : ℝ))) (by
      exact norm_inclusionLinear_le (𝕜 := 𝕜) μ)

@[simp]
theorem inclusion_apply (f : Lp E 2 μ) :
    inclusion (𝕜 := 𝕜) (E := E) μ f = inclusionLinear (𝕜 := 𝕜) (E := E) μ f := rfl

end SteklovLean.FiniteMeasureL2ToL1

section AxiomCheck

/-- info: 'SteklovLean.FiniteMeasureL2ToL1.inclusionLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteMeasureL2ToL1.inclusionLinear

/-- info: 'SteklovLean.FiniteMeasureL2ToL1.norm_inclusionLinear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteMeasureL2ToL1.norm_inclusionLinear_le

/-- info: 'SteklovLean.FiniteMeasureL2ToL1.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteMeasureL2ToL1.inclusion

end AxiomCheck
