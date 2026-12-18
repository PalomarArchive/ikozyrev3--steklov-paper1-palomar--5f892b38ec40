module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-!
# Weighted `L^p` spaces: comparable weights give the same space

For a measure `μ` and a weight `w : α → ℝ≥0∞`, the weighted space `L^p(μ, w)` is
`L^p` for the measure `μ.withDensity w`.  In applications one rarely has a
canonical weight: the weight is built from a cutoff, or from a distance function
that is only known up to bounded factors, and one needs to know that a different
admissible choice gives the *same* space with an equivalent norm.

Mathlib has the two ingredients — monotonicity of `withDensity` in the weight and
monotonicity of `eLpNorm` in the measure — but no lemma connecting `Lp` to
`withDensity`.  This file supplies that connection.

## Main results

* `eLpNorm_withDensity_mono`: a larger weight gives a larger seminorm.
* `eLpNorm_withDensity_le_of_le_smul`: if `w₁ ≤ c • w₂` then the `w₁`-seminorm is
  at most `c ^ (1/p)` times the `w₂`-seminorm.
* `memLp_withDensity_congr_of_le_smul`: **comparable weights define the same
  space.**  If `w₁ ≤ c • w₂` and `w₂ ≤ c' • w₁` almost everywhere, with `c, c'`
  finite, then membership in the two weighted `L^p` spaces is equivalent.

All statements are for `0 < p ≤ ∞` in the form Mathlib uses, and hold for any
`ContinuousENorm` target.
-/

open scoped ENNReal
open MeasureTheory

namespace MeasureTheory

variable {α : Type*} {m0 : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

/-- Increasing the weight increases the weighted seminorm. -/
theorem eLpNorm_withDensity_mono (f : α → ε) {w₁ w₂ : α → ℝ≥0∞} (h : w₁ ≤ᵐ[μ] w₂) :
    eLpNorm f p (μ.withDensity w₁) ≤ eLpNorm f p (μ.withDensity w₂) :=
  eLpNorm_mono_measure f (withDensity_mono h)

/-- Membership transfers from a larger weight to a smaller one. -/
theorem MemLp.mono_withDensity {f : α → ε} {w₁ w₂ : α → ℝ≥0∞} (h : w₁ ≤ᵐ[μ] w₂)
    (hf : MemLp f p (μ.withDensity w₂)) : MemLp f p (μ.withDensity w₁) :=
  hf.mono_measure (MeasureTheory.withDensity_mono h)

/-- If a weight is dominated by a finite multiple of another, the weighted seminorms
are comparable, with the expected `c ^ (1/p)` factor. -/
theorem eLpNorm_withDensity_le_of_le_smul (hp : p ≠ ⊤) (f : α → ε) {w₁ w₂ : α → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : w₁ ≤ᵐ[μ] c • w₂) :
    eLpNorm f p (μ.withDensity w₁) ≤ c ^ (1 / p).toReal • eLpNorm f p (μ.withDensity w₂) := by
  calc eLpNorm f p (μ.withDensity w₁)
      ≤ eLpNorm f p (μ.withDensity (c • w₂)) := eLpNorm_withDensity_mono f h
    _ = eLpNorm f p (c • μ.withDensity w₂) := by rw [withDensity_smul' c w₂ hc]
    _ ≤ c ^ (1 / p).toReal • eLpNorm f p (μ.withDensity w₂) :=
        eLpNorm_smul_measure_le _ _ _ _

/-- **Comparable weights define the same weighted `L^p` space.**

This is what licenses the usual informal step "a different admissible choice of
cutoff gives an equivalent norm, hence the same space". -/
theorem memLp_withDensity_congr_of_le_smul {f : α → ε} {w₁ w₂ : α → ℝ≥0∞} {c c' : ℝ≥0∞}
    (hc : c ≠ ⊤) (hc' : c' ≠ ⊤) (h₁ : w₁ ≤ᵐ[μ] c • w₂) (h₂ : w₂ ≤ᵐ[μ] c' • w₁) :
    MemLp f p (μ.withDensity w₁) ↔ MemLp f p (μ.withDensity w₂) := by
  constructor
  · intro hf
    have hle : μ.withDensity w₂ ≤ c' • μ.withDensity w₁ := by
      rw [← withDensity_smul' c' w₁ hc']
      exact withDensity_mono h₂
    exact (hf.smul_measure hc').mono_measure hle
  · intro hf
    have hle : μ.withDensity w₁ ≤ c • μ.withDensity w₂ := by
      rw [← withDensity_smul' c w₂ hc]
      exact withDensity_mono h₁
    exact (hf.smul_measure hc).mono_measure hle

end MeasureTheory

section AxiomCheck
/-- info: 'MeasureTheory.eLpNorm_withDensity_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.eLpNorm_withDensity_mono
/-- info: 'MeasureTheory.MemLp.mono_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.MemLp.mono_withDensity
/-- info: 'MeasureTheory.eLpNorm_withDensity_le_of_le_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.eLpNorm_withDensity_le_of_le_smul
/-- info: 'MeasureTheory.memLp_withDensity_congr_of_le_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.memLp_withDensity_congr_of_le_smul
end AxiomCheck
