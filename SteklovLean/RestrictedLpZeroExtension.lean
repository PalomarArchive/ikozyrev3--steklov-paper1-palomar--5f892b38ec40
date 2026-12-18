module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

/-!
# Isometric zero extension for restricted Lp classes

This is the scalar- and exponent-generic companion of `RestrictedL2ZeroExtension`.  It has a
separate name so the established real `L²` weak-derivative API keeps its original inference
behavior.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SteklovLean.RestrictedLpZeroExtension

variable {α 𝕜 F : Type*} [MeasurableSpace α] [NormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (μ : Measure α) {K : Set α} (hK : MeasurableSet K)

public def extendedClass (f : Lp F p (μ.restrict K)) : Lp F p μ :=
  ((memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr (Lp.memLp f)).toLp (K.indicator f)

private theorem extendedClass_coe_ae (f : Lp F p (μ.restrict K)) :
    (extendedClass μ hK f : α → F) =ᵐ[μ] K.indicator f :=
  ((memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr (Lp.memLp f)).coeFn_toLp

/-- Extension by zero is a linear isometry on every normed `Lᵖ`, `1 ≤ p`. -/
def zeroExtension : Lp F p (μ.restrict K) →ₗᵢ[𝕜] Lp F p μ where
  toFun := extendedClass μ hK
  map_add' f g := by
    apply Lp.ext
    have hfg := (ae_restrict_iff' hK).mp (Lp.coeFn_add f g)
    filter_upwards [extendedClass_coe_ae μ hK (f + g), extendedClass_coe_ae μ hK f,
      extendedClass_coe_ae μ hK g, Lp.coeFn_add (extendedClass μ hK f) (extendedClass μ hK g),
      hfg] with x hsum hf hg hadd hfgx
    rw [hsum, hadd, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ K
    · simpa only [indicator_of_mem hx, Pi.add_apply] using hfgx hx
    · simp only [indicator_of_notMem hx, zero_add]
  map_smul' c f := by
    apply Lp.ext
    have hcf := (ae_restrict_iff' hK).mp (Lp.coeFn_smul c f)
    filter_upwards [extendedClass_coe_ae μ hK (c • f), extendedClass_coe_ae μ hK f,
      Lp.coeFn_smul c (extendedClass μ hK f), hcf] with x hsmul hf hmul hcfx
    change extendedClass μ hK (c • f) x = (c • extendedClass μ hK f) x
    rw [hsmul, hmul, Pi.smul_apply, hf]
    by_cases hx : x ∈ K
    · simpa only [indicator_of_mem hx, Pi.smul_apply] using hcfx hx
    · simp only [indicator_of_notMem hx, smul_zero]
  norm_map' f := by
    change ‖extendedClass μ hK f‖ = ‖f‖
    rw [extendedClass, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet, Lp.norm_def]

/-- The extension is the indicator of any restricted representative, almost everywhere. -/
theorem zeroExtension_coe_ae (f : Lp F p (μ.restrict K)) {g : α → F}
    (hfg : (f : α → F) =ᵐ[μ.restrict K] g) :
    (zeroExtension (𝕜 := 𝕜) μ hK f : α → F) =ᵐ[μ] K.indicator g :=
  (extendedClass_coe_ae μ hK f).trans ((ae_eq_restrict_iff_indicator_ae_eq hK).mp hfg)

theorem norm_zeroExtension (f : Lp F p (μ.restrict K)) :
    ‖zeroExtension (𝕜 := 𝕜) μ hK f‖ = ‖f‖ :=
  (zeroExtension (𝕜 := 𝕜) μ hK).norm_map f

end SteklovLean.RestrictedLpZeroExtension

section AxiomCheck

/-- info: 'SteklovLean.RestrictedLpZeroExtension.zeroExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RestrictedLpZeroExtension.zeroExtension

/-- info: 'SteklovLean.RestrictedLpZeroExtension.zeroExtension_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RestrictedLpZeroExtension.zeroExtension_coe_ae

end AxiomCheck
