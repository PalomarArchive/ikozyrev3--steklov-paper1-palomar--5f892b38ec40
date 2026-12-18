module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-!
# Restricting an Lp class to a smaller measure

If `ν ≤ μ`, every `Lᵖ(μ)` class has a canonical reading in `Lᵖ(ν)`.  This file bundles that
reading as a contraction.  The case `ν = μ.restrict K` is the low-frequency restriction needed
to combine compact Fourier balls with a uniform tail estimate.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace SteklovLean.LpMeasureRestriction

variable {α 𝕜 E : Type*} [MeasurableSpace α] [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ ν : Measure α} (hνμ : ν ≤ μ)

public def restrictedClass (f : Lp E p μ) : Lp E p ν :=
  ((Lp.memLp f).mono_measure hνμ).toLp f

private theorem restrictedClass_coe_ae (f : Lp E p μ) :
    (restrictedClass hνμ f : α → E) =ᵐ[ν] (f : α → E) :=
  ((Lp.memLp f).mono_measure hνμ).coeFn_toLp

/-- Restriction along `ν ≤ μ` as a linear map. -/
def linear : Lp E p μ →ₗ[𝕜] Lp E p ν where
  toFun := restrictedClass hνμ
  map_add' f g := by
    apply Lp.ext
    have hfg : ((f + g : Lp E p μ) : α → E) =ᵐ[ν]
        (fun x ↦ (f : α → E) x + (g : α → E) x) :=
      (Lp.coeFn_add f g).filter_mono (ae_mono hνμ)
    filter_upwards [restrictedClass_coe_ae hνμ (f + g),
      restrictedClass_coe_ae hνμ f, restrictedClass_coe_ae hνμ g,
      Lp.coeFn_add (restrictedClass hνμ f) (restrictedClass hνμ g), hfg]
      with x hsum hf hg hadd hfgx
    rw [hsum, hadd, Pi.add_apply, hf, hg, hfgx]
  map_smul' c f := by
    apply Lp.ext
    have hcf : ((c • f : Lp E p μ) : α → E) =ᵐ[ν]
        (fun x ↦ c • (f : α → E) x) :=
      (Lp.coeFn_smul c f).filter_mono (ae_mono hνμ)
    filter_upwards [restrictedClass_coe_ae hνμ (c • f),
      restrictedClass_coe_ae hνμ f,
      Lp.coeFn_smul c (restrictedClass hνμ f), hcf]
      with x hsum hf hsmul hcfx
    rw [hsum, hcfx]
    change c • (f : α → E) x = ((c • restrictedClass hνμ f : Lp E p ν) : α → E) x
    rw [hsmul, Pi.smul_apply, hf]

/-- Restriction to a smaller measure is a contraction. -/
theorem norm_linear_le (f : Lp E p μ) :
    ‖linear (𝕜 := 𝕜) (E := E) (p := p) hνμ f‖ ≤ ‖f‖ := by
  change ‖restrictedClass hνμ f‖ ≤ ‖f‖
  rw [restrictedClass, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure (f : α → E) hνμ)

/-- The continuous restriction map along `ν ≤ μ`, with operator norm at most one. -/
def continuous : Lp E p μ →L[𝕜] Lp E p ν :=
  LinearMap.mkContinuous (linear (𝕜 := 𝕜) (E := E) (p := p) hνμ) 1
    (fun f ↦ by simpa using norm_linear_le (𝕜 := 𝕜) hνμ f)

theorem continuous_coe_ae (f : Lp E p μ) :
    (continuous (𝕜 := 𝕜) (E := E) (p := p) hνμ f : α → E) =ᵐ[ν] (f : α → E) :=
  restrictedClass_coe_ae hνμ f

end SteklovLean.LpMeasureRestriction

section AxiomCheck

/-- info: 'SteklovLean.LpMeasureRestriction.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LpMeasureRestriction.continuous

/-- info: 'SteklovLean.LpMeasureRestriction.continuous_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LpMeasureRestriction.continuous_coe_ae

end AxiomCheck
