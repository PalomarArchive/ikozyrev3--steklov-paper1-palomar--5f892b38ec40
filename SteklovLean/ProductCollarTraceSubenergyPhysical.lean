module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ProductCollarFullH2Parseval
public import SteklovLean.ProductCollarH32Trace

@[expose] public section

/-!
# The flat product-collar trace subenergy bounded by the integrated physical `H²` collar energy

`ProductCollarFourierTraceData.energy_bound` (equivalently, the pair of carried fields
`FiniteCurvedProductCollarTraceData.fourierParseval_subenergy_le` and `curvedToProduct_energy_le`)
is the single remaining analytic obligation of field 2 (`tr`).  It compares the discrete flat
product-collar `H²` Fourier energy `productCollarH2Energy` with `energyConstant² · ‖u‖²`.  That
comparison factors through two genuinely different steps:

1. **Parseval / Tonelli step** — the discrete flat Fourier trace energy is bounded by the
   *integrated physical `L²` collar energy* of the actual six-slot pullback jet.  This is a pure
   circle-Fourier / Tonelli fact; it involves no geometry.

2. **Metric / Jacobian step** — that integrated physical collar energy is bounded by the intrinsic
   curved-collar graph norm `‖u‖²`.  This is the genuine curved-chart measure transport (the weak
   seam-closure), and it is where all the manifold geometry lives.

`ProductCollarFullH2Parseval` already proves the exact flat Parseval identity for one slice
(`fullFourierSliceEnergy_eq_fullPhysicalSliceEnergy`), the collar-time integral of it
(`integral_fullFourierSliceEnergy_eq_integral_fullPhysicalSliceEnergy`), and the Tonelli mode-sum
interchange (`integral_fullFourierSliceEnergy_eq_tsum_integral_modeDensity`).

This module **discharges step 1 for the trace subenergy**: for a genuine actual six-slot collar jet
`P` whose normal reading is the collar derivative of its value reading
(`P.normalCoeff n = deriv (P.coeff n)`), the flat trace mode energy sum
`∑' n, productCollarH2ModeEnergy P.width P.coeff n` is bounded by the integrated physical slice
energy `∫₀^width fullPhysicalSliceEnergy (P.slice t)`.  The trace mode energy uses only the value and
first-normal slots of the six-slot density, so the bound is a genuine inequality (the second-normal
slot `‖normal₂Coeff‖²` is dropped nonnegatively), not an equality — no conormal data is needed.

## What is NOT done here

This module does **not** promote field 2.  It closes only step 1 (the Fourier/Parseval half) of the
trace `energy_bound`, and it does so on a `ProductCollarFullH2Parseval.ActualProductCollarH2Jet`
whose `FourierReadings` and continuity are carried — genuinely realizable for a *smooth-core*
pullback (`ProductCollarFullH2Parseval.exists_fourierReadings_of_sliceH2Summable`,
`FiniteCurvedExteriorFreeBoundaryCarrier.curvedPullback_sixReadings`), but **not** for an arbitrary
weak `W²,²` representative.  Step 2 — the metric/Jacobian bound of the integrated physical collar
energy by the intrinsic graph norm `‖u‖²` — remains a carried field
(`FiniteCurvedProductCollarTraceData.curvedToProduct_energy_le`, the weak seam-closure/measure
transport, still open, see `HalfSpaceW22SeamClosure` / `HalfSpaceW22Extension`).  Field 2 stays
`reduction`.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

namespace SteklovLean.ProductCollarTraceSubenergyPhysical

open SteklovLean.BoundaryCircle
open SteklovLean.ProductCollarFullH2Parseval

variable (P : ActualProductCollarH2Jet)

/-- The flat trace mode energy of one Fourier mode is bounded by the collar-time integral of the
six-slot mode density.  The trace energy `productCollarH2ModeEnergy` uses the value slot
`(1+n²)²‖c n‖²` and the first-normal slot `(1+n²)‖∂ₜ c n‖²`; the mode density additionally carries
the nonnegative second-normal slot `‖normal₂Coeff n‖²`, which is dropped. -/
theorem productCollarH2ModeEnergy_le_integral_modeDensity
    (hnormal : ∀ n, P.normalCoeff n = deriv (P.coeff n))
    (hc : ∀ n, Continuous (P.coeff n)) (hcn : ∀ n, Continuous (P.normalCoeff n))
    (hcn₂ : ∀ n, Continuous (P.normal₂Coeff n)) (n : ℤ) :
    productCollarH2ModeEnergy P.width P.coeff n ≤
      ∫ t in (0 : ℝ)..P.width, P.modeDensity n t := by
  -- interval-integrability of the three squared-norm slices from continuity
  have ig1 : IntervalIntegrable (fun t => ‖P.coeff n t‖ ^ 2) volume 0 P.width :=
    ((hc n).norm.pow 2).intervalIntegrable 0 P.width
  have ig2 : IntervalIntegrable (fun t => ‖P.normalCoeff n t‖ ^ 2) volume 0 P.width :=
    ((hcn n).norm.pow 2).intervalIntegrable 0 P.width
  have ig3 : IntervalIntegrable (fun t => ‖P.normal₂Coeff n t‖ ^ 2) volume 0 P.width :=
    ((hcn₂ n).norm.pow 2).intervalIntegrable 0 P.width
  -- the integral of the six-slot mode density splits into its three slots
  have hInt : (∫ t in (0 : ℝ)..P.width, P.modeDensity n t) =
      (1 + (n : ℝ) ^ 2) ^ 2 * (∫ t in (0 : ℝ)..P.width, ‖P.coeff n t‖ ^ 2) +
        (1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..P.width, ‖P.normalCoeff n t‖ ^ 2) +
        (∫ t in (0 : ℝ)..P.width, ‖P.normal₂Coeff n t‖ ^ 2) := by
    simp only [ActualProductCollarH2Jet.modeDensity, sliceModeDensity]
    rw [intervalIntegral.integral_add ((ig1.const_mul _).add (ig2.const_mul _)) ig3,
      intervalIntegral.integral_add (ig1.const_mul _) (ig2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- the second-normal slot integral is nonnegative and is exactly what is dropped
  have hdrop : 0 ≤ ∫ t in (0 : ℝ)..P.width, ‖P.normal₂Coeff n t‖ ^ 2 :=
    intervalIntegral.integral_nonneg P.width_pos.le (fun _ _ => sq_nonneg _)
  rw [productCollarH2ModeEnergy, hInt]
  -- rewrite `deriv (P.coeff n)` (in the trace energy) as `P.normalCoeff n`
  rw [← hnormal n]
  linarith

/-- **Step 1 of the field-2 trace `energy_bound`, discharged.**  For a genuine actual six-slot
collar jet whose normal reading is the collar derivative of its value reading, the discrete flat
product-collar `H²` trace mode-energy sum is bounded by the integrated physical `L²` collar energy of
the actual slices.  No conormal (second-normal) data enters the bound; the geometry-free Parseval /
Tonelli chain of `ProductCollarFullH2Parseval` supplies the identity, and the trace energy is the
value+first-normal subenergy of the six-slot density.

The remaining half of the `energy_bound` — bounding this integrated physical collar energy by the
intrinsic curved-collar graph norm `‖u‖²` — is the metric/Jacobian (weak seam-closure) step and is
*not* addressed here; field 2 stays `reduction`. -/
theorem trace_subenergy_le_integral_physical
    (hnormal : ∀ n, P.normalCoeff n = deriv (P.coeff n))
    (hc : ∀ n, Continuous (P.coeff n)) (hcn : ∀ n, Continuous (P.normalCoeff n))
    (hcn₂ : ∀ n, Continuous (P.normal₂Coeff n))
    (hslice : ∀ t, SliceH2Summable (fun m => P.coeff m t)
      (fun m => P.normalCoeff m t) (fun m => P.normal₂Coeff m t))
    (hsum : Summable fun n : ℤ => ∫ t in (0 : ℝ)..P.width, P.modeDensity n t) :
    (∑' n : ℤ, productCollarH2ModeEnergy P.width P.coeff n) ≤
      ∫ t in (0 : ℝ)..P.width, fullPhysicalSliceEnergy (P.slice t) := by
  have hstep1 : ∀ n : ℤ,
      productCollarH2ModeEnergy P.width P.coeff n ≤
        ∫ t in (0 : ℝ)..P.width, P.modeDensity n t := fun n =>
    productCollarH2ModeEnergy_le_integral_modeDensity P hnormal hc hcn hcn₂ n
  have hnonneg : ∀ n : ℤ, 0 ≤ productCollarH2ModeEnergy P.width P.coeff n := by
    intro n
    rw [productCollarH2ModeEnergy]
    exact add_nonneg
      (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg P.width_pos.le (fun _ _ => sq_nonneg _)))
      (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg P.width_pos.le (fun _ _ => sq_nonneg _)))
  have hsummableLHS : Summable fun n : ℤ => productCollarH2ModeEnergy P.width P.coeff n :=
    Summable.of_nonneg_of_le hnonneg hstep1 hsum
  calc (∑' n : ℤ, productCollarH2ModeEnergy P.width P.coeff n)
      ≤ ∑' n : ℤ, ∫ t in (0 : ℝ)..P.width, P.modeDensity n t :=
        Summable.tsum_le_tsum hstep1 hsummableLHS hsum
    _ = ∫ t in (0 : ℝ)..P.width,
          fullFourierSliceEnergy (fun n => P.coeff n t)
            (fun n => P.normalCoeff n t) (fun n => P.normal₂Coeff n t) :=
        (integral_fullFourierSliceEnergy_eq_tsum_integral_modeDensity
          P hc hcn hcn₂ hslice hsum).symm
    _ = ∫ t in (0 : ℝ)..P.width, fullPhysicalSliceEnergy (P.slice t) :=
        integral_fullFourierSliceEnergy_eq_integral_fullPhysicalSliceEnergy P

end SteklovLean.ProductCollarTraceSubenergyPhysical

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarTraceSubenergyPhysical.productCollarH2ModeEnergy_le_integral_modeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarTraceSubenergyPhysical.productCollarH2ModeEnergy_le_integral_modeDensity

/-- info: 'SteklovLean.ProductCollarTraceSubenergyPhysical.trace_subenergy_le_integral_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarTraceSubenergyPhysical.trace_subenergy_le_integral_physical

end AxiomCheck
