module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SteklovLean.HuberOssermanBridge
public import SteklovLean.HuberOssermanConformal
public import SteklovLean.HuberOssermanHarmonic
public import SteklovLean.FlatEndDataClosure

@[expose] public section

/-!
# Model conformal weight arithmetic for the Huber--Osserman route

This module records only the scalar arithmetic that would be used after a genuine conformal end
has supplied `rho(t) = exp t` and a coordinate volume density `lambda(t) = exp (2t)`.  It does
not construct either comparison, prove a measure pullback formula, or identify a paper
`W^(2,2)_delta` space with a flat cylinder space.  In particular, the value-slot calculation
exhibits the necessary `delta + 1` shift relative to `CylinderWeightedFourier.HasWeightedCircleL2`.
-/

noncomputable section

open scoped Topology ComplexConjugate
open Filter
open InnerProductSpace
open MeasureTheory Set

namespace SteklovLean.HuberOssermanWeights

/-- The radial model used in the paper-to-cylinder comparison, as a scalar function only. -/
def modelRho (t : ℝ) : ℝ := Real.exp t

/-- The scalar density of the model cylinder metric, as a function only. -/
def modelConformalDensity (t : ℝ) : ℝ := Real.exp (2 * t)

/-- The scalar conformal density for a flat model end of real multiplicity `m`.  For the paper's
integer multiplicity this is used with `m` coerced to `ℝ`; the definition itself is only scalar
exponent bookkeeping, not a construction of an intrinsic regular end. -/
def modelConformalDensityMultiplicity (m t : ℝ) : ℝ := Real.exp (2 * m * t)

/-- For the multiplicity-`m` flat model, the paper order-`j` weight and conformal density have
the exact cylindrical exponent `delta + j + m`.  This is the scalar counterpart of the
multiplicity shift in the intrinsic regular-end statement, not a measure comparison. -/
theorem model_weight_density_multiplicity (m δ j t : ℝ) :
    modelRho t ^ (2 * δ + 2 * j) * modelConformalDensityMultiplicity m t =
      Real.exp (2 * (δ + j + m) * t) := by
  rw [show modelRho t ^ (2 * δ + 2 * j) = Real.exp (t * (2 * δ + 2 * j)) by
    simpa [modelRho] using (Real.exp_mul t (2 * δ + 2 * j)).symm]
  rw [modelConformalDensityMultiplicity, ← Real.exp_add]
  congr 1
  ring

/-- The multiplicity-adapted Paper 1 weight window is exactly the usual flat window after the
shift `delta ↦ delta + m`.  This is an exact scalar equivalence; no Sobolev or geometric-end
identification is inferred. -/
theorem multiplicity_adapted_weight_window_iff (m δ : ℝ) :
    (-m - 2 < δ ∧ δ < -m - 1) ↔ (-2 < δ + m ∧ δ + m < -1) := by
  constructor <;> intro h <;> constructor <;> linarith

/-- For the paper's multiplicity-one window, the usual positive decay parameter is exactly
`κ = -δ - 1 ∈ (1,2)`.  This is scalar sign bookkeeping only; it does not transfer a geometric
weighted Sobolev norm to the cylinder. -/
theorem paper_weight_window_iff_kappa_interval (δ : ℝ) :
    (-3 < δ ∧ δ < -2) ↔ (1 < -δ - 1 ∧ -δ - 1 < 2) := by
  constructor <;> intro h <;> constructor <;> linarith

/-- The multiplicity-adapted window supplies the existing full second-coordinate weighted carrier
for every explicit six-mode flat head, at the shifted parameter `delta + m`.  This is a compiled
flat-model consumer of the intrinsic-window arithmetic only: it neither constructs a harmonic
end nor transfers a geometric `W^(2,2)_delta` norm. -/
theorem headCoeffs_inWeighted_coordinateSecond_of_multiplicity_adapted_window
    (a0 b0 a1 c1 at1 ct1 m δ : ℝ) (hδ : -m - 2 < δ ∧ δ < -m - 1) :
    ∀ k, HalfLine.InWeighted (δ + m)
      ((FlatEndDataMap.headCoeffs a0 b0 a1 c1 at1 ct1).1 k) ∧
      HalfLine.InWeighted (δ + m)
        (deriv ((FlatEndDataMap.headCoeffs a0 b0 a1 c1 at1 ct1).1 k)) ∧
      HalfLine.InWeighted (δ + m)
        (deriv (deriv ((FlatEndDataMap.headCoeffs a0 b0 a1 c1 at1 ct1).1 k))) ∧
      HalfLine.InWeighted (δ + m)
        ((FlatEndDataClosure.headCoeffsAngularSecond a0 b0 a1 c1 at1 ct1).1 k) := by
  exact FlatEndDataClosure.headCoeffs_inWeighted_coordinateSecond
    a0 b0 a1 c1 at1 ct1 (δ + m) (multiplicity_adapted_weight_window_iff m δ |>.mp hδ).2

/-- The same flat conformal density on the complex cylinder cover.  This is the exact model
factor used by the conformal coordinate calculation, not a metric constructed on a geometric
end. -/
def modelConformalComplexFactor (w : ℂ) : ℝ := modelConformalDensity w.re

/- The scalar complex factor is exactly the squared norm of the explicit reciprocal pole
   coordinate on real cylinder lifts.  This is a flat-model consumer of the pole-coordinate
   calculation, not an identification with an induced metric on a geometric end. -/
theorem modelConformalComplexFactor_eq_norm_cylinderPoleCoord_sq (t θ : ℝ) :
    modelConformalComplexFactor ((t : ℂ) + Complex.I * (θ : ℂ)) =
      ‖HuberOssermanBridge.cylinderPoleCoord t θ‖ ^ 2 := by
  rw [modelConformalComplexFactor, modelConformalDensity,
    HuberOssermanBridge.norm_cylinderPoleCoord]
  have hRe : ((t : ℂ) + Complex.I * (θ : ℂ)).re = t := by
    simp
  rw [hRe]
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- On the actual flat quotient cylinder, the descended model factor is exactly the squared
radius of the descended pole coordinate.  This is a quotient-carrier identity only; it is not an
induced-metric or area-formula statement for a geometric end. -/
theorem modelConformalCoordinateFactorCircle_eq_norm_cylinderPoleCoordCircle_sq
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    HuberOssermanConformal.modelConformalCoordinateFactorCircle (t, θ) =
      ‖HuberOssermanBridge.cylinderPoleCoordCircle t θ‖ ^ 2 := by
  rw [HuberOssermanConformal.modelConformalCoordinateFactorCircle,
    HuberOssermanBridge.norm_cylinderPoleCoordCircle]
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- The named model factor is the complete Euclidean pullback Gram density of the flat pole map.
This is the exact cover-coordinate metric calculation only; it is not an induced metric on a
geometric end. -/
theorem cylinderPoleCoordUncurried_pullback_metric_eq_modelConformalCoordinateFactor_mul_euclidean
    (p v w : ℝ × ℝ) :
    ⟪HuberOssermanBridge.cylinderPoleCoordUncurriedFDeriv p v,
      HuberOssermanBridge.cylinderPoleCoordUncurriedFDeriv p w⟫_ℝ =
      HuberOssermanConformal.modelConformalCoordinateFactor p *
        (v.1 * w.1 + v.2 * w.2) := by
  rw [HuberOssermanBridge.real_inner_cylinderPoleCoordUncurriedFDeriv_apply,
    HuberOssermanConformal.modelConformalCoordinateFactor]

/-- The model conformal factor is continuous on the flat complex cylinder cover. -/
theorem continuous_modelConformalComplexFactor : Continuous modelConformalComplexFactor := by
  unfold modelConformalComplexFactor modelConformalDensity
  fun_prop

/-- The model conformal factor is positive everywhere on the flat complex cylinder cover. -/
theorem modelConformalComplexFactor_pos (w : ℂ) : 0 < modelConformalComplexFactor w := by
  exact Real.exp_pos _

/-- The model conformal factor is invariant under the deck shift of the exponential cylinder.
This is an exact flat quotient compatibility fact; it does not identify the model with a
geometric end metric. -/
theorem modelConformalComplexFactor_add_two_pi_mul_I (w : ℂ) :
    modelConformalComplexFactor (w + 2 * Real.pi * Complex.I) =
      modelConformalComplexFactor w := by
  simp [modelConformalComplexFactor, modelConformalDensity]

/-- The exact flat model factor consumes the meromorphic/analytic tail reduction.  This is a
concrete cylinder-model theorem only; it does not identify the factor with an intrinsic end metric
or its Laplace--Beltrami operator. -/
theorem exists_modelConformalComplexLaplacian_eq_zero_of_meromorphicAt
    {f g : ℂ → ℂ} (hf : MeromorphicAt f 0) (hg : AnalyticAt ℂ g 0) :
    ∃ t₀ : ℝ, ∀ {w : ℂ}, t₀ < w.re →
      HuberOssermanConformal.conformalComplexLaplacian modelConformalComplexFactor
        (fun z : ℂ ↦ (f (SteklovLean.HuberOssermanBridge.punctureExp z) +
          conj (g (SteklovLean.HuberOssermanBridge.punctureExp z))).re) w = 0 := by
  exact HuberOssermanHarmonic.exists_conformalComplexLaplacian_eq_zero_of_meromorphicAt
    modelConformalComplexFactor hf hg modelConformalComplexFactor_pos

/-- The model factor `exp (2 Re w)` is a concrete consumer of the germ-level conformal harmonic
transfer: flat `HarmonicAt` is exactly eventual vanishing of the corresponding displayed
coordinate expression. This remains a flat coordinate identity and does not produce a geometric
end metric or uniformizing chart. -/
theorem harmonicAt_iff_eventually_modelConformalComplexLaplacian_eq_zero
    (u : ℂ → ℝ) (z : ℂ) :
    HarmonicAt u z ↔ ContDiffAt ℝ 2 u z ∧ ∀ᶠ w in 𝓝 z,
      HuberOssermanConformal.conformalComplexLaplacian modelConformalComplexFactor u w = 0 :=
  HuberOssermanConformal.harmonicAt_iff_eventually_conformalComplexLaplacian_eq_zero_of_continuousAt
    modelConformalComplexFactor u z continuous_modelConformalComplexFactor.continuousAt
    (modelConformalComplexFactor_pos z)

/-- The named real-cylinder model factor consumes the analytic punctured-disk tail harmonicity
consumer.  This is a flat coordinate equation only and does not identify the operator with a
geometric Laplace--Beltrami operator. -/
theorem conformalCoordinateLaplacian_model_cylinderRealPartPullback_eq_zero_of_analyticOnNhd_tail
    (t₀ : ℝ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)})
    (p : ℝ × ℝ) (hp : t₀ < (Complex.equivRealProdCLM.symm p).re) :
    HuberOssermanConformal.conformalCoordinateLaplacian
        HuberOssermanConformal.modelConformalCoordinateFactor
        (HuberOssermanConformal.complexPlaneCoordinatePullback
          (HuberOssermanHarmonic.cylinderRealPartPullback F)) p = 0 := by
  exact HuberOssermanHarmonic.conformalCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_analyticOnNhd_tail
    HuberOssermanConformal.modelConformalCoordinateFactor t₀ hF p hp
    (HuberOssermanConformal.modelConformalCoordinateFactor_pos p)

/-- The named model factor has the same real-cylinder tail conclusion when the first branch is
only meromorphic at the puncture and the second is analytic there.  This is still a flat
coordinate reduction, not the geometric Huber--Osserman theorem. -/
theorem exists_model_conformalCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_meromorphicAt
    {f g : ℂ → ℂ} (hf : MeromorphicAt f 0) (hg : AnalyticAt ℂ g 0) :
    ∃ t₀ : ℝ, ∀ {p : ℝ × ℝ},
      t₀ < (Complex.equivRealProdCLM.symm p).re →
        HuberOssermanConformal.conformalCoordinateLaplacian
          HuberOssermanConformal.modelConformalCoordinateFactor
          (HuberOssermanConformal.complexPlaneCoordinatePullback
            (HuberOssermanHarmonic.cylinderRealPartPullback f)) p = 0 := by
  exact HuberOssermanHarmonic.exists_conformalCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_meromorphicAt
    HuberOssermanConformal.modelConformalCoordinateFactor hf hg
    (fun p ↦ HuberOssermanConformal.modelConformalCoordinateFactor_pos p)

/-- In the scalar model, the paper's order-`j` weight multiplied by the conformal density is
`exp (2 (delta + j + 1) t)`.  This is not a coordinate measure identity. -/
theorem model_weight_density (δ j t : ℝ) :
    modelRho t ^ (2 * δ + 2 * j) * modelConformalDensity t =
      Real.exp (2 * (δ + j + 1) * t) := by
  rw [show modelRho t ^ (2 * δ + 2 * j) = Real.exp (t * (2 * δ + 2 * j)) by
    simpa [modelRho] using (Real.exp_mul t (2 * δ + 2 * j)).symm]
  rw [modelConformalDensity, ← Real.exp_add]
  congr 1
  ring

/-- The value slot has the flat exponential weight whose parameter is `delta + 1`.
This is scalar exponent bookkeeping only, not an integrability transfer. -/
theorem model_value_weight_density (δ t : ℝ) :
    modelRho t ^ (2 * δ) * modelConformalDensity t =
      Real.exp (2 * (δ + 1) * t) := by
  simpa using model_weight_density δ 0 t

/-- In the scalar cylinder model, the growing mode `exp t` is integrable in the paper value slot
when `δ < -2`: its square contributes the additional `exp (2t)` factor to the exact value-slot
density.  This is the model calculation behind the lower endpoint of the paper window; it is not
a membership or transfer theorem for the geometric `W^(2,2)_δ` space. -/
theorem model_growing_value_slot_integrable_of_delta_lt_neg_two (δ : ℝ) (hδ : δ < -2) :
    IntegrableOn
      (fun t : ℝ ↦ (Real.exp t) ^ 2 *
        (Real.exp (2 * δ * t) * modelConformalDensity t)) (Ioi (0 : ℝ)) := by
  have hcongr :
      (fun t : ℝ ↦ (Real.exp t) ^ 2 *
        (Real.exp (2 * δ * t) * modelConformalDensity t)) =
      (fun t : ℝ ↦ Real.exp (2 * (δ + 2) * t)) := by
    funext t
    rw [modelConformalDensity, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hcongr]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

/-- The first and second paper derivative slots carry the successive scalar parameters
`delta + 2` and `delta + 3` in this model.  No comparison of geometric and coordinate
derivatives is asserted. -/
theorem model_first_weight_density (δ t : ℝ) :
    modelRho t ^ (2 * δ + 2) * modelConformalDensity t =
      Real.exp (2 * (δ + 2) * t) := by
  convert model_weight_density δ 1 t using 1 <;> ring_nf

theorem model_second_weight_density (δ t : ℝ) :
    modelRho t ^ (2 * δ + 4) * modelConformalDensity t =
      Real.exp (2 * (δ + 3) * t) := by
  convert model_weight_density δ 2 t using 1 <;> ring_nf

/-- The model density `exp (2t)` is exactly the reciprocal-square scalar of the derivative of
the flat puncture coordinate on the cylinder cover.  This identifies the two flat model factors;
it does not prove that a paper end has this induced metric or coordinate volume form. -/
theorem sq_norm_deriv_punctureExp_mul_modelConformalDensity (t θ : ℝ) :
    ‖deriv HuberOssermanBridge.punctureExp ((t : ℂ) + Complex.I * (θ : ℂ))‖ ^ 2 *
      modelConformalDensity t = 1 := by
  simpa [modelConformalDensity] using
    HuberOssermanBridge.sq_norm_deriv_punctureExp_mul_exp_two_re
      ((t : ℂ) + Complex.I * (θ : ℂ))

end SteklovLean.HuberOssermanWeights

section AxiomCheck

/-- info: 'SteklovLean.HuberOssermanWeights.model_weight_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.model_weight_density

/-- info: 'SteklovLean.HuberOssermanWeights.modelConformalComplexFactor_eq_norm_cylinderPoleCoord_sq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.modelConformalComplexFactor_eq_norm_cylinderPoleCoord_sq

/-- info: 'SteklovLean.HuberOssermanWeights.modelConformalCoordinateFactorCircle_eq_norm_cylinderPoleCoordCircle_sq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.modelConformalCoordinateFactorCircle_eq_norm_cylinderPoleCoordCircle_sq

/-- info: 'SteklovLean.HuberOssermanWeights.cylinderPoleCoordUncurried_pullback_metric_eq_modelConformalCoordinateFactor_mul_euclidean'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.cylinderPoleCoordUncurried_pullback_metric_eq_modelConformalCoordinateFactor_mul_euclidean

/-- info: 'SteklovLean.HuberOssermanWeights.model_value_weight_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.model_value_weight_density

/-- info: 'SteklovLean.HuberOssermanWeights.model_growing_value_slot_integrable_of_delta_lt_neg_two'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.model_growing_value_slot_integrable_of_delta_lt_neg_two

/-- info: 'SteklovLean.HuberOssermanWeights.model_first_weight_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.model_first_weight_density

/-- info: 'SteklovLean.HuberOssermanWeights.model_second_weight_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.model_second_weight_density

/-- info: 'SteklovLean.HuberOssermanWeights.model_weight_density_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.model_weight_density_multiplicity

/-- info: 'SteklovLean.HuberOssermanWeights.multiplicity_adapted_weight_window_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.multiplicity_adapted_weight_window_iff

/-- info: 'SteklovLean.HuberOssermanWeights.paper_weight_window_iff_kappa_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.paper_weight_window_iff_kappa_interval

/-- info: 'SteklovLean.HuberOssermanWeights.headCoeffs_inWeighted_coordinateSecond_of_multiplicity_adapted_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.headCoeffs_inWeighted_coordinateSecond_of_multiplicity_adapted_window

/-- info: 'SteklovLean.HuberOssermanWeights.continuous_modelConformalComplexFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.continuous_modelConformalComplexFactor

/-- info: 'SteklovLean.HuberOssermanWeights.modelConformalComplexFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.modelConformalComplexFactor_pos

/-- info: 'SteklovLean.HuberOssermanWeights.modelConformalComplexFactor_add_two_pi_mul_I'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.modelConformalComplexFactor_add_two_pi_mul_I

/-- info: 'SteklovLean.HuberOssermanWeights.exists_modelConformalComplexLaplacian_eq_zero_of_meromorphicAt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.exists_modelConformalComplexLaplacian_eq_zero_of_meromorphicAt

/-- info: 'SteklovLean.HuberOssermanWeights.harmonicAt_iff_eventually_modelConformalComplexLaplacian_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.harmonicAt_iff_eventually_modelConformalComplexLaplacian_eq_zero

/-- info: 'SteklovLean.HuberOssermanWeights.conformalCoordinateLaplacian_model_cylinderRealPartPullback_eq_zero_of_analyticOnNhd_tail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.conformalCoordinateLaplacian_model_cylinderRealPartPullback_eq_zero_of_analyticOnNhd_tail

/-- info: 'SteklovLean.HuberOssermanWeights.exists_model_conformalCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_meromorphicAt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.exists_model_conformalCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_meromorphicAt

/-- info: 'SteklovLean.HuberOssermanWeights.sq_norm_deriv_punctureExp_mul_modelConformalDensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanWeights.sq_norm_deriv_punctureExp_mul_modelConformalDensity

end AxiomCheck
