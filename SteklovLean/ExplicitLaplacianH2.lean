module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.BesselH2MeasureSobolev
public import SteklovLean.Elliptic
public import SteklovLean.CompactSupportH2Rellich

@[expose] public section

/-!
# An explicit Fourier H² operator from a value and its Laplacian

The Bessel identity
`(1 - (2π)⁻² Δ)f = 𝓕⁻((1 + ‖ξ‖²) 𝓕f)`
makes the multiplier realization of `H²` explicit.  This file packages the resulting bounded
linear operator before imposing the distributional identity that identifies its spatial reading
with the input value.
-/

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped Real Laplacian SchwartzMap

namespace SteklovLean.ExplicitLaplacianH2

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SeminormedAddCommGroup X] [NormedSpace ℂ X]

/-- The positive elliptic normalization appearing in the Bessel identity. -/
def laplacianCoefficient : ℂ := (((2 * π) ^ 2 : ℝ)⁻¹ : ℝ)

/-- The physical `L²` Bessel multiplier obtained from a value and its Laplacian reading. -/
def ellipticCombination
    (value laplacian : X →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    X →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  value - laplacianCoefficient • laplacian

/-- Explicit bounded map into the weighted-measure realization of Fourier `H²`. -/
def operator (value laplacian : X →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    X →L[ℂ] Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) :=
  BesselH2MeasureSobolev.fromMultiplier.toContinuousLinearMap.comp
    ((Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.toContinuousLinearMap.comp
      (ellipticCombination value laplacian))

/-- The new `H²` norm is exactly the ordinary `L²` norm of the physical elliptic combination. -/
theorem norm_operator_apply (value laplacian : X →L[ℂ] Lp ℂ 2 (volume : Measure E)) (x : X) :
    ‖operator value laplacian x‖ = ‖ellipticCombination value laplacian x‖ := by
  simp only [operator, ContinuousLinearMap.comp_apply]
  change ‖BesselH2MeasureSobolev.fromMultiplier
    (Lp.fourierTransformₗᵢ E ℂ (ellipticCombination value laplacian x))‖ = _
  rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]

/-- Quantitative bound in terms of the two supplied `L²` readings. -/
theorem norm_operator_apply_le (value laplacian : X →L[ℂ] Lp ℂ 2 (volume : Measure E)) (x : X) :
    ‖operator value laplacian x‖ ≤
      ‖value x‖ + ‖laplacianCoefficient‖ * ‖laplacian x‖ := by
  rw [norm_operator_apply]
  change ‖value x - laplacianCoefficient • laplacian x‖ ≤ _
  calc
    _ ≤ ‖value x‖ + ‖laplacianCoefficient • laplacian x‖ := norm_sub_le _ _
    _ = _ := by rw [norm_smul]

/-- If the second reading is the distributional Laplacian of the first, the explicit Fourier
`H²` class has exactly the first reading as its inverse Fourier transform. -/
theorem toSpatialL2_from_laplacian (f lap : Lp ℂ 2 (volume : Measure E))
    (hΔ : Δ (f : 𝓢'(E, ℂ)) = (lap : 𝓢'(E, ℂ))) :
    let q : Lp ℂ 2 (volume : Measure E) := f - laplacianCoefficient • lap
    let u : Lp ℂ 2 (volume : Measure E) := 𝓕 q
    GlobalH2FrequencyMeasure.toSpatialL2 E
      (BesselH2MeasureSobolev.fromMultiplier u) = f := by
  dsimp only
  let q : Lp ℂ 2 (volume : Measure E) := f - laplacianCoefficient • lap
  let u : Lp ℂ 2 (volume : Measure E) := 𝓕 q
  let F := BesselH2MeasureSobolev.fromMultiplier u
  let g := GlobalH2FrequencyMeasure.toFrequencyL2 E F
  let s : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ g
  have hweight :
      smulLeftCLM ℂ (fun ξ : E ↦ (BesselH2MeasureSobolev.weight ξ : ℂ))
          (g : 𝓢'(E, ℂ)) = (u : 𝓢'(E, ℂ)) := by
    ext φ
    rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    have hw := BesselH2MeasureSobolev.weighted_toFrequencyL2_fromMultiplier_ae u
    filter_upwards [hw] with ξ hξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (by
      unfold BesselH2MeasureSobolev.weight
      fun_prop)]
    dsimp [g, F] at hξ
    change ((BesselH2MeasureSobolev.weight ξ : ℂ) * φ ξ) * (g : E → ℂ) ξ =
      φ ξ * (u : E → ℂ) ξ
    change (BesselH2MeasureSobolev.weight ξ : ℂ) * (g : E → ℂ) ξ =
      (u : E → ℂ) ξ at hξ
    rw [← hξ]
    ring
  have hsFourier : 𝓕 (s : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ)) := by
    rw [show (s : 𝓢'(E, ℂ)) = 𝓕⁻ (g : 𝓢'(E, ℂ)) by
      exact (Lp.fourierInv_toTemperedDistribution_eq g).symm]
    simp
  have hbq : besselPotential E ℂ 2 (s : 𝓢'(E, ℂ)) = (q : 𝓢'(E, ℂ)) := by
    have hFourier : 𝓕 (besselPotential E ℂ 2 (s : 𝓢'(E, ℂ))) =
        𝓕 (q : 𝓢'(E, ℂ)) := by
      rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply, hsFourier]
      calc
        smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ))
            (g : 𝓢'(E, ℂ)) =
            smulLeftCLM ℂ (fun x : E ↦ (BesselH2MeasureSobolev.weight x : ℂ))
              (g : 𝓢'(E, ℂ)) := by
                congr 2
                funext ξ
                norm_num [BesselH2MeasureSobolev.weight]
        _ = (u : 𝓢'(E, ℂ)) := hweight
        _ = 𝓕 (q : 𝓢'(E, ℂ)) := by
          simpa only [u] using (Lp.fourier_toTemperedDistribution_eq q).symm
    exact (FourierTransform.fourierEquiv ℂ (𝓢'(E, ℂ))).injective hFourier
  have hqf : (q : 𝓢'(E, ℂ)) = besselPotential E ℂ 2 (f : 𝓢'(E, ℂ)) := by
    rw [Elliptic.besselPotential_two_eq, hΔ]
    change ((f - laplacianCoefficient • lap : Lp ℂ 2 (volume : Measure E)) :
      𝓢'(E, ℂ)) = _
    change (Lp.toTemperedDistributionCLM ℂ volume 2)
      (f - laplacianCoefficient • lap) = _
    rw [map_sub, map_smul]
    simp only [laplacianCoefficient, Complex.coe_smul]
    rfl
  have hbs : besselPotential E ℂ 2 (s : 𝓢'(E, ℂ)) =
      besselPotential E ℂ 2 (f : 𝓢'(E, ℂ)) := hbq.trans hqf
  have hsf : (s : 𝓢'(E, ℂ)) = (f : 𝓢'(E, ℂ)) := by
    have h := congrArg (besselPotential E ℂ (-2)) hbs
    simpa using h
  have hinj : Function.Injective
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  exact hinj hsf

/-- Operator form of `toSpatialL2_from_laplacian`. -/
theorem toSpatialL2_operator (value laplacian : X →L[ℂ] Lp ℂ 2 (volume : Measure E))
    (hΔ : ∀ x, Δ (value x : 𝓢'(E, ℂ)) = (laplacian x : 𝓢'(E, ℂ))) (x : X) :
    GlobalH2FrequencyMeasure.toSpatialL2 E (operator value laplacian x) = value x := by
  change GlobalH2FrequencyMeasure.toSpatialL2 E
    (BesselH2MeasureSobolev.fromMultiplier
      (𝓕 (value x - laplacianCoefficient • laplacian x))) = value x
  exact toSpatialL2_from_laplacian (value x) (laplacian x) (hΔ x)

/-- If every value reading is fixed by projection onto one measurable finite-measure set, the
explicit operator lands in the supported `H²` submodule used by the Rellich theorem. -/
def supportedOperator {K : Set E} (hK : MeasurableSet K)
    [IsFiniteMeasure ((volume : Measure E).restrict K)]
    (value laplacian : X →L[ℂ] Lp ℂ 2 (volume : Measure E))
    (hΔ : ∀ x, Δ (value x : 𝓢'(E, ℂ)) = (laplacian x : 𝓢'(E, ℂ)))
    (hprojection : ∀ x, CompactSupportH2Rellich.spatialProjection hK (value x) = value x) :
    X →L[ℂ] CompactSupportH2Rellich.SupportedH2 hK :=
  (operator value laplacian).codRestrict _ fun x ↦ by
    change GlobalH2FrequencyMeasure.toSpatialL2 E (operator value laplacian x) -
      CompactSupportH2Rellich.spatialProjection hK
        (GlobalH2FrequencyMeasure.toSpatialL2 E (operator value laplacian x)) = 0
    rw [toSpatialL2_operator value laplacian hΔ x, hprojection x, sub_self]

/-- Forgetting the support proof recovers the explicit Fourier `H²` operator exactly. -/
theorem supportedSubtype_comp_supportedOperator {K : Set E} (hK : MeasurableSet K)
    [IsFiniteMeasure ((volume : Measure E).restrict K)]
    (value laplacian : X →L[ℂ] Lp ℂ 2 (volume : Measure E))
    (hΔ : ∀ x, Δ (value x : 𝓢'(E, ℂ)) = (laplacian x : 𝓢'(E, ℂ)))
    (hprojection : ∀ x, CompactSupportH2Rellich.spatialProjection hK (value x) = value x) :
    (CompactSupportH2Rellich.supportedSubtype hK).comp
      (supportedOperator hK value laplacian hΔ hprojection) = operator value laplacian := by
  rfl

/-- Compact-support Rellich applied to the explicit value/Laplacian operator. -/
theorem isCompactOperator_inclusion_comp_operator {K : Set E} (hK : MeasurableSet K)
    [IsFiniteMeasure ((volume : Measure E).restrict K)] {R : ℝ} (hR : 0 ≤ R)
    (hKR : ∀ x ∈ K, ‖x‖ ≤ R)
    (value laplacian : X →L[ℂ] Lp ℂ 2 (volume : Measure E))
    (hΔ : ∀ x, Δ (value x : 𝓢'(E, ℂ)) = (laplacian x : 𝓢'(E, ℂ)))
    (hprojection : ∀ x, CompactSupportH2Rellich.spatialProjection hK (value x) = value x) :
    IsCompactOperator ((GlobalH2FrequencyMeasure.inclusion E).comp
      (operator value laplacian)) := by
  have hc := (CompactSupportH2Rellich.isCompactOperator_supported_inclusion hK hR hKR).comp_clm
    (supportedOperator hK value laplacian hΔ hprojection)
  have heq :
      (⇑((GlobalH2FrequencyMeasure.inclusion E).comp
          (CompactSupportH2Rellich.supportedSubtype hK)) ∘
        ⇑(supportedOperator hK value laplacian hΔ hprojection)) =
      ⇑((GlobalH2FrequencyMeasure.inclusion E).comp (operator value laplacian)) := by
    funext x
    rfl
  rw [heq] at hc
  exact hc

end SteklovLean.ExplicitLaplacianH2

section AxiomCheck

/-- info: 'SteklovLean.ExplicitLaplacianH2.operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitLaplacianH2.operator

/-- info: 'SteklovLean.ExplicitLaplacianH2.norm_operator_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitLaplacianH2.norm_operator_apply

/-- info: 'SteklovLean.ExplicitLaplacianH2.norm_operator_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitLaplacianH2.norm_operator_apply_le

/-- info: 'SteklovLean.ExplicitLaplacianH2.toSpatialL2_from_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitLaplacianH2.toSpatialL2_from_laplacian

/-- info: 'SteklovLean.ExplicitLaplacianH2.toSpatialL2_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitLaplacianH2.toSpatialL2_operator

/-- info: 'SteklovLean.ExplicitLaplacianH2.supportedOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitLaplacianH2.supportedOperator

/-- info: 'SteklovLean.ExplicitLaplacianH2.supportedSubtype_comp_supportedOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitLaplacianH2.supportedSubtype_comp_supportedOperator

/-- info: 'SteklovLean.ExplicitLaplacianH2.isCompactOperator_inclusion_comp_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitLaplacianH2.isCompactOperator_inclusion_comp_operator

end AxiomCheck
