module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.ExplicitLaplacianH2

@[expose] public section

/-!
# Real weak Laplacian readings as Fourier H² classes

The geometric weak jets in Paper 1 are real.  This file complexifies their `L²` value and
Laplacian slots and applies the explicit Bessel `H²` construction without changing the real
source space.
-/

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped Real Laplacian SchwartzMap

namespace SteklovLean.RealLaplacianH2

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise complexification of a real `L²` class, as a bounded real-linear map. -/
def complexifyL2 :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  Complex.ofRealCLM.compLpL 2 volume

/-- Real part on complex `L²`, used to return Fourier readings to the geometric carrier. -/
def realPartL2 :
    Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  Complex.reCLM.compLpL 2 volume

/-- The complexification has the literal pointwise real embedding almost everywhere. -/
theorem complexifyL2_coe_ae (f : Lp ℝ 2 (volume : Measure E)) :
    (complexifyL2 f : E → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) :=
  ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM f

/-- `complexifyL2` agrees with the `MemLp.ofReal` construction used by the weak-distribution API. -/
theorem complexifyL2_eq_ofReal_toLp (f : Lp ℝ 2 (volume : Measure E)) :
    complexifyL2 f = (Lp.memLp f).ofReal.toLp (fun x ↦ (f x : ℂ)) := by
  apply Lp.ext
  exact (complexifyL2_coe_ae f).trans (Lp.memLp f).ofReal.coeFn_toLp.symm

/-- Taking the real part after complexification is the identity on real `L²`. -/
theorem realPartL2_complexifyL2 (f : Lp ℝ 2 (volume : Measure E)) :
    realPartL2 (complexifyL2 f) = f := by
  apply Lp.ext
  have hr : (realPartL2 (complexifyL2 f) : E → ℝ) =ᵐ[volume]
      fun x ↦ Complex.reCLM (complexifyL2 f x) := by
    simpa only [realPartL2] using
      ContinuousLinearMap.coeFn_compLpL Complex.reCLM (complexifyL2 f)
  filter_upwards [hr, complexifyL2_coe_ae f] with x hrx hc
  rw [hrx, hc]
  rfl

/-- Complexification preserves the `L²` norm exactly. -/
theorem norm_complexifyL2 (f : Lp ℝ 2 (volume : Measure E)) :
    ‖complexifyL2 f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_enorm_ae (Lp.memLp _).aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable
  filter_upwards [complexifyL2_coe_ae f] with x hx
  rw [hx]
  simp only [enorm_eq_nnnorm]
  norm_cast

/-- Explicit Fourier `H²` operator on a real source, using real value and Laplacian readings. -/
def operator (value laplacian : X →L[ℝ] Lp ℝ 2 (volume : Measure E)) :
    X →L[ℝ] Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) :=
  (BesselH2MeasureSobolev.fromMultiplier.toContinuousLinearMap.restrictScalars ℝ).comp
    (((Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
      ((complexifyL2 (E := E)).comp
        (value - (((2 * π) ^ 2 : ℝ)⁻¹) • laplacian)))

/-- The Fourier `H²` norm is exactly the real `L²` norm of the elliptic combination. -/
theorem norm_operator_apply (value laplacian : X →L[ℝ] Lp ℝ 2 (volume : Measure E)) (x : X) :
    ‖operator value laplacian x‖ =
      ‖value x - (((2 * π) ^ 2 : ℝ)⁻¹) • laplacian x‖ := by
  let q := value x - (((2 * π) ^ 2 : ℝ)⁻¹) • laplacian x
  change ‖BesselH2MeasureSobolev.fromMultiplier (𝓕 (complexifyL2 q))‖ = ‖q‖
  calc
    _ = ‖𝓕 (complexifyL2 q)‖ := LinearIsometry.norm_map _ _
    _ = ‖complexifyL2 q‖ := LinearIsometryEquiv.norm_map _ _
    _ = ‖q‖ := norm_complexifyL2 q

/-- If the complexified second reading is the distributional Laplacian, the physical reading of
the real-source Fourier `H²` operator is exactly the complexified value slot. -/
theorem toSpatialL2_operator (value laplacian : X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hΔ : ∀ x, Δ (complexifyL2 (value x) : 𝓢'(E, ℂ)) =
      (complexifyL2 (laplacian x) : 𝓢'(E, ℂ))) (x : X) :
    GlobalH2FrequencyMeasure.toSpatialL2 E (operator value laplacian x) =
      complexifyL2 (value x) := by
  change GlobalH2FrequencyMeasure.toSpatialL2 E
    (BesselH2MeasureSobolev.fromMultiplier
      (𝓕 (complexifyL2 (value x - (((2 * π) ^ 2 : ℝ)⁻¹) • laplacian x)))) = _
  have hc : complexifyL2 (value x - (((2 * π) ^ 2 : ℝ)⁻¹) • laplacian x) =
      complexifyL2 (value x) - ExplicitLaplacianH2.laplacianCoefficient •
        complexifyL2 (laplacian x) := by
    rw [map_sub, map_smul]
    rfl
  rw [hc]
  exact ExplicitLaplacianH2.toSpatialL2_from_laplacian
    (complexifyL2 (value x)) (complexifyL2 (laplacian x)) (hΔ x)

/-- Real-source version of the common-support `H²` operator. -/
def supportedOperator {K : Set E} (hK : MeasurableSet K)
    [IsFiniteMeasure ((volume : Measure E).restrict K)]
    (value laplacian : X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hΔ : ∀ x, Δ (complexifyL2 (value x) : 𝓢'(E, ℂ)) =
      (complexifyL2 (laplacian x) : 𝓢'(E, ℂ)))
    (hprojection : ∀ x, CompactSupportH2Rellich.spatialProjection hK
      (complexifyL2 (value x)) = complexifyL2 (value x)) :
    X →L[ℝ] CompactSupportH2Rellich.SupportedH2 hK :=
  (operator value laplacian).codRestrict
    ((CompactSupportH2Rellich.SupportedH2 hK).restrictScalars ℝ) fun x ↦ by
    change GlobalH2FrequencyMeasure.toSpatialL2 E (operator value laplacian x) -
      CompactSupportH2Rellich.spatialProjection hK
        (GlobalH2FrequencyMeasure.toSpatialL2 E (operator value laplacian x)) = 0
    rw [toSpatialL2_operator value laplacian hΔ x, hprojection x, sub_self]

/-- The real-source localized value/Laplacian operator is compact after the `H² → H¹`
inclusion. -/
theorem isCompactOperator_inclusion_comp_operator {K : Set E} (hK : MeasurableSet K)
    [IsFiniteMeasure ((volume : Measure E).restrict K)] {R : ℝ} (hR : 0 ≤ R)
    (hKR : ∀ x ∈ K, ‖x‖ ≤ R)
    (value laplacian : X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hΔ : ∀ x, Δ (complexifyL2 (value x) : 𝓢'(E, ℂ)) =
      (complexifyL2 (laplacian x) : 𝓢'(E, ℂ)))
    (hprojection : ∀ x, CompactSupportH2Rellich.spatialProjection hK
      (complexifyL2 (value x)) = complexifyL2 (value x)) :
    IsCompactOperator ((GlobalH2FrequencyMeasure.inclusion E).restrictScalars ℝ |>.comp
      (operator value laplacian)) := by
  have hc := (CompactSupportH2Rellich.isCompactOperator_supported_inclusion hK hR hKR).comp_clm
    (supportedOperator hK value laplacian hΔ hprojection)
  have heq :
      (⇑((GlobalH2FrequencyMeasure.inclusion E).comp
          (CompactSupportH2Rellich.supportedSubtype hK)) ∘
        ⇑(supportedOperator hK value laplacian hΔ hprojection)) =
      ⇑((GlobalH2FrequencyMeasure.inclusion E).restrictScalars ℝ |>.comp
        (operator value laplacian)) := by
    funext x
    change GlobalH2FrequencyMeasure.inclusion E
      ((supportedOperator hK value laplacian hΔ hprojection x).1) =
      GlobalH2FrequencyMeasure.inclusion E (operator value laplacian x)
    congr 1
  rw [heq] at hc
  exact hc

end SteklovLean.RealLaplacianH2

section AxiomCheck

/-- info: 'SteklovLean.RealLaplacianH2.realPartL2_complexifyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealLaplacianH2.realPartL2_complexifyL2

/-- info: 'SteklovLean.RealLaplacianH2.complexifyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealLaplacianH2.complexifyL2

/-- info: 'SteklovLean.RealLaplacianH2.complexifyL2_eq_ofReal_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealLaplacianH2.complexifyL2_eq_ofReal_toLp

/-- info: 'SteklovLean.RealLaplacianH2.norm_complexifyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealLaplacianH2.norm_complexifyL2

/-- info: 'SteklovLean.RealLaplacianH2.operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealLaplacianH2.operator

/-- info: 'SteklovLean.RealLaplacianH2.norm_operator_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealLaplacianH2.norm_operator_apply

/-- info: 'SteklovLean.RealLaplacianH2.toSpatialL2_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealLaplacianH2.toSpatialL2_operator

/-- info: 'SteklovLean.RealLaplacianH2.supportedOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealLaplacianH2.supportedOperator

/-- info: 'SteklovLean.RealLaplacianH2.isCompactOperator_inclusion_comp_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealLaplacianH2.isCompactOperator_inclusion_comp_operator

end AxiomCheck
