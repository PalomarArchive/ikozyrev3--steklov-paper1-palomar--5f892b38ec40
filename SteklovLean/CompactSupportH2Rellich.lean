module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.GlobalH2FrequencyMeasure
public import SteklovLean.FourierL1L2Compatibility
public import SteklovLean.CompactSupportFourierOperator

@[expose] public section

/-!
# Fourier Rellich compactness for a common spatial support

This file defines the Fourier-side `H²` subspace whose inverse Plancherel transforms are supported
in one measurable finite-measure set.  It packages the exact restriction and zero-extension maps
used to factor every bounded-frequency part through the compact-support Fourier operator.
-/

noncomputable section

open MeasureTheory Metric Set Filter FourierTransform
open scoped ENNReal Real BoundedContinuousFunction

namespace SteklovLean.CompactSupportH2Rellich

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {K : Set V} (hK : MeasurableSet K) [IsFiniteMeasure (volume.restrict K)]

/-- Restrict the inverse Plancherel transform of an `H²` Fourier class to `K`. -/
def spatialRestriction :
    Lp ℂ 2 (GlobalH2FrequencyMeasure.measure V) →L[ℂ] Lp ℂ 2 (volume.restrict K) :=
  (LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
    (Measure.restrict_le_self : volume.restrict K ≤ (volume : Measure V))).comp
      (GlobalH2FrequencyMeasure.toSpatialL2 V)

/-- Project a physical `L²` class onto the part supported in `K`. -/
def spatialProjection :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  (RestrictedLpZeroExtension.zeroExtension (𝕜 := ℂ) (p := 2) volume hK).toContinuousLinearMap.comp
    (LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
      (Measure.restrict_le_self : volume.restrict K ≤ (volume : Measure V)))

omit [IsFiniteMeasure (volume.restrict K)] in
/-- Projecting an `L²` class that vanishes almost everywhere off `K` does nothing. -/
theorem spatialProjection_eq_self_of_ae_zero
    (u : Lp ℂ 2 (volume : Measure V))
    (hz : ∀ᵐ x ∂volume, x ∉ K → u x = 0) :
    spatialProjection hK u = u := by
  let r : Lp ℂ 2 (volume.restrict K) :=
    LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
      (Measure.restrict_le_self : volume.restrict K ≤ (volume : Measure V)) u
  have hr : (r : V → ℂ) =ᵐ[volume.restrict K] (u : V → ℂ) := by
    exact LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
      (E := ℂ) (p := 2) (μ := (volume : Measure V))
      (ν := volume.restrict K) Measure.restrict_le_self u
  have hext := RestrictedLpZeroExtension.zeroExtension_coe_ae
    (𝕜 := ℂ) (p := 2) volume hK r hr
  apply Lp.ext
  have hind : K.indicator (u : V → ℂ) =ᵐ[volume] (u : V → ℂ) := by
    filter_upwards [hz] with x hx
    by_cases hxK : x ∈ K
    · simp [hxK]
    · simp [hxK, hx hxK]
  have hp :
      ((spatialProjection hK u : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume]
        K.indicator (u : V → ℂ) := by
    simpa [spatialProjection, r, ContinuousLinearMap.comp_apply] using hext
  exact hp.trans hind

/-- The part of the inverse Fourier transform outside `K`. -/
def supportDefect :
    Lp ℂ 2 (GlobalH2FrequencyMeasure.measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  GlobalH2FrequencyMeasure.toSpatialL2 V -
    (spatialProjection hK).comp (GlobalH2FrequencyMeasure.toSpatialL2 V)

/-- Fourier-side `H²` classes whose inverse transforms are supported in `K`. -/
def SupportedH2 : Submodule ℂ (Lp ℂ 2 (GlobalH2FrequencyMeasure.measure V)) :=
  (supportDefect hK).toLinearMap.ker

/-- Forget the common-support condition. -/
def supportedSubtype : SupportedH2 hK →L[ℂ] Lp ℂ 2 (GlobalH2FrequencyMeasure.measure V) :=
  (SupportedH2 hK).subtypeL

omit [IsFiniteMeasure (volume.restrict K)] in
/-- A member of `SupportedH2` is exactly reconstructed by restricting its inverse transform to
`K` and extending it by zero. -/
theorem toSpatialL2_eq_zeroExtension (f : SupportedH2 (V := V) hK) :
    GlobalH2FrequencyMeasure.toSpatialL2 V f =
      RestrictedLpZeroExtension.zeroExtension (𝕜 := ℂ) (p := 2) volume hK
        (spatialRestriction (V := V) (K := K) f) := by
  have hf := f.property
  change GlobalH2FrequencyMeasure.toSpatialL2 V f -
      RestrictedLpZeroExtension.zeroExtension (𝕜 := ℂ) (p := 2) volume hK
        (spatialRestriction (V := V) (K := K) f) = 0 at hf
  exact sub_eq_zero.mp hf

/-- The `L¹` and `L²` zero extensions of the same restricted `L²` class have the same
representative. -/
theorem compactSupport_coe_ae_zeroExtension (u : Lp ℂ 2 (volume.restrict K)) :
    (CompactSupportL2ToL1.compactSupport (𝕜 := ℂ) volume hK u : V → ℂ) =ᵐ[volume]
      (RestrictedLpZeroExtension.zeroExtension (𝕜 := ℂ) (p := 2) volume hK u : V → ℂ) := by
  exact (CompactSupportL2ToL1.compactSupport_coe_ae (𝕜 := ℂ) volume hK u).trans
    (RestrictedLpZeroExtension.zeroExtension_coe_ae (𝕜 := ℂ) (p := 2) volume hK u
      Filter.EventuallyEq.rfl).symm

/-- The Fourier representative of a supported `H²` class is the classical Fourier integral of
its restricted physical-space representative. -/
theorem frequency_coe_ae_eq_classical (f : SupportedH2 (V := V) hK) :
    (f.1 : V → ℂ) =ᵐ[volume]
      (Real.Lp.fourierTransform
        (CompactSupportL2ToL1.compactSupport (𝕜 := ℂ) volume hK
          (spatialRestriction (V := V) (K := K) f)) : V → ℂ) := by
  let u : Lp ℂ 2 (volume.restrict K) := spatialRestriction (V := V) (K := K) f
  let z : Lp ℂ 2 (volume : Measure V) :=
    RestrictedLpZeroExtension.zeroExtension (𝕜 := ℂ) (p := 2) volume hK u
  let z₁ : Lp ℂ 1 (volume : Measure V) :=
    CompactSupportL2ToL1.compactSupport (𝕜 := ℂ) volume hK u
  have hspace : GlobalH2FrequencyMeasure.toSpatialL2 V f = z :=
    toSpatialL2_eq_zeroExtension hK f
  have hfreq : GlobalH2FrequencyMeasure.toFrequencyL2 V f = 𝓕 z := by
    calc
      GlobalH2FrequencyMeasure.toFrequencyL2 V f =
          𝓕 (GlobalH2FrequencyMeasure.toSpatialL2 V f) := by
        exact (fourier_fourierInv_eq (GlobalH2FrequencyMeasure.toFrequencyL2 V f)).symm
      _ = 𝓕 z := by rw [hspace]
  have hfread :
      (GlobalH2FrequencyMeasure.toFrequencyL2 V f : V → ℂ) =ᵐ[volume] (f.1 : V → ℂ) :=
    LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
      (E := ℂ) (p := 2) (μ := GlobalH2FrequencyMeasure.measure V)
      (ν := (volume : Measure V)) (GlobalH2FrequencyMeasure.volume_le V) f
  have hz := FourierL1L2Compatibility.fourier_ae_eq_of_coe_ae_eq z₁ z
    (compactSupport_coe_ae_zeroExtension hK u)
  have hfreq_ae :
      (GlobalH2FrequencyMeasure.toFrequencyL2 V f : V → ℂ) =ᵐ[volume]
        ((𝓕 z : Lp ℂ 2 (volume : Measure V)) : V → ℂ) := by
    rw [hfreq]
  exact hfread.symm.trans (hfreq_ae.trans hz)

/-- On every frequency ball, the supported `H² → H¹` inclusion is exactly the already
constructed compact-support Fourier operator applied to the physical restriction. -/
theorem ballRestriction_supported_eq (S : ℝ) :
    (GlobalH1FrequencyMeasure.ballRestriction V S).comp
        ((GlobalH2FrequencyMeasure.inclusion V).comp (supportedSubtype (V := V) hK)) =
      (CompactSupportFourierOperator.lowFrequencyLpOperator hK
        (GlobalH1FrequencyMeasure.ballMeasure V S)
        (FrequencyBallH1Measure.inclusion V S)).comp
          ((spatialRestriction (V := V) (K := K)).comp (supportedSubtype (V := V) hK)) := by
  ext f
  let hmp := measurePreserving_subtype_coe (μa := GlobalH1FrequencyMeasure.measure V)
    (measurableSet_closedBall : MeasurableSet (closedBall (0 : V) S))
  have hleft := GlobalH1FrequencyMeasure.ballRestriction_coe_ae V S
    (GlobalH2FrequencyMeasure.inclusion V f)
  have hincl := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ)
    (E := ℂ) (p := 2) (μ := GlobalH2FrequencyMeasure.measure V)
    (ν := GlobalH1FrequencyMeasure.measure V) (GlobalH2FrequencyMeasure.h1Measure_le V) f.1
  have hclassVolume := frequency_coe_ae_eq_classical hK f
  have hclassH1 :=
    (withDensity_absolutelyContinuous (volume : Measure V)
      (fun ξ : V ↦ ENNReal.ofReal (1 + ‖ξ‖ ^ 2))).ae_eq hclassVolume
  have hclassBall := hmp.quasiMeasurePreserving.ae_eq_comp
    ((hincl.trans hclassH1).filter_mono (ae_mono Measure.restrict_le_self))
  have hright := BoundedContinuousFunction.coeFn_toLp 2
    (GlobalH1FrequencyMeasure.ballMeasure V S) ℂ
    (CompactSupportFourierOperator.lowFrequencyOperator hK
      (FrequencyBallH1Measure.inclusion V S)
      (spatialRestriction (V := V) (K := K) f))
  filter_upwards [hleft, hclassBall, hright] with ξ hleftξ hclassξ hrightξ
  have hclassξ' :
      ((GlobalH2FrequencyMeasure.inclusion V f : _) : V → ℂ) ξ =
        (Real.Lp.fourierTransform
          (CompactSupportL2ToL1.compactSupport (𝕜 := ℂ) volume hK
            (spatialRestriction (V := V) (K := K) f))) ξ := by
    simpa [GlobalH2FrequencyMeasure.inclusion, Function.comp_apply] using hclassξ
  change
    ((GlobalH1FrequencyMeasure.ballRestriction V S
      (GlobalH2FrequencyMeasure.inclusion V f) :
        Lp ℂ 2 (GlobalH1FrequencyMeasure.ballMeasure V S)) : _ → ℂ) ξ =
      ((CompactSupportFourierOperator.lowFrequencyLpOperator hK
        (GlobalH1FrequencyMeasure.ballMeasure V S)
        (FrequencyBallH1Measure.inclusion V S)
        (spatialRestriction (V := V) (K := K) f) :
          Lp ℂ 2 (GlobalH1FrequencyMeasure.ballMeasure V S)) : _ → ℂ) ξ
  rw [hleftξ]
  change ((GlobalH2FrequencyMeasure.inclusion V f : _ ) : V → ℂ) ξ =
    (((BoundedContinuousFunction.toLp 2 (GlobalH1FrequencyMeasure.ballMeasure V S) ℂ)
      (CompactSupportFourierOperator.lowFrequencyOperator hK
        (FrequencyBallH1Measure.inclusion V S)
        (spatialRestriction (V := V) (K := K) f)) :
          Lp ℂ 2 (GlobalH1FrequencyMeasure.ballMeasure V S)) : _ → ℂ) ξ
  rw [hrightξ, hclassξ']
  rfl

/-- **Whole-space Rellich theorem with common support.**  On Fourier-side `H²` classes whose
inverse transforms have one fixed bounded measurable support, the inclusion into Fourier-side
`H¹` is compact. -/
theorem isCompactOperator_supported_inclusion
    {R : ℝ} (hR : 0 ≤ R) (hKR : ∀ x ∈ K, ‖x‖ ≤ R) :
    IsCompactOperator
      ((GlobalH2FrequencyMeasure.inclusion V).comp (supportedSubtype (V := V) hK)) := by
  apply GlobalH2FrequencyMeasure.isCompactOperator_inclusion_comp_of_compact_balls V
    (supportedSubtype (V := V) hK)
  intro n
  rw [ballRestriction_supported_eq hK (n + 1 : ℝ)]
  exact (GlobalH1FrequencyMeasure.isCompactOperator_ball hK (n + 1 : ℝ) hR hKR).comp_clm
    ((spatialRestriction (V := V) (K := K)).comp (supportedSubtype (V := V) hK))

end SteklovLean.CompactSupportH2Rellich

section AxiomCheck

/-- info: 'SteklovLean.CompactSupportH2Rellich.SupportedH2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportH2Rellich.SupportedH2

/-- info: 'SteklovLean.CompactSupportH2Rellich.spatialProjection_eq_self_of_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportH2Rellich.spatialProjection_eq_self_of_ae_zero

/-- info: 'SteklovLean.CompactSupportH2Rellich.frequency_coe_ae_eq_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportH2Rellich.frequency_coe_ae_eq_classical

/-- info: 'SteklovLean.CompactSupportH2Rellich.ballRestriction_supported_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportH2Rellich.ballRestriction_supported_eq

/-- info: 'SteklovLean.CompactSupportH2Rellich.isCompactOperator_supported_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportH2Rellich.isCompactOperator_supported_inclusion

end AxiomCheck
