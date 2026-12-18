module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.FrequencyBallH1Measure
public import SteklovLean.LpMeasureRestriction
public import SteklovLean.LpMeasureSplit
public import SteklovLean.TotallyBoundedByRestrictions
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

/-!
# The global Bessel H¹ measure and its ball restrictions

This module places all frequency balls inside one global weighted `L²` space.  The resulting
restriction maps let the compact low-frequency theorem and the high-frequency tail estimate speak
about the same Fourier class.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace SteklovLean.GlobalH1FrequencyMeasure

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The global measure with Bessel `H¹` density. -/
def measure : Measure V :=
  volume.withDensity (fun ξ : V ↦ ENNReal.ofReal (1 + ‖ξ‖ ^ 2))

/-- Unweighted frequency `L²` is dominated by the Bessel `H¹` measure. -/
theorem volume_le : (volume : Measure V) ≤ measure V := by
  calc
    (volume : Measure V) = volume.withDensity 1 := withDensity_one.symm
    _ ≤ measure V := by
      apply withDensity_mono
      filter_upwards with ξ
      rw [Pi.one_apply, ENNReal.one_le_ofReal]
      nlinarith [sq_nonneg ‖ξ‖]

/-- Forget the Bessel weight and read an `H¹` Fourier class in ordinary frequency `L²`. -/
def toFrequencyL2 : Lp ℂ 2 (measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2) (volume_le V)

/-- The physical-space value obtained from a Fourier-side Bessel `H¹` class. -/
def toSpatialL2 : Lp ℂ 2 (measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
    (toFrequencyL2 V)

/-- The physical value norm is bounded by the Fourier-side `H¹` norm. -/
theorem norm_toSpatialL2_le (f : Lp ℂ 2 (measure V)) : ‖toSpatialL2 V f‖ ≤ ‖f‖ := by
  change ‖(Lp.fourierTransformₗᵢ V ℂ).symm (toFrequencyL2 V f)‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  exact LpMeasureRestriction.norm_linear_le (𝕜 := ℂ) (volume_le V) f

/-- The global Bessel measure pulled back to the closed-ball subtype. -/
def ballMeasure (S : ℝ) : Measure (FrequencyBallH1Measure.Ball V S) :=
  Measure.comap Subtype.val (measure V)

noncomputable instance (S : ℝ) : IsFiniteMeasure (ballMeasure V S) where
  measure_univ_lt_top := by
    rw [ballMeasure, comap_subtype_coe_apply measurableSet_closedBall,
      image_univ, Subtype.range_val, measure, withDensity_apply _ measurableSet_closedBall]
    have hi : IntegrableOn (fun ξ : V ↦ 1 + ‖ξ‖ ^ 2) (closedBall (0 : V) S) volume :=
      ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : V) S) (by fun_prop)
    have hfin := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hfin
    have hnonneg (ξ : V) : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
    simpa only [Real.norm_of_nonneg (hnonneg _)] using hfin

/-- Restrict a global Bessel `H¹` class to a closed frequency ball. -/
def ballRestriction (S : ℝ) :
    Lp ℂ 2 (measure V) →L[ℂ] Lp ℂ 2 (ballMeasure V S) :=
  (Lp.compMeasurePreservingₗᵢ ℂ Subtype.val
      (measurePreserving_subtype_coe (μa := measure V) measurableSet_closedBall)).toContinuousLinearMap.comp
    (LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
      (Measure.restrict_le_self : (measure V).restrict (closedBall (0 : V) S) ≤ measure V))

/-- The bundled restriction reads the original representative on the ball. -/
theorem ballRestriction_coe_ae (S : ℝ) (f : Lp ℂ 2 (measure V)) :
    (ballRestriction V S f : FrequencyBallH1Measure.Ball V S → ℂ) =ᵐ[ballMeasure V S]
      fun ξ ↦ (f : V → ℂ) ξ := by
  let hmp := measurePreserving_subtype_coe (μa := measure V)
    (measurableSet_closedBall : MeasurableSet (closedBall (0 : V) S))
  have hr := LpMeasureRestriction.continuous_coe_ae (𝕜 := ℂ) (E := ℂ) (p := 2)
    (Measure.restrict_le_self : (measure V).restrict (closedBall (0 : V) S) ≤ measure V) f
  exact (Lp.coeFn_compMeasurePreserving _ hmp).trans
    (hmp.quasiMeasurePreserving.ae_eq_comp hr)

/-- The global class restricted to the complement of a frequency ball. -/
def tailRestriction (S : ℝ) :
    Lp ℂ 2 (measure V) →L[ℂ]
      Lp ℂ 2 ((measure V).restrict (closedBall (0 : V) S)ᶜ) :=
  LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
    (Measure.restrict_le_self : (measure V).restrict (closedBall (0 : V) S)ᶜ ≤ measure V)

/-- Passing from the ambient restriction to the ball subtype preserves its norm. -/
theorem norm_ballRestriction (S : ℝ) (f : Lp ℂ 2 (measure V)) :
    ‖ballRestriction V S f‖ =
      ‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
        (Measure.restrict_le_self :
          (measure V).restrict (closedBall (0 : V) S) ≤ measure V) f‖ := by
  exact Lp.norm_compMeasurePreserving _ _

/-- Total boundedness on every frequency ball and a uniformly small global tail imply total
boundedness in the global Bessel `H¹` space. -/
theorem totallyBounded_of_ball_restrictions (s : Set (Lp ℂ 2 (measure V)))
    (hball : ∀ n : ℕ, TotallyBounded (ballRestriction V (n + 1 : ℝ) '' s))
    (htail : ∀ ε > 0, ∃ n : ℕ, ∀ f ∈ s, ‖tailRestriction V (n + 1 : ℝ) f‖ < ε) :
    TotallyBounded s := by
  let G : ℕ → Type _ := fun n ↦ Lp ℂ 2 (ballMeasure V (n + 1 : ℝ))
  let r : ∀ n, Lp ℂ 2 (measure V) → G n := fun n ↦ ballRestriction V (n + 1 : ℝ)
  apply TotallyBoundedByRestrictions.of_restrictions G s r
  · intro ε hε
    obtain ⟨n, hn⟩ := htail (ε / 2) (half_pos hε)
    refine ⟨n, ?_⟩
    intro f hf g hg
    rw [dist_eq_norm, dist_eq_norm]
    apply le_of_lt
    calc
      ‖f - g‖ ≤
          ‖LpMeasureRestriction.continuous (𝕜 := ℂ) (E := ℂ) (p := 2)
            (Measure.restrict_le_self :
              (measure V).restrict (closedBall (0 : V) (n + 1 : ℝ)) ≤ measure V) (f - g)‖ +
          ‖tailRestriction V (n + 1 : ℝ) (f - g)‖ :=
        LpMeasureSplit.norm_le_restriction_add_compl (𝕜 := ℂ) (measure V)
          measurableSet_closedBall (f - g)
      _ = ‖r n f - r n g‖ + ‖tailRestriction V (n + 1 : ℝ) (f - g)‖ := by
        rw [← map_sub, norm_ballRestriction, map_sub]
      _ ≤ ‖r n f - r n g‖ +
          (‖tailRestriction V (n + 1 : ℝ) f‖ + ‖tailRestriction V (n + 1 : ℝ) g‖) := by
        gcongr
        rw [map_sub]
        exact norm_sub_le _ _
      _ < ‖r n f - r n g‖ + ε := by
        gcongr
        exact (add_lt_add (hn f hf) (hn g hg)).trans_eq (by ring)
  · exact hball

/-- Operator form of the low-frequency plus tail principle.  Compactness of every restricted
operator and uniform smallness of the tails on the source unit ball imply compactness of the
global Bessel `H¹` operator. -/
theorem isCompactOperator_of_ball_and_tail
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] Lp ℂ 2 (measure V))
    (hball : ∀ n : ℕ,
      IsCompactOperator ((ballRestriction V (n + 1 : ℝ)).comp T))
    (htail : ∀ ε > 0, ∃ n : ℕ, ∀ x ∈ ball (0 : X) 1,
      ‖tailRestriction V (n + 1 : ℝ) (T x)‖ < ε) :
    IsCompactOperator T := by
  change IsCompactOperator T.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_ball T.toLinearMap one_pos]
  have htail' : ∀ ε > 0, ∃ n : ℕ, ∀ f ∈ T '' ball (0 : X) 1,
      ‖tailRestriction V (n + 1 : ℝ) f‖ < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := htail ε hε
    refine ⟨n, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hn x hx
  apply (totallyBounded_of_ball_restrictions V (T '' ball (0 : X) 1) ?_ htail').closure.isCompact_of_isClosed
    isClosed_closure
  intro n
  have hc := (hball n).isCompact_closure_image_ball 1
  have ht : TotallyBounded
      (((ballRestriction V (n + 1 : ℝ)).comp T) '' ball (0 : X) 1) :=
    hc.totallyBounded.subset subset_closure
  simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply, image_image] using ht

variable {V}

/-- The compact-support Fourier operator is compact in the restriction of the one global Bessel
`H¹` space to every frequency ball. -/
theorem isCompactOperator_ball
    {K : Set V} (hK : MeasurableSet K) [IsFiniteMeasure (volume.restrict K)]
    (S : ℝ) {R : ℝ} (hR : 0 ≤ R) (hKR : ∀ x ∈ K, ‖x‖ ≤ R) :
    IsCompactOperator
      (CompactSupportFourierOperator.lowFrequencyLpOperator hK (ballMeasure V S)
        (FrequencyBallH1Measure.inclusion V S)) :=
  CompactSupportFourierOperator.isCompactOperator_lowFrequencyLp hK (ballMeasure V S)
    (FrequencyBallH1Measure.inclusion V S)
    (FrequencyBallH1Measure.inclusion_lipschitz V S) hR hKR

end SteklovLean.GlobalH1FrequencyMeasure

section AxiomCheck

/-- info: 'SteklovLean.GlobalH1FrequencyMeasure.toSpatialL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH1FrequencyMeasure.toSpatialL2

/-- info: 'SteklovLean.GlobalH1FrequencyMeasure.ballRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH1FrequencyMeasure.ballRestriction

/-- info: 'SteklovLean.GlobalH1FrequencyMeasure.ballRestriction_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH1FrequencyMeasure.ballRestriction_coe_ae

/-- info: 'SteklovLean.GlobalH1FrequencyMeasure.isCompactOperator_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH1FrequencyMeasure.isCompactOperator_ball

/-- info: 'SteklovLean.GlobalH1FrequencyMeasure.totallyBounded_of_ball_restrictions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH1FrequencyMeasure.totallyBounded_of_ball_restrictions

/-- info: 'SteklovLean.GlobalH1FrequencyMeasure.isCompactOperator_of_ball_and_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalH1FrequencyMeasure.isCompactOperator_of_ball_and_tail

end AxiomCheck
