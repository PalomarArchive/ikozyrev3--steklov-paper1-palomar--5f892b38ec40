module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CircleFourierL2
public import SteklovLean.CylindricalEnd
public import SteklovLean.EndDecay
public import SteklovLean.PositiveTailDerivative
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# Weighted cylinder `L²` slices control their Fourier modes

This is the first bridge from a genuine cylinder `L²` carrier to the one-dimensional weighted
mode hypotheses used by `FlatEndDataClosure`.  A Bochner-measurable curve of actual circle `L²`
slices with finite weighted cylinder norm has every real and imaginary Fourier coordinate in the
corresponding `InWeighted` class.

It does not construct those slices from a geometric end, identify their norm with the paper's
weighted `W^{2,2}`, establish a cylinder PDE, or give a Fourier synthesis theorem for a harmonic
function.  Those remain separate regular-end and elliptic bridges.
-/

open Filter MeasureTheory Set

noncomputable section

namespace SteklovLean.CylinderWeightedFourier

open SteklovLean.CircleFourierL2
open SteklovLean.EndDecay
open SteklovLean.HalfLine (InWeighted)

/-- The actual Hilbert space of complex `L²` values on the period-`2π` cross-section. -/
abbrev CircleL2 :=
  Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact)

/-- A curve of actual circle `L²` slices has finite cylindrical weighted `L²` norm in the
translated Lockhart--McOwen convention.  This definition is deliberately a slice-space carrier;
it is not asserted to be the paper's geometric weighted Sobolev space. -/
def HasWeightedCircleL2 (δ : ℝ) (u : ℝ → CircleL2) : Prop :=
  IntegrableOn (fun t ↦ ‖u t‖ ^ 2 * Real.exp (2 * δ * t)) (Ioi 0)

/-- The squared `L²` norm of a continuous circle field is its literal Haar integral. -/
theorem integral_norm_sq_toLp_circle (f : C(AddCircle (2 * Real.pi), ℂ)) :
    (∫ θ : AddCircle (2 * Real.pi), ‖f θ‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f‖ ^ 2 := by
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  have hmem : MemLp (f : AddCircle (2 * Real.pi) → ℂ) 2 μ := ContinuousMap.memLp μ ℂ f
  have hnorm : ‖ContinuousMap.toLp 2 μ ℂ f‖ =
      Real.sqrt (∫ θ : AddCircle (2 * Real.pi), ‖f θ‖ ^ 2 ∂μ) := by
    calc
      ‖ContinuousMap.toLp 2 μ ℂ f‖ = ‖hmem.toLp f‖ := rfl
      _ = (eLpNorm (f : AddCircle (2 * Real.pi) → ℂ) 2 μ).toReal := Lp.norm_toLp f hmem
      _ = Real.sqrt (∫ θ : AddCircle (2 * Real.pi), ‖f θ‖ ^ 2 ∂μ) := by
        have hnonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi), ‖f θ‖ ^ 2 ∂μ :=
          integral_nonneg fun _ ↦ sq_nonneg _
        rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
        norm_num
        rw [ENNReal.toReal_ofReal]
        · rw [Real.sqrt_eq_rpow]
        · exact Real.rpow_nonneg hnonneg _
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hnorm
  have hnonneg : 0 ≤ ∫ θ : AddCircle (2 * Real.pi), ‖f θ‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  change (∫ θ : AddCircle (2 * Real.pi), ‖f θ‖ ^ 2 ∂μ) = _
  nlinarith [Real.sq_sqrt hnonneg]

/-- A jointly continuous circle field with finite weighted product square norm supplies the
actual weighted circle-`L²` carrier.  This is Fubini for a specified flat representative, not a
geometric weighted-Sobolev identification. -/
theorem hasWeightedCircleL2_toLp_of_integrable_weighted_norm_sq
    {u : ℝ × AddCircle (2 * Real.pi) → ℂ} {δ : ℝ}
    (hu : Continuous u)
    (hprod : Integrable (fun p ↦ ‖u p‖ ^ 2 * Real.exp (2 * δ * p.1))
      ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle)) :
    HasWeightedCircleL2 δ (fun t ↦ ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
    ⟨fun θ ↦ u (t, θ), hu.comp (Continuous.prodMk_right t)⟩) := by
  let uC : ℝ → C(AddCircle (2 * Real.pi), ℂ) := fun t ↦
    ⟨fun θ ↦ u (t, θ), hu.comp (Continuous.prodMk_right t)⟩
  have hinter := hprod.integral_norm_prod_left
  refine hinter.congr ?_
  filter_upwards with t
  simp only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
  rw [integral_mul_const]
  change (∫ θ : AddCircle (2 * Real.pi), ‖uC t θ‖ ^ 2 ∂AddCircle.haarAddCircle) *
      Real.exp (2 * δ * t) =
    ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (uC t)‖ ^ 2 *
      Real.exp (2 * δ * t)
  rw [integral_norm_sq_toLp_circle]

/-- The four actual circle-L2 slice slots available for a flat tail after a positive shift.
This is deliberately not named `W22`: it carries no two-variable weak identities, product-measure
identification, or geometric-cylinder transfer. -/
structure HasWeightedFlatTailSliceSlots (δ : ℝ)
    (u du ddu angularDdu : ℝ → CircleL2) : Prop where
  value : HasWeightedCircleL2 δ u
  longitudinal : HasWeightedCircleL2 δ du
  secondLongitudinal : HasWeightedCircleL2 δ ddu
  angularSecond : HasWeightedCircleL2 δ angularDdu

/-- The five actual circle-`L²` coordinate slots through order two on a flat cylinder tail.
This adds the first angular Fourier multiplier to `HasWeightedFlatTailSliceSlots`, but still
does not assert a two-variable weak derivative predicate or call the package `W22`. -/
structure HasWeightedFlatTailCoordinateSliceSlots (δ : ℝ)
    (u du angularDu ddu angularDdu : ℝ → CircleL2) : Prop where
  value : HasWeightedCircleL2 δ u
  longitudinal : HasWeightedCircleL2 δ du
  angular : HasWeightedCircleL2 δ angularDu
  secondLongitudinal : HasWeightedCircleL2 δ ddu
  angularSecond : HasWeightedCircleL2 δ angularDdu

/-- Five explicitly chosen pointwise Fourier representatives have finite weighted square norm on
the flat product cylinder.  Unlike the slice-space package, this records the actual product
measure used by the compact-coordinate weak identity.  It intentionally carries neither mixed
derivatives nor a closure/density statement, so it is not called `W22` and makes no geometric-end
claim. -/
structure HasWeightedFlatTailCoordinateProductSlots (δ : ℝ)
    (u du angularDu ddu angularDdu : ℝ × AddCircle (2 * Real.pi) → ℂ) : Prop where
  value : Integrable (fun p ↦ ‖u p‖ ^ 2 * Real.exp (2 * δ * p.1))
    ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle)
  longitudinal : Integrable (fun p ↦ ‖du p‖ ^ 2 * Real.exp (2 * δ * p.1))
    ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle)
  angular : Integrable (fun p ↦ ‖angularDu p‖ ^ 2 * Real.exp (2 * δ * p.1))
    ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle)
  secondLongitudinal : Integrable (fun p ↦ ‖ddu p‖ ^ 2 * Real.exp (2 * δ * p.1))
    ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle)
  angularSecond : Integrable (fun p ↦ ‖angularDdu p‖ ^ 2 * Real.exp (2 * δ * p.1))
    ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle)

/-- Six explicitly chosen flat coordinate representatives, including one ordered mixed
second representative, have finite weighted product-square energy.  This packages only the
listed concrete integrability facts.  It is not an intrinsic weak-derivative predicate, a
completion, or a `W^(2,2)` identification, and it makes no geometric-end assertion. -/
structure HasWeightedFlatTailCoordinateSecondOrderProductSlots (δ : ℝ)
    (u du angularDu ddu mixedDdu angularDdu : ℝ × AddCircle (2 * Real.pi) → ℂ) : Prop where
  value : Integrable (fun p ↦ ‖u p‖ ^ 2 * Real.exp (2 * δ * p.1))
    ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle)
  longitudinal : Integrable (fun p ↦ ‖du p‖ ^ 2 * Real.exp (2 * δ * p.1))
    ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle)
  angular : Integrable (fun p ↦ ‖angularDu p‖ ^ 2 * Real.exp (2 * δ * p.1))
    ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle)
  secondLongitudinal : Integrable (fun p ↦ ‖ddu p‖ ^ 2 * Real.exp (2 * δ * p.1))
    ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle)
  mixed : Integrable (fun p ↦ ‖mixedDdu p‖ ^ 2 * Real.exp (2 * δ * p.1))
    ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle)
  angularSecond : Integrable (fun p ↦ ‖angularDdu p‖ ^ 2 * Real.exp (2 * δ * p.1))
    ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle)

/-- An actual circle-L2 curve with an explicit rate-two exponential contraction has the
slice-space weighted L2 carrier for every `δ < 2`.  Bochner measurability is retained as a
separate hypothesis: this is not a geometric weighted Sobolev theorem. -/
theorem hasWeightedCircleL2_of_norm_le_exp_neg_two
    {δ C : ℝ} {u : ℝ → CircleL2}
    (hδ : δ < 2) (hC : 0 ≤ C)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hcontract : ∀ t, 0 ≤ t → ‖u t‖ ≤ Real.exp (-2 * t) * C) :
    HasWeightedCircleL2 δ u := by
  have hmajor : IntegrableOn (fun t : ℝ ↦ C ^ 2 * Real.exp (2 * (δ - 2) * t)) (Ioi 0) := by
    change Integrable (fun t : ℝ ↦ C ^ 2 * Real.exp (2 * (δ - 2) * t))
      (volume.restrict (Ioi 0))
    simpa only [smul_eq_mul] using
      (integrableOn_exp_mul_Ioi (a := 2 * (δ - 2)) (by linarith) 0).const_mul (C ^ 2)
  refine Integrable.mono' hmajor ?_ ?_
  · have hweight : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (2 * δ * t))
        (volume.restrict (Ioi 0)) := by
      have hweight_cont : Continuous (fun t : ℝ ↦ Real.exp (2 * δ * t)) := by fun_prop
      exact hweight_cont.comp_aestronglyMeasurable aestronglyMeasurable_id
    exact ((hu.norm).pow 2).mul hweight
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have hbound := hcontract t ht.le
    have hsq : ‖u t‖ ^ 2 ≤ (Real.exp (-2 * t) * C) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) hC)).2 hbound
    calc
      ‖u t‖ ^ 2 * Real.exp (2 * δ * t) ≤
          (Real.exp (-2 * t) * C) ^ 2 * Real.exp (2 * δ * t) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
      _ = C ^ 2 * Real.exp (2 * (δ - 2) * t) := by
        rw [mul_pow]
        calc
          Real.exp (-2 * t) ^ 2 * C ^ 2 * Real.exp (2 * δ * t) =
              C ^ 2 * (Real.exp (-2 * t) * Real.exp (-2 * t) * Real.exp (2 * δ * t)) := by ring
          _ = C ^ 2 * Real.exp ((-2 * t) + (-2 * t) + (2 * δ * t)) := by
            rw [← Real.exp_add, ← Real.exp_add]
          _ = C ^ 2 * Real.exp (2 * (δ - 2) * t) := by ring_nf

/-- A uniformly bounded actual circle-L2 curve has the slice-space weighted L2 carrier at every
strictly negative cylindrical weight.  This is deliberately separate from the rate-two lemma:
it is the form available for derivatives after a positive shift away from the cylinder origin. -/
theorem hasWeightedCircleL2_of_norm_le_const
    {δ C : ℝ} {u : ℝ → CircleL2}
    (hδ : δ < 0) (hC : 0 ≤ C)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hbound : ∀ t, 0 ≤ t → ‖u t‖ ≤ C) :
    HasWeightedCircleL2 δ u := by
  have hmajor : IntegrableOn (fun t : ℝ ↦ C ^ 2 * Real.exp (2 * δ * t)) (Ioi 0) := by
    change Integrable (fun t : ℝ ↦ C ^ 2 * Real.exp (2 * δ * t))
      (volume.restrict (Ioi 0))
    simpa only [smul_eq_mul] using
      (integrableOn_exp_mul_Ioi (a := 2 * δ) (by linarith) 0).const_mul (C ^ 2)
  refine Integrable.mono' hmajor ?_ ?_
  · have hweight : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (2 * δ * t))
        (volume.restrict (Ioi 0)) := by
      have hweight_cont : Continuous (fun t : ℝ ↦ Real.exp (2 * δ * t)) := by fun_prop
      exact hweight_cont.comp_aestronglyMeasurable aestronglyMeasurable_id
    exact ((hu.norm).pow 2).mul hweight
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have hsq : ‖u t‖ ^ 2 ≤ C ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hC).2 (hbound t ht.le)
    exact mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)

/-- The canonical positive Fourier tail is Bochner-measurable on the positive cylinder.  This
uses its already proved positive-time L2 differentiability and does not assert regularity at a
geometric end. -/
theorem aestronglyMeasurable_positiveTailDampedSynthesizePos
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact)) :
    AEStronglyMeasurable (positiveTailDampedSynthesizePos f) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro t ht
  exact (hasDerivAt_positiveTailDampedSynthesizePos f ht).continuousAt.continuousWithinAt

/-- The explicit canonical positive Fourier tail has the actual-circle weighted L2 carrier in
every cylindrical weight below its first retained rate.  This supplies only the value slot of a
flat slice-space carrier, not a W22 theorem or a geometric harmonic-end identification. -/
theorem hasWeightedCircleL2_positiveTailDampedSynthesizePos
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {δ : ℝ} (hδ : δ < 2) :
    HasWeightedCircleL2 δ (positiveTailDampedSynthesizePos f) := by
  apply hasWeightedCircleL2_of_norm_le_exp_neg_two (C := ‖f‖) hδ (norm_nonneg _)
    (aestronglyMeasurable_positiveTailDampedSynthesizePos f)
  intro t ht
  rw [positiveTailDampedSynthesizePos, dite_eq_left ht]
  exact norm_positiveTailDampedSynthesize_le f ht

/-- After every positive shift, the canonical value tail has the same negative-weight
actual-circle slice carrier as its derivative slots.  This uses only its L2 contraction and
positive-time differentiability, not a product-cylinder function. -/
theorem hasWeightedCircleL2_positiveTailDampedSynthesizePos_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    HasWeightedCircleL2 δ (fun t ↦ positiveTailDampedSynthesizePos f (t + s)) := by
  have hmeas : AEStronglyMeasurable
      (fun t ↦ positiveTailDampedSynthesizePos f (t + s))
      (volume.restrict (Ioi 0)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro t ht
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    exact (HasDerivAt.scomp (𝕜 := ℝ) t
      (hasDerivAt_positiveTailDampedSynthesizePos f hpos)
      ((hasDerivAt_id' t).add_const s)).continuousAt.continuousWithinAt
  refine hasWeightedCircleL2_of_norm_le_const (C := ‖f‖) hδ (norm_nonneg _) hmeas ?_
  intro t ht
  rw [positiveTailDampedSynthesizePos, dite_eq_left (by linarith)]
  calc
    ‖positiveTailDampedSynthesize f (t + s) (by linarith)‖ ≤
        Real.exp (-2 * (t + s)) * ‖f‖ :=
      norm_positiveTailDampedSynthesize_le f (by linarith)
    _ ≤ ‖f‖ := by
      have hle : Real.exp (-2 * (t + s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      simpa using mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- The first longitudinal derivative of the canonical tail has a weighted actual-circle L2
value carrier after every positive time shift, in the paper's negative cylindrical window.
The shift is retained explicitly, so this is not a derivative estimate at the boundary slice and
does not constitute a W22 theorem. -/
theorem hasWeightedCircleL2_positiveTailDampedDerivSynthesizePos_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    HasWeightedCircleL2 δ (fun t ↦ positiveTailDampedDerivSynthesizePos f (t + s)) := by
  have hmeas : AEStronglyMeasurable
      (fun t ↦ positiveTailDampedDerivSynthesizePos f (t + s))
      (volume.restrict (Ioi 0)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro t ht
    have hpos : 0 < t + s := add_pos_of_nonneg_of_pos ht.le hs
    exact (HasDerivAt.scomp (𝕜 := ℝ) t
      (hasDerivAt_positiveTailDampedDerivSynthesizePos f hpos)
      ((hasDerivAt_id' t).add_const s)).continuousAt.continuousWithinAt
  apply hasWeightedCircleL2_of_norm_le_const (C := s⁻¹ * ‖f‖) hδ
    (mul_nonneg (inv_nonneg.mpr hs.le) (norm_nonneg _)) hmeas
  intro t ht
  exact norm_positiveTailDampedDerivSynthesizePos_shift_le f hs ht

/-- The actual circle-`L²` angular first-multiplier curve.  It is defined as the exact
`-i` multiple of the already constructed longitudinal derivative curve, matching the proved
pointwise Fourier multiplier relation.  This definition alone does not assert a two-variable
weak angular derivative. -/
noncomputable def positiveTailDampedAngularDerivSynthesizePos
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    (t : ℝ) : CircleL2 :=
  (-Complex.I) • positiveTailDampedDerivSynthesizePos f t

/-- After a positive shift, the actual circle-`L²` first angular multiplier has the same
negative-weight carrier as the longitudinal derivative.  This is an equality of explicitly
constructed `L²` curves, not yet an intrinsic cylinder weak-derivative statement. -/
theorem hasWeightedCircleL2_positiveTailDampedAngularDerivSynthesizePos_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    HasWeightedCircleL2 δ (fun t ↦ positiveTailDampedAngularDerivSynthesizePos f (t + s)) := by
  change IntegrableOn
    (fun t ↦ ‖(-Complex.I) • positiveTailDampedDerivSynthesizePos f (t + s)‖ ^ 2 *
      Real.exp (2 * δ * t)) (Ioi 0)
  have h := hasWeightedCircleL2_positiveTailDampedDerivSynthesizePos_shift f hs hδ
  change IntegrableOn
    (fun t ↦ ‖positiveTailDampedDerivSynthesizePos f (t + s)‖ ^ 2 *
      Real.exp (2 * δ * t)) (Ioi 0) at h
  simpa only [norm_smul, norm_neg, Complex.norm_I, one_mul] using
    h

/-- The second longitudinal Fourier derivative of the canonical tail has a weighted actual-circle
L2 carrier after every positive shift in every negative cylindrical weight.  Its majorant comes
from a uniformly summable L2 Fourier series; this is not a weak two-variable derivative claim. -/
theorem hasWeightedCircleL2_positiveTailDampedSecondDerivSynthesize_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    HasWeightedCircleL2 δ (fun t ↦ positiveTailDampedSecondDerivSynthesize f (t + s)) := by
  have hmeas : AEStronglyMeasurable
      (fun t ↦ positiveTailDampedSecondDerivSynthesize f (t + s))
      (volume.restrict (Ioi 0)) :=
    (continuousOn_positiveTailDampedSecondDerivSynthesize_shift f hs).aestronglyMeasurable
      measurableSet_Ioi
  refine hasWeightedCircleL2_of_norm_le_const
    (C := positiveTailDampedSecondDerivMajorant f s) hδ ?_ hmeas ?_
  · rw [positiveTailDampedSecondDerivMajorant]
    exact tsum_nonneg fun k ↦
      mul_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  · intro t ht
    exact norm_positiveTailDampedSecondDerivSynthesize_shift_le f hs ht

/-- The constructed Fourier angular-second multiplier has the same shifted weighted L2 carrier
as the second longitudinal derivative.  This is equality of L2 multiplier objects only, not a
weak angular derivative or a geometric Laplacian. -/
theorem hasWeightedCircleL2_positiveTailDampedAngularSecondSynthesize_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    HasWeightedCircleL2 δ (fun t ↦ positiveTailDampedAngularSecondSynthesize f (t + s)) := by
  have hcont : ContinuousOn
      (fun t ↦ positiveTailDampedAngularSecondSynthesize f (t + s)) (Ioi 0) := by
    change ContinuousOn (fun t ↦ -positiveTailDampedSecondDerivSynthesize f (t + s)) (Ioi 0)
    exact (continuousOn_positiveTailDampedSecondDerivSynthesize_shift f hs).neg
  have hmeas : AEStronglyMeasurable
      (fun t ↦ positiveTailDampedAngularSecondSynthesize f (t + s))
      (volume.restrict (Ioi 0)) := hcont.aestronglyMeasurable measurableSet_Ioi
  refine hasWeightedCircleL2_of_norm_le_const
    (C := positiveTailDampedSecondDerivMajorant f s) hδ ?_ hmeas ?_
  · rw [positiveTailDampedSecondDerivMajorant]
    exact tsum_nonneg fun k ↦
      mul_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  · intro t ht
    rw [positiveTailDampedAngularSecondSynthesize, norm_neg]
    exact norm_positiveTailDampedSecondDerivSynthesize_shift_le f hs ht

/-- The canonical positive tail provides all four shifted flat slice slots in every negative
cylindrical weight.  This packages only previously proved actual-circle L2 facts; it is not a
claim of weak two-variable Sobolev regularity or of a Paper 1 geometric end. -/
theorem hasWeightedFlatTailSliceSlots_positiveTailDamped_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    HasWeightedFlatTailSliceSlots δ
      (fun t ↦ positiveTailDampedSynthesizePos f (t + s))
      (fun t ↦ positiveTailDampedDerivSynthesizePos f (t + s))
      (fun t ↦ positiveTailDampedSecondDerivSynthesize f (t + s))
      (fun t ↦ positiveTailDampedAngularSecondSynthesize f (t + s)) :=
  ⟨hasWeightedCircleL2_positiveTailDampedSynthesizePos_shift f hs hδ,
    hasWeightedCircleL2_positiveTailDampedDerivSynthesizePos_shift f hs hδ,
    hasWeightedCircleL2_positiveTailDampedSecondDerivSynthesize_shift f hs hδ,
    hasWeightedCircleL2_positiveTailDampedAngularSecondSynthesize_shift f hs hδ⟩

/-- The canonical positive Fourier tail supplies every actual-circle coordinate `L²` slot through
order two after a positive shift.  The package includes the first angular `-i` multiplier, but
not a global two-variable weak test space, product-measure Sobolev identification, or geometric
regular-end transfer. -/
theorem hasWeightedFlatTailCoordinateSliceSlots_positiveTailDamped_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    HasWeightedFlatTailCoordinateSliceSlots δ
      (fun t ↦ positiveTailDampedSynthesizePos f (t + s))
      (fun t ↦ positiveTailDampedDerivSynthesizePos f (t + s))
      (fun t ↦ positiveTailDampedAngularDerivSynthesizePos f (t + s))
      (fun t ↦ positiveTailDampedSecondDerivSynthesize f (t + s))
      (fun t ↦ positiveTailDampedAngularSecondSynthesize f (t + s)) :=
  ⟨hasWeightedCircleL2_positiveTailDampedSynthesizePos_shift f hs hδ,
    hasWeightedCircleL2_positiveTailDampedDerivSynthesizePos_shift f hs hδ,
    hasWeightedCircleL2_positiveTailDampedAngularDerivSynthesizePos_shift f hs hδ,
    hasWeightedCircleL2_positiveTailDampedSecondDerivSynthesize_shift f hs hδ,
    hasWeightedCircleL2_positiveTailDampedAngularSecondSynthesize_shift f hs hδ⟩

/-- After every positive shift, the explicit positive Fourier tail has all five displayed
coordinate representatives in the weighted flat product-square carrier for `δ < 0`.  This joins
the separately verified product integrability facts, but does not prove mixed derivatives,
two-variable weak Sobolev membership, a density theorem, or a transfer to a geometric regular
end. -/
theorem hasWeightedFlatTailCoordinateProductSlots_positiveTailDamped_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    HasWeightedFlatTailCoordinateProductSlots δ
      (fun p ↦ positiveTailDampedFourierPointwise f (p.1 + s) p.2)
      (fun p ↦ positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2)
      (fun p ↦ positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2)
      (fun p ↦ positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2)
      (fun p ↦ positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2) :=
  ⟨integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift f hs (by linarith),
    integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierDerivPointwise_shift f hs hδ,
    integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularDerivPointwise_shift f hs hδ,
    integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift f hs hδ,
    integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularSecondPointwise_shift f hs hδ⟩

/-- After every positive shift, the explicit positive Fourier tail inhabits the six-slot
flat coordinate product-energy carrier for every `δ < 0`.  The extra slot is the already
constructed ordered mixed representative.  This gives no weak-derivative closure, no completed
Sobolev space, and no regular-end transfer. -/
theorem hasWeightedFlatTailCoordinateSecondOrderProductSlots_positiveTailDamped_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    HasWeightedFlatTailCoordinateSecondOrderProductSlots δ
      (fun p ↦ positiveTailDampedFourierPointwise f (p.1 + s) p.2)
      (fun p ↦ positiveTailDampedFourierDerivPointwise f (p.1 + s) p.2)
      (fun p ↦ positiveTailDampedFourierAngularDerivPointwise f (p.1 + s) p.2)
      (fun p ↦ positiveTailDampedFourierSecondDerivPointwise f (p.1 + s) p.2)
      (fun p ↦ positiveTailDampedFourierMixedDerivPointwise f (p.1 + s) p.2)
      (fun p ↦ positiveTailDampedFourierAngularSecondPointwise f (p.1 + s) p.2) :=
  ⟨integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift f hs (by linarith),
    integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierDerivPointwise_shift f hs hδ,
    integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularDerivPointwise_shift f hs hδ,
    integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierSecondDerivPointwise_shift f hs hδ,
    integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierMixedDerivPointwise_shift f hs hδ,
    integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierAngularSecondPointwise_shift f hs hδ⟩

/-- The literal six-term coordinate energy density associated with the concrete product slots.
It is only an algebraic sum of the displayed value, first-coordinate, and ordered
second-coordinate representatives; it does not define a weak Sobolev norm or identify a
geometric Hessian. -/
def flatCoordinateSecondOrderDensity
    (u du angularDu ddu mixedDdu angularDdu : ℝ × AddCircle (2 * Real.pi) → ℂ)
    (p : ℝ × AddCircle (2 * Real.pi)) : ℝ :=
  ‖u p‖ ^ 2 + ‖du p‖ ^ 2 + ‖angularDu p‖ ^ 2 + ‖ddu p‖ ^ 2 +
    ‖mixedDdu p‖ ^ 2 + ‖angularDdu p‖ ^ 2

/-- The six verified product slots give one finite weighted coordinate-energy integral on the
flat cylinder. This records a real second-order model estimate, but has no weak-derivative
closure, completion, or geometric-end transfer and is therefore not called `W22`. -/
theorem integrable_weighted_flatCoordinateSecondOrderDensity_of_slots
    {δ : ℝ} {u du angularDu ddu mixedDdu angularDdu : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hslots : HasWeightedFlatTailCoordinateSecondOrderProductSlots δ
      u du angularDu ddu mixedDdu angularDdu) :
    Integrable (fun p ↦
      flatCoordinateSecondOrderDensity u du angularDu ddu mixedDdu angularDdu p *
        Real.exp (2 * δ * p.1))
      ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle) := by
  have hsum :=
    ((((hslots.value.add hslots.longitudinal).add hslots.angular).add hslots.secondLongitudinal).add
      hslots.mixed).add hslots.angularSecond
  apply hsum.congr
  filter_upwards with p
  simp only [flatCoordinateSecondOrderDensity, Pi.add_apply]
  ring

/-- After every positive shift, the explicit positive Fourier tail has finite full six-term
coordinate energy at every negative cylindrical weight. This is a flat product-cylinder result
only; it neither supplies a weak `W^(2,2)` carrier nor transfers to a regular end. -/
theorem integrable_weighted_flatCoordinateSecondOrderDensity_positiveTailDamped_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    Integrable (fun p ↦
      flatCoordinateSecondOrderDensity
        (fun q ↦ positiveTailDampedFourierPointwise f (q.1 + s) q.2)
        (fun q ↦ positiveTailDampedFourierDerivPointwise f (q.1 + s) q.2)
        (fun q ↦ positiveTailDampedFourierAngularDerivPointwise f (q.1 + s) q.2)
        (fun q ↦ positiveTailDampedFourierSecondDerivPointwise f (q.1 + s) q.2)
        (fun q ↦ positiveTailDampedFourierMixedDerivPointwise f (q.1 + s) q.2)
        (fun q ↦ positiveTailDampedFourierAngularSecondPointwise f (q.1 + s) q.2) p *
        Real.exp (2 * δ * p.1))
      ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle) :=
  integrable_weighted_flatCoordinateSecondOrderDensity_of_slots
    (hasWeightedFlatTailCoordinateSecondOrderProductSlots_positiveTailDamped_shift f hs hδ)

/-- The paper's weight range has cylindrical parameter `delta + 1`; in particular `delta < -2`
is enough for the shifted flat six-term coordinate energy. This is only the exact model weight
translation, not an identification with the paper's geometric `W^(2,2)_delta` norm. -/
theorem integrable_weighted_flatCoordinateSecondOrderDensity_positiveTailDamped_paperWeight_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact))
    {s delta : ℝ} (hs : 0 < s) (hdelta : delta < -2) :
    Integrable (fun p ↦
      flatCoordinateSecondOrderDensity
        (fun q ↦ positiveTailDampedFourierPointwise f (q.1 + s) q.2)
        (fun q ↦ positiveTailDampedFourierDerivPointwise f (q.1 + s) q.2)
        (fun q ↦ positiveTailDampedFourierAngularDerivPointwise f (q.1 + s) q.2)
        (fun q ↦ positiveTailDampedFourierSecondDerivPointwise f (q.1 + s) q.2)
        (fun q ↦ positiveTailDampedFourierMixedDerivPointwise f (q.1 + s) q.2)
        (fun q ↦ positiveTailDampedFourierAngularSecondPointwise f (q.1 + s) q.2) p *
        Real.exp (2 * (delta + 1) * p.1))
      ((volume.restrict (Ioi 0)).prod AddCircle.haarAddCircle) :=
  integrable_weighted_flatCoordinateSecondOrderDensity_positiveTailDamped_shift f hs (by linarith)

/-- Weighted cylinder `L²` integrability controls the real part of every actual Fourier
coefficient.  The proof uses the coordinate contraction `‖ûₙ‖ ≤ ‖u‖`, not a formal Fourier
series. -/
theorem inWeighted_re_fourierCoeff_of_weightedCircleL2
    {δ : ℝ} {u : ℝ → CircleL2} {n : ℤ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hweighted : HasWeightedCircleL2 δ u) :
    InWeighted δ (fun t ↦ (fourierCoeff (u t) n).re) := by
  have hcoord : Continuous (fun z : CircleL2 ↦ fourierCoeff z n) := by
    have heval : Continuous (fun a : lp (fun _ : ℤ ↦ ℂ) 2 ↦ a n) :=
      (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n).continuous
    have hfun : (fun z : CircleL2 ↦ fourierCoeff z n) =
        fun z ↦ circleFourierEquiv z n := by
      funext z
      exact (circleFourierEquiv_apply z n).symm
    rw [hfun]
    exact heval.comp circleFourierEquiv.continuous
  refine Integrable.mono' hweighted ?_ ?_
  · have hre : AEStronglyMeasurable (fun t ↦ (fourierCoeff (u t) n).re)
        (volume.restrict (Ioi 0)) :=
      (Complex.continuous_re.comp hcoord).comp_aestronglyMeasurable hu
    have hweight : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (2 * δ * t))
        (volume.restrict (Ioi 0)) := by
      have hweight_cont : Continuous (fun t : ℝ ↦ Real.exp (2 * δ * t)) := by fun_prop
      exact hweight_cont.comp_aestronglyMeasurable aestronglyMeasurable_id
    exact (hre.pow 2).mul hweight
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have hsq : (fourierCoeff (u t) n).re ^ 2 ≤ ‖u t‖ ^ 2 :=
      (by
        calc
          (fourierCoeff (u t) n).re ^ 2 ≤ ‖fourierCoeff (u t) n‖ ^ 2 := by
            simpa only [pow_two, Complex.normSq_eq_norm_sq] using
              Complex.re_sq_le_normSq (fourierCoeff (u t) n)
          _ ≤ ‖u t‖ ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
              (norm_fourierCoeff_le_norm (u t) n))
    exact mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)

/-- Weighted cylinder `L²` integrability controls the imaginary part of every actual Fourier
coefficient, with exactly the same weight. -/
theorem inWeighted_im_fourierCoeff_of_weightedCircleL2
    {δ : ℝ} {u : ℝ → CircleL2} {n : ℤ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hweighted : HasWeightedCircleL2 δ u) :
    InWeighted δ (fun t ↦ (fourierCoeff (u t) n).im) := by
  have hcoord : Continuous (fun z : CircleL2 ↦ fourierCoeff z n) := by
    have heval : Continuous (fun a : lp (fun _ : ℤ ↦ ℂ) 2 ↦ a n) :=
      (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n).continuous
    have hfun : (fun z : CircleL2 ↦ fourierCoeff z n) =
        fun z ↦ circleFourierEquiv z n := by
      funext z
      exact (circleFourierEquiv_apply z n).symm
    rw [hfun]
    exact heval.comp circleFourierEquiv.continuous
  refine Integrable.mono' hweighted ?_ ?_
  · have him : AEStronglyMeasurable (fun t ↦ (fourierCoeff (u t) n).im)
        (volume.restrict (Ioi 0)) :=
      (Complex.continuous_im.comp hcoord).comp_aestronglyMeasurable hu
    have hweight : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (2 * δ * t))
        (volume.restrict (Ioi 0)) := by
      have hweight_cont : Continuous (fun t : ℝ ↦ Real.exp (2 * δ * t)) := by fun_prop
      exact hweight_cont.comp_aestronglyMeasurable aestronglyMeasurable_id
    exact (him.pow 2).mul hweight
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have hsq : (fourierCoeff (u t) n).im ^ 2 ≤ ‖u t‖ ^ 2 :=
      (by
        calc
          (fourierCoeff (u t) n).im ^ 2 ≤ ‖fourierCoeff (u t) n‖ ^ 2 := by
            simpa only [pow_two, Complex.normSq_eq_norm_sq] using
              Complex.im_sq_le_normSq (fourierCoeff (u t) n)
          _ ≤ ‖u t‖ ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
              (norm_fourierCoeff_le_norm (u t) n))
    exact mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)

/-- The same genuine weighted circle-slice carrier controls every member of the canonical
real multiplicity-two tail enumeration `2,2,3,3,…`.  This supplies exactly the modewise weighted
premise used to exclude higher growing solutions in the flat tail theorem, but it does not supply
the separated ODEs themselves. -/
theorem inWeighted_fullCircleTailCoeff_of_weightedCircleL2
    {δ : ℝ} {u : ℝ → CircleL2} {k : ℕ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hweighted : HasWeightedCircleL2 δ u) :
    InWeighted δ (fun t ↦ fullCircleTailCoeff (u t) k) := by
  unfold fullCircleTailCoeff
  by_cases hk : Even k
  · simpa [hk] using
      (inWeighted_re_fourierCoeff_of_weightedCircleL2 (n := ↑(k / 2 + 2)) hu hweighted)
  · simpa [hk] using
      (inWeighted_im_fourierCoeff_of_weightedCircleL2 (n := ↑(k / 2 + 2)) hu hweighted)

end SteklovLean.CylinderWeightedFourier

section AxiomCheck

/-- info: 'SteklovLean.CylinderWeightedFourier.HasWeightedFlatTailSliceSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.HasWeightedFlatTailSliceSlots

/-- info: 'SteklovLean.CylinderWeightedFourier.HasWeightedFlatTailCoordinateSliceSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.HasWeightedFlatTailCoordinateSliceSlots

/-- info: 'SteklovLean.CylinderWeightedFourier.HasWeightedFlatTailCoordinateProductSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.HasWeightedFlatTailCoordinateProductSlots

/-- info: 'SteklovLean.CylinderWeightedFourier.HasWeightedFlatTailCoordinateSecondOrderProductSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.HasWeightedFlatTailCoordinateSecondOrderProductSlots

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_of_norm_le_exp_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_of_norm_le_exp_neg_two

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_of_norm_le_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_of_norm_le_const

/-- info: 'SteklovLean.CylinderWeightedFourier.aestronglyMeasurable_positiveTailDampedSynthesizePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.aestronglyMeasurable_positiveTailDampedSynthesizePos

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_positiveTailDampedSynthesizePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_positiveTailDampedSynthesizePos

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_positiveTailDampedSynthesizePos_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_positiveTailDampedSynthesizePos_shift

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_positiveTailDampedDerivSynthesizePos_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_positiveTailDampedDerivSynthesizePos_shift

/-- info: 'SteklovLean.CylinderWeightedFourier.positiveTailDampedAngularDerivSynthesizePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.positiveTailDampedAngularDerivSynthesizePos

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_positiveTailDampedAngularDerivSynthesizePos_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_positiveTailDampedAngularDerivSynthesizePos_shift

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_positiveTailDampedSecondDerivSynthesize_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_positiveTailDampedSecondDerivSynthesize_shift

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_positiveTailDampedAngularSecondSynthesize_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_positiveTailDampedAngularSecondSynthesize_shift

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedFlatTailSliceSlots_positiveTailDamped_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedFlatTailSliceSlots_positiveTailDamped_shift

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedFlatTailCoordinateSliceSlots_positiveTailDamped_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedFlatTailCoordinateSliceSlots_positiveTailDamped_shift

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedFlatTailCoordinateProductSlots_positiveTailDamped_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedFlatTailCoordinateProductSlots_positiveTailDamped_shift

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedFlatTailCoordinateSecondOrderProductSlots_positiveTailDamped_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedFlatTailCoordinateSecondOrderProductSlots_positiveTailDamped_shift

/-- info: 'SteklovLean.CylinderWeightedFourier.integrable_weighted_flatCoordinateSecondOrderDensity_of_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.integrable_weighted_flatCoordinateSecondOrderDensity_of_slots

/-- info: 'SteklovLean.CylinderWeightedFourier.integrable_weighted_flatCoordinateSecondOrderDensity_positiveTailDamped_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.integrable_weighted_flatCoordinateSecondOrderDensity_positiveTailDamped_shift

/-- info: 'SteklovLean.CylinderWeightedFourier.integrable_weighted_flatCoordinateSecondOrderDensity_positiveTailDamped_paperWeight_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.integrable_weighted_flatCoordinateSecondOrderDensity_positiveTailDamped_paperWeight_shift

/-- info: 'SteklovLean.CylinderWeightedFourier.inWeighted_re_fourierCoeff_of_weightedCircleL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.inWeighted_re_fourierCoeff_of_weightedCircleL2

/-- info: 'SteklovLean.CylinderWeightedFourier.inWeighted_im_fourierCoeff_of_weightedCircleL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.inWeighted_im_fourierCoeff_of_weightedCircleL2

/-- info: 'SteklovLean.CylinderWeightedFourier.inWeighted_fullCircleTailCoeff_of_weightedCircleL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.inWeighted_fullCircleTailCoeff_of_weightedCircleL2

/-- info: 'SteklovLean.CylinderWeightedFourier.integral_norm_sq_toLp_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.integral_norm_sq_toLp_circle

/-- info: 'SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_toLp_of_integrable_weighted_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWeightedFourier.hasWeightedCircleL2_toLp_of_integrable_weighted_norm_sq

end AxiomCheck
