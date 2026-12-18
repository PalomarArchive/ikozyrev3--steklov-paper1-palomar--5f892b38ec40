module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionImmersionGaussTensoriality

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# The pointwise second fundamental form of an immersion

This file replaces the field argument in the extrinsic normal Gauss term by an actual tangent
vector at the base point.  The vector is extended by Mathlib's genuine local vector-bundle
extension, the ambient pushforward of that extension is proved differentiable from the C²
regularity of the immersion, and tensoriality proves independence from every other admissible
extension.  The resulting operation is bundled as a continuous bilinear map.
-/

noncomputable section

open Manifold Bundle Set Filter
open scoped ContDiff Manifold Bundle

namespace SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionNormalProjection
open HigherCodimensionImmersionGaussFormula HigherCodimensionImmersionGaussTensoriality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 2 M] [IsManifold I 1 M]

/-- A canonical extension supplied by the tangent vector-bundle trivialization.

We use the continuous-linear `symmL` realization globally.  Near `p` this agrees with
`FiberBundle.extend`; unlike the latter's intentionally unspecified off-chart junk values, this
realization is genuinely linear in `Yp` at every point. -/
def tangentExtension (p : M) (Yp : TangentSpace I p) :
    ∀ q : M, TangentSpace I q :=
  fun q ↦
    (trivializationAt E (TangentSpace I (M := M)) p).symmL ℝ q
      ((trivializationAt E (TangentSpace I (M := M)) p).continuousLinearMapAt ℝ p Yp)

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
@[simp]
theorem tangentExtension_apply_self (p : M) (Yp : TangentSpace I p) :
    tangentExtension p Yp p = Yp := by
  unfold tangentExtension
  exact Trivialization.symmL_continuousLinearMapAt _
    (FiberBundle.mem_baseSet_trivializationAt' p) Yp

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- The canonical extension is a genuinely differentiable tangent section at its centre. -/
theorem tangentExtension_mdifferentiableAt (p : M) (Yp : TangentSpace I p) :
    MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, tangentExtension p Yp q⟩ : TangentBundle I M)) p := by
  have hRaw := FiberBundle.mdifferentiableAt_extend I E Yp
  apply hRaw.congr_of_eventuallyEq
  filter_upwards [
      (trivializationAt E (TangentSpace I (M := M)) p).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' p)] with q hq
  congr 1
  rw [tangentExtension, FiberBundle.extend,
    Trivialization.symmL_apply _ hq,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt E (TangentSpace I (M := M)) p)
      (FiberBundle.mem_baseSet_trivializationAt' p)]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
theorem tangentExtension_add (p : M) (Yp Zp : TangentSpace I p) :
    tangentExtension p (Yp + Zp) =
      fun q ↦ tangentExtension p Yp q + tangentExtension p Zp q := by
  funext q
  simp [tangentExtension, map_add]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
theorem tangentExtension_smul (p : M) (a : ℝ) (Yp : TangentSpace I p) :
    tangentExtension p (a • Yp) = fun q ↦ a • tangentExtension p Yp q := by
  funext q
  simp [tangentExtension, map_smul]

omit [FiniteDimensional ℝ E] in
/-- Its actual ambient pushforward is differentiable at the centre. -/
theorem ambientPushforward_tangentExtension_mdifferentiableAt
    (F : C2Immersion n (M := M) I) (p : M) (Yp : TangentSpace I p) :
    MDifferentiableAt I 𝓘(ℝ, (AmbientN n))
      (ambientPushforward F (tangentExtension p Yp)) p := by
  let Y := tangentExtension p Yp
  have hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p :=
    tangentExtension_mdifferentiableAt p Yp
  have hA := ambientDifferentialChart_differentiableWithinAt F p
  have hV := vectorFieldChart_differentiableWithinAt p Y hY
  have hProd : DifferentiableWithinAt ℝ
      (fun y ↦ ambientDifferentialChart F p y (vectorFieldChart p Y y))
      (range I) (extChartAt I p p) := hA.clm_apply hV
  have hEq := ambientDifferentialChart_apply_eventuallyEq_ambientPushforward F p Y
  have hChart : DifferentiableWithinAt ℝ
      (fun y ↦ ambientPushforward F Y ((extChartAt I p).symm y))
      (range I) (extChartAt I p p) :=
    hProd.congr_of_eventuallyEq hEq.symm
      (hEq.symm.self_of_nhdsWithin (mem_range_self _))
  have hChartCont : ContinuousWithinAt
      (fun y ↦ ambientPushforward F Y ((extChartAt I p).symm y))
      (range I) (extChartAt I p p) := hChart.continuousWithinAt
  have hCont : ContinuousAt (ambientPushforward F Y) p := by
    rw [← continuousWithinAt_univ]
    rw [continuousWithinAt_iff_source (I := I)]
    simpa [Function.comp_def] using hChartCont
  rw [mdifferentiableAt_iff]
  refine ⟨hCont, ?_⟩
  simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using hChart

/-- The normal Gauss term evaluated on the canonical extension of a tangent vector. -/
def pointwiseSecondFundamentalFormRaw
    (F : C2Immersion n (M := M) I) (p : M) (Yp : TangentSpace I p) :
    TangentSpace I p →L[ℝ] (AmbientN n) :=
  secondFundamentalForm F (tangentExtension p Yp) p

omit [FiniteDimensional ℝ E] in
theorem pointwiseSecondFundamentalFormRaw_add
    (F : C2Immersion n (M := M) I) (p : M) (Yp Zp : TangentSpace I p) :
    pointwiseSecondFundamentalFormRaw F p (Yp + Zp) =
      pointwiseSecondFundamentalFormRaw F p Yp +
        pointwiseSecondFundamentalFormRaw F p Zp := by
  have hY := ambientPushforward_tangentExtension_mdifferentiableAt F p Yp
  have hZ := ambientPushforward_tangentExtension_mdifferentiableAt F p Zp
  have hExt := tangentExtension_add p Yp Zp
  have hPush : ambientPushforward F (tangentExtension p (Yp + Zp)) =
      ambientPushforward F (tangentExtension p Yp) +
        ambientPushforward F (tangentExtension p Zp) := by
    rw [hExt]
    funext q
    simp [ambientPushforward, map_add]
  unfold pointwiseSecondFundamentalFormRaw secondFundamentalForm
  unfold ambientPushforwardDifferential
  rw [hPush, mvfderiv_add hY hZ]
  ext X
  simp

omit [FiniteDimensional ℝ E] in
theorem pointwiseSecondFundamentalFormRaw_smul
    (F : C2Immersion n (M := M) I) (p : M) (a : ℝ) (Yp : TangentSpace I p) :
    pointwiseSecondFundamentalFormRaw F p (a • Yp) =
      a • pointwiseSecondFundamentalFormRaw F p Yp := by
  have hY := ambientPushforward_tangentExtension_mdifferentiableAt F p Yp
  have hExt := tangentExtension_smul p a Yp
  have hPush : ambientPushforward F (tangentExtension p (a • Yp)) =
      (fun _ : M ↦ a) • ambientPushforward F (tangentExtension p Yp) := by
    rw [hExt]
    funext q
    simp [ambientPushforward, map_smul]
  unfold pointwiseSecondFundamentalFormRaw secondFundamentalForm
  unfold ambientPushforwardDifferential
  rw [hPush, mvfderiv_smul mdifferentiableAt_const hY]
  rw [mvfderiv_const]
  ext X
  simp

/-- The pointwise second fundamental form with its honest normal-subspace codomain. -/
def pointwiseSecondFundamentalFormNormalRaw
    (F : C2Immersion n (M := M) I) (p : M) (Yp : TangentSpace I p) :
    TangentSpace I p →L[ℝ] (tangentImage F p)ᗮ :=
  (normalProjectionOnto F p).comp
    (ambientPushforwardDifferential F (tangentExtension p Yp) p)

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
@[simp]
theorem pointwiseSecondFundamentalFormNormalRaw_coe
    (F : C2Immersion n (M := M) I) (p : M)
    (Yp X : TangentSpace I p) :
    (pointwiseSecondFundamentalFormNormalRaw F p Yp X : (AmbientN n)) =
      pointwiseSecondFundamentalFormRaw F p Yp X := by
  simp [pointwiseSecondFundamentalFormNormalRaw,
    pointwiseSecondFundamentalFormRaw, normalProjectionOnto,
    secondFundamentalForm, normalComponent]

omit [FiniteDimensional ℝ E] in
theorem pointwiseSecondFundamentalFormNormalRaw_add
    (F : C2Immersion n (M := M) I) (p : M) (Yp Zp : TangentSpace I p) :
    pointwiseSecondFundamentalFormNormalRaw F p (Yp + Zp) =
      pointwiseSecondFundamentalFormNormalRaw F p Yp +
        pointwiseSecondFundamentalFormNormalRaw F p Zp := by
  apply ContinuousLinearMap.ext
  intro X
  apply Subtype.ext
  exact congrArg (fun L ↦ L X)
    (pointwiseSecondFundamentalFormRaw_add F p Yp Zp)

omit [FiniteDimensional ℝ E] in
theorem pointwiseSecondFundamentalFormNormalRaw_smul
    (F : C2Immersion n (M := M) I) (p : M) (a : ℝ) (Yp : TangentSpace I p) :
    pointwiseSecondFundamentalFormNormalRaw F p (a • Yp) =
      a • pointwiseSecondFundamentalFormNormalRaw F p Yp := by
  apply ContinuousLinearMap.ext
  intro X
  apply Subtype.ext
  exact congrArg (fun L ↦ L X)
    (pointwiseSecondFundamentalFormRaw_smul F p a Yp)

noncomputable local instance pointwiseTangentSpaceT2Space (p : M) :
    T2Space (TangentSpace I p) :=
  inferInstanceAs (T2Space E)

noncomputable local instance pointwiseTangentSpaceFiniteDimensional (p : M) :
    FiniteDimensional ℝ (TangentSpace I p) :=
  inferInstanceAs (FiniteDimensional ℝ E)

/-- The pointwise normal Gauss term as a linear map in its field-value slot. -/
def pointwiseSecondFundamentalFormLinear
    (F : C2Immersion n (M := M) I) (p : M) :
    TangentSpace I p →ₗ[ℝ]
      (TangentSpace I p →L[ℝ] (tangentImage F p)ᗮ) where
  toFun := pointwiseSecondFundamentalFormNormalRaw F p
  map_add' := pointwiseSecondFundamentalFormNormalRaw_add F p
  map_smul' := pointwiseSecondFundamentalFormNormalRaw_smul F p

/-- The genuine pointwise second fundamental form, bundled as a continuous bilinear map.

The outer slot is the pointwise value of the extended field and the inner slot is the
differentiating direction.  Its values lie in the orthogonal complement of the immersed tangent
plane by construction. -/
def pointwiseSecondFundamentalForm
    (F : C2Immersion n (M := M) I) (p : M) :
    TangentSpace I p →L[ℝ]
      (TangentSpace I p →L[ℝ] (tangentImage F p)ᗮ) :=
  ⟨pointwiseSecondFundamentalFormLinear F p,
    (pointwiseSecondFundamentalFormLinear F p).continuous_of_finiteDimensional⟩

@[simp]
theorem pointwiseSecondFundamentalForm_apply
    (F : C2Immersion n (M := M) I) (p : M) (Yp X : TangentSpace I p) :
    pointwiseSecondFundamentalForm F p Yp X =
      pointwiseSecondFundamentalFormNormalRaw F p Yp X := by
  change (pointwiseSecondFundamentalFormLinear F p) Yp X = _
  rfl

/-- Every admissible local extension computes the canonical pointwise form. -/
theorem secondFundamentalForm_eq_pointwise
    (F : C2Immersion n (M := M) I) (p : M)
    (Y : ∀ q : M, TangentSpace I q)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (hPush : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) (ambientPushforward F Y) p) :
    secondFundamentalForm F Y p =
      pointwiseSecondFundamentalFormRaw F p (Y p) := by
  let Z := tangentExtension p (Y p)
  have hZ : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Z q⟩ : TangentBundle I M)) p :=
    tangentExtension_mdifferentiableAt p (Y p)
  have hDiff : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q - Z q⟩ : TangentBundle I M)) p :=
    mdifferentiableAt_sub_section hY hZ
  have hPushZ : MDifferentiableAt I 𝓘(ℝ, (AmbientN n))
      (ambientPushforward F Z) p :=
    ambientPushforward_tangentExtension_mdifferentiableAt F p (Y p)
  exact secondFundamentalForm_eq_of_value_eq F p Y Z hDiff hPush hPushZ
    (by simp [Z])

/-- Ambient coercion of the normal-valued pointwise form recovers the field-based form for every
admissible extension. -/
theorem secondFundamentalForm_apply_eq_pointwise_coe
    (F : C2Immersion n (M := M) I) (p : M)
    (Y : ∀ q : M, TangentSpace I q)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (hPush : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) (ambientPushforward F Y) p)
    (X : TangentSpace I p) :
    secondFundamentalForm F Y p X =
      (pointwiseSecondFundamentalForm F p (Y p) X : (AmbientN n)) := by
  rw [secondFundamentalForm_eq_pointwise F p Y hY hPush]
  change pointwiseSecondFundamentalFormRaw F p (Y p) X =
    ((pointwiseSecondFundamentalFormNormalRaw F p (Y p) X :
      (tangentImage F p)ᗮ) : (AmbientN n))
  exact (pointwiseSecondFundamentalFormNormalRaw_coe F p (Y p) X).symm

end SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm.ambientPushforward_tangentExtension_mdifferentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm.ambientPushforward_tangentExtension_mdifferentiableAt

/-- info: 'SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalForm

/-- info: 'SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm.secondFundamentalForm_eq_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm.secondFundamentalForm_eq_pointwise

end AxiomCheck
