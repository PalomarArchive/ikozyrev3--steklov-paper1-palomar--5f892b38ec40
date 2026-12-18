module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry
public import SteklovLean.HigherCodimensionImmersionLeviCivita

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# The extrinsic tangent connection of an immersion

The ambient derivative of the pushed-forward tangent field is projected to the tangent image
and lifted back through the injective immersion differential.  This file bundles that operation
as an actual covariant derivative.  Its connection laws are consequences of the product rule;
no connection, metric-compatibility, or torsion hypothesis is supplied as input.
-/

noncomputable section

open Manifold Bundle Set Filter
open scoped ContDiff Manifold Bundle

namespace SteklovLean.HigherCodimensionImmersionExtrinsicConnection

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionNormalProjection
open HigherCodimensionImmersionGaussFormula HigherCodimensionImmersionGaussTensoriality
open HigherCodimensionImmersionPointwiseSecondFundamentalForm
open HigherCodimensionImmersionSecondFundamentalFormSymmetry
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionLeviCivita
open SteklovLean.ChartConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 2 M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] in
/-- A differentiable tangent section has differentiable actual ambient pushforward under a
C² immersion. -/
theorem ambientPushforward_mdifferentiableAt
    (F : C2Immersion n (M := M) I) (p : M)
    (Y : ∀ q : M, TangentSpace I q)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p) :
    MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) (ambientPushforward F Y) p := by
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

/-- The tangent projection/lift of the actual ambient derivative. -/
def extrinsicTangentConnectionFun
    (F : C2Immersion n (M := M) I)
    (Y : ∀ q : M, TangentSpace I q) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  extrinsicTangentDerivative F Y p

theorem extrinsicTangentConnectionFun_add
    (F : C2Immersion n (M := M) I) (p : M)
    (Y Z : ∀ q : M, TangentSpace I q)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (hZ : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Z q⟩ : TangentBundle I M)) p) :
    extrinsicTangentConnectionFun F (Y + Z) p =
      extrinsicTangentConnectionFun F Y p + extrinsicTangentConnectionFun F Z p := by
  have hPushY := ambientPushforward_mdifferentiableAt F p Y hY
  have hPushZ := ambientPushforward_mdifferentiableAt F p Z hZ
  have hPush : ambientPushforward F (Y + Z) =
      ambientPushforward F Y + ambientPushforward F Z := by
    funext q
    simp [ambientPushforward, map_add]
  unfold extrinsicTangentConnectionFun extrinsicTangentDerivative
  unfold ambientPushforwardDifferential
  rw [hPush, mvfderiv_add hPushY hPushZ]
  ext X
  simp

theorem extrinsicTangentConnectionFun_leibniz
    (F : C2Immersion n (M := M) I) (p : M)
    (Y : ∀ q : M, TangentSpace I q) (g : M → ℝ)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g p) :
    extrinsicTangentConnectionFun F (g • Y) p =
      g p • extrinsicTangentConnectionFun F Y p +
        (mvfderiv I g p).smulRight (Y p) := by
  have hPushY := ambientPushforward_mdifferentiableAt F p Y hY
  have hPush : ambientPushforward F (g • Y) =
      g • ambientPushforward F Y := by
    funext q
    simp [ambientPushforward, map_smul]
  unfold extrinsicTangentConnectionFun extrinsicTangentDerivative
  unfold ambientPushforwardDifferential
  rw [hPush, mvfderiv_smul hg hPushY]
  ext X
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul]
  rw [show ambientPushforward F Y p = ambientDifferential F p (Y p) by rfl]
  rw [tangentialLift_ambientDifferential]

/-- The genuine extrinsic tangent covariant derivative. -/
def extrinsicTangentConnection
    (F : C2Immersion n (M := M) I) :
    CovariantDerivative I E (fun p : M ↦ TangentSpace I p) where
  toFun := extrinsicTangentConnectionFun F
  isCovariantDerivativeOnUniv := by
    refine {
      add := ?_
      leibniz := ?_ }
    · exact fun hY hZ _ ↦ extrinsicTangentConnectionFun_add F _ _ _ hY hZ
    · exact fun hY hg _ ↦ extrinsicTangentConnectionFun_leibniz F _ _ _ hY hg

@[simp]
theorem extrinsicTangentConnection_apply
    (F : C2Immersion n (M := M) I)
    (Y : ∀ q : M, TangentSpace I q) (p : M) :
    extrinsicTangentConnection F Y p = extrinsicTangentDerivative F Y p :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- On the canonical constant-coordinate extension, the chart-flat derivative at the chart
centre vanishes. -/
theorem flatOnTrivialization_tangentExtension_eq_zero
    (p : M) (Yp : TangentSpace I p) :
    flatOnTrivialization I p (tangentExtension p Yp) p = 0 := by
  rw [flatOnTrivialization]
  simp only [dite_eq_left (show p ∈ (chartAt H p).source by simp)]
  apply ContinuousLinearMap.ext
  intro X
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  have hEq :
      (fun y : E ↦ trivializationCoords I p (tangentExtension p Yp)
          ((extChartAt I p).symm y))
        =ᶠ[nhdsWithin (extChartAt I p p) (range I)] (fun _ : E ↦ Yp) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) p] with y hy
    exact vectorFieldChart_tangentExtension_eq p Yp hy
  have hDeriv :
      fderivWithin ℝ
          (fun y : E ↦ trivializationCoords I p (tangentExtension p Yp)
            ((extChartAt I p).symm y))
          (range I) (extChartAt I p p) =
        fderivWithin ℝ (fun _ : E ↦ Yp) (range I) (extChartAt I p p) :=
    hEq.fderivWithin_eq_of_mem (mem_range_self _)
  have hApp := congrArg
    (fun L : E →L[ℝ] E ↦ L (show E from X)) hDeriv
  have hConst :
      fderivWithin ℝ (fun _ : E ↦ Yp) (range I) (extChartAt I p p) = 0 := by
    exact fderivWithin_const_apply (𝕜 := ℝ) (E := E) Yp
  rw [hConst] at hApp
  have hZero :
      (fderivWithin ℝ
          (fun y : E ↦ trivializationCoords I p (tangentExtension p Yp)
            ((extChartAt I p).symm y))
          (range I) (extChartAt I p p)) (show E from X) = 0 := by
    change _ = (0 : E) at hApp
    exact hApp
  exact (congrArg
    (Trivialization.symmL ℝ
      (trivializationAt E (TangentSpace I (M := M)) p) p) hZero).trans
      (map_zero _)

/-- The full ambient Hessian symmetry implies symmetry of the projected extrinsic derivative on
canonical local extensions. -/
theorem extrinsicTangentConnection_tangentExtension_symm
    (F : C2Immersion n (M := M) I) (p : M) (X Y : TangentSpace I p) :
    extrinsicTangentConnection F (tangentExtension p Y) p X =
      extrinsicTangentConnection F (tangentExtension p X) p Y := by
  change tangentialLift F p
      (ambientPushforwardDifferential F (tangentExtension p Y) p X) =
    tangentialLift F p
      (ambientPushforwardDifferential F (tangentExtension p X) p Y)
  rw [ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv F p Y]
  rw [ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv F p X]
  exact congrArg (tangentialLift F p) (sndFDeriv_slice_symm F p X Y)

/-- Canonical constant-coordinate extensions commute at their centre.  This is deduced from the
already formalized torsion-free chart-flat derivative rather than assumed as a bracket identity. -/
theorem mlieBracket_tangentExtension_eq_zero
    (p : M) (X Y : TangentSpace I p) :
    VectorField.mlieBracket I (tangentExtension p X) (tangentExtension p Y) p = 0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := flatOnTrivialization_torsion_eq_zero_self I p
    (tangentExtension p X) (tangentExtension p Y)
    (tangentExtension_mdifferentiableAt p X)
    (tangentExtension_mdifferentiableAt p Y)
  rw [flatOnTrivialization_tangentExtension_eq_zero,
    flatOnTrivialization_tangentExtension_eq_zero] at h
  simpa using h.symm

/-- The extrinsic tangent connection is torsion-free.  The proof evaluates the tensor on genuine
canonical chart extensions, uses symmetry of the actual ambient second derivative, and computes
their Lie bracket through Mathlib's chart-flat torsion theorem. -/
theorem extrinsicTangentConnection_torsion_eq_zero
    (F : C2Immersion n (M := M) I) :
    (extrinsicTangentConnection F).torsion = 0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  ext p X Y
  let Xext := tangentExtension p X
  let Yext := tangentExtension p Y
  have hX : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Xext q⟩ : TangentBundle I M)) p :=
    tangentExtension_mdifferentiableAt p X
  have hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Yext q⟩ : TangentBundle I M)) p :=
    tangentExtension_mdifferentiableAt p Y
  calc
    (extrinsicTangentConnection F).torsion p X Y =
        extrinsicTangentConnection F Yext p X -
          extrinsicTangentConnection F Xext p Y -
            VectorField.mlieBracket I Xext Yext p := by
      simpa [Xext, Yext] using
        (extrinsicTangentConnection F).torsion_apply hX hY
    _ = 0 := by
      rw [show extrinsicTangentConnection F Yext p X =
          extrinsicTangentConnection F Xext p Y by
        simpa [Xext, Yext] using
          extrinsicTangentConnection_tangentExtension_symm F p X Y]
      rw [show VectorField.mlieBracket I Xext Yext p = 0 by
        simpa [Xext, Yext] using mlieBracket_tangentExtension_eq_zero p X Y]
      simp

omit [FiniteDimensional ℝ E] in
/-- Product rule for the Euclidean inner product of two actual ambient pushforwards, expressed
with their manifold derivatives. -/
theorem mvfderiv_inner_ambientPushforward
    (F : C2Immersion n (M := M) I) (p : M)
    (Y Z : ∀ q : M, TangentSpace I q)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (hZ : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Z q⟩ : TangentBundle I M)) p)
    (X : TangentSpace I p) :
    mvfderiv I
        (fun q ↦ inner ℝ (ambientPushforward F Y q) (ambientPushforward F Z q)) p X =
      inner ℝ (ambientPushforwardDifferential F Y p X) (ambientPushforward F Z p) +
        inner ℝ (ambientPushforward F Y p) (ambientPushforwardDifferential F Z p X) := by
  let U := ambientPushforward F Y
  let V := ambientPushforward F Z
  have hU : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) U p :=
    ambientPushforward_mdifferentiableAt F p Y hY
  have hV : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) V p :=
    ambientPushforward_mdifferentiableAt F p Z hZ
  have hUc : DifferentiableWithinAt ℝ
      (fun y ↦ U ((extChartAt I p).symm y))
      (range I) (extChartAt I p p) := by
    have h := MDifferentiableAt.differentiableWithinAt_writtenInExtChartAt hU
    simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using h
  have hVc : DifferentiableWithinAt ℝ
      (fun y ↦ V ((extChartAt I p).symm y))
      (range I) (extChartAt I p p) := by
    have h := MDifferentiableAt.differentiableWithinAt_writtenInExtChartAt hV
    simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using h
  have hInnerChart : DifferentiableWithinAt ℝ
      (fun y ↦ inner ℝ (U ((extChartAt I p).symm y))
        (V ((extChartAt I p).symm y)))
      (range I) (extChartAt I p p) := hUc.inner ℝ hVc
  have hInner : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun q ↦ inner ℝ (U q) (V q)) p := by
    have hChartCont := hInnerChart.continuousWithinAt
    have hCont : ContinuousAt (fun q ↦ inner ℝ (U q) (V q)) p := by
      rw [← continuousWithinAt_univ]
      rw [continuousWithinAt_iff_source (I := I)]
      simpa [Function.comp_def] using hChartCont
    rw [mdifferentiableAt_iff]
    refine ⟨hCont, ?_⟩
    simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using hInnerChart
  have hProduct :=
    (hUc.hasFDerivWithinAt.inner ℝ hVc.hasFDerivWithinAt).fderivWithin
      I.uniqueDiffWithinAt_image
  have hProductX := congrArg (fun L : E →L[ℝ] ℝ ↦ L (show E from X)) hProduct
  rw [SteklovLean.ChartDeriv.mvfderiv_eq_fderivWithin I hInner X]
  change
    (fderivWithin ℝ
      (fun y ↦ inner ℝ (U ((extChartAt I p).symm y))
        (V ((extChartAt I p).symm y)))
      (range I) (extChartAt I p p)) (show E from X) = _
  rw [hProductX]
  rw [show fderivWithin ℝ (fun y ↦ U ((extChartAt I p).symm y))
      (range I) (extChartAt I p p) = ambientPushforwardDifferential F Y p by
    symm
    exact ambientPushforwardDifferential_eq_chartDerivative F p Y hU]
  rw [show fderivWithin ℝ (fun y ↦ V ((extChartAt I p).symm y))
      (range I) (extChartAt I p p) = ambientPushforwardDifferential F Z p by
    symm
    exact ambientPushforwardDifferential_eq_chartDerivative F p Z hV]
  rw [show (extChartAt I p).symm (extChartAt I p p) = p by simp]
  dsimp only [U, V]
  change
    inner ℝ (ambientPushforward F Y p)
        (ambientPushforwardDifferential F Z p X) +
      inner ℝ (ambientPushforwardDifferential F Y p X)
        (ambientPushforward F Z p) = _
  rw [add_comm]

/-- The extrinsic tangent connection preserves the genuine pullback Euclidean metric. -/
theorem extrinsicTangentConnection_metric
    (F : C2Immersion n (M := M) I) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    TangentContorsion.TangentMetricCompatible (extrinsicTangentConnection F) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  unfold TangentContorsion.TangentMetricCompatible
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro p X Y Z hX hY hZ
  have hProduct := mvfderiv_inner_ambientPushforward F p Y Z hY hZ (X p)
  have hMetricFunction :
      (fun q ↦ pullbackInner F q (Y q) (Z q)) =
        fun q ↦ inner ℝ (ambientPushforward F Y q) (ambientPushforward F Z q) := by
    funext q
    exact pullbackInner_apply F q (Y q) (Z q)
  have hYGauss :
      inner ℝ (ambientPushforwardDifferential F Y p (X p))
          (ambientDifferential F p (Z p)) =
        inner ℝ
          (ambientDifferential F p
            (extrinsicTangentConnection F Y p (X p)))
          (ambientDifferential F p (Z p)) := by
    have hDec := gauss_decomposition F Y p (X p)
    change ambientPushforwardDifferential F Y p (X p) =
      ambientDifferential F p (extrinsicTangentConnection F Y p (X p)) +
        secondFundamentalForm F Y p (X p) at hDec
    rw [hDec]
    rw [inner_add_left]
    have hOrth := inner_ambientDifferential_secondFundamentalForm_eq_zero
      F Y p (X p) (Z p)
    have hOrth' :
        inner ℝ (secondFundamentalForm F Y p (X p))
          (ambientDifferential F p (Z p)) = 0 := by
      rw [real_inner_comm]
      exact hOrth
    rw [hOrth', add_zero]
  have hZGauss :
      inner ℝ (ambientDifferential F p (Y p))
          (ambientPushforwardDifferential F Z p (X p)) =
        inner ℝ (ambientDifferential F p (Y p))
          (ambientDifferential F p
            (extrinsicTangentConnection F Z p (X p))) := by
    have hDec := gauss_decomposition F Z p (X p)
    change ambientPushforwardDifferential F Z p (X p) =
      ambientDifferential F p (extrinsicTangentConnection F Z p (X p)) +
        secondFundamentalForm F Z p (X p) at hDec
    rw [hDec]
    rw [inner_add_right]
    rw [inner_ambientDifferential_secondFundamentalForm_eq_zero]
    simp
  change
    mvfderiv I (fun q ↦ pullbackInner F q (Y q) (Z q)) p (X p) =
      pullbackInner F p (extrinsicTangentConnection F Y p (X p)) (Z p) +
        pullbackInner F p (Y p) (extrinsicTangentConnection F Z p (X p))
  rw [hMetricFunction, hProduct]
  rw [pullbackInner_apply, pullbackInner_apply]
  change
    inner ℝ (ambientPushforwardDifferential F Y p (X p))
        (ambientDifferential F p (Z p)) +
      inner ℝ (ambientDifferential F p (Y p))
        (ambientPushforwardDifferential F Z p (X p)) = _
  rw [hYGauss, hZGauss]

section LeviAgreement

variable [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [T2Space M] [IsManifold I ∞ M]

/-- The connection obtained by tangentially projecting the ambient derivative agrees, on every
differentiable tangent section, with the independently constructed induced Levi--Civita
connection. -/
theorem inducedLeviConnection_eq_extrinsic_at
    (F : C2Immersion n (M := M) I) {p : M}
    {Y : ∀ q : M, TangentSpace I q}
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p) :
    inducedLeviConnection F Y p = extrinsicTangentConnection F Y p := by
  exact inducedLeviConnection_agree_at F (extrinsicTangentConnection F)
    (extrinsicTangentConnection_metric F)
    (extrinsicTangentConnection_torsion_eq_zero F) hY

/-- The genuine ambient Gauss formula with the intrinsic derivative identified as the induced
Levi--Civita derivative. -/
theorem ambientPushforwardDifferential_eq_inducedLevi_add_secondFundamentalForm
    (F : C2Immersion n (M := M) I) (p : M)
    (Y : ∀ q : M, TangentSpace I q)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (X : TangentSpace I p) :
    ambientPushforwardDifferential F Y p X =
      ambientDifferential F p (inducedLeviConnection F Y p X) +
        secondFundamentalForm F Y p X := by
  rw [inducedLeviConnection_eq_extrinsic_at F hY]
  exact gauss_decomposition F Y p X

end LeviAgreement

end SteklovLean.HigherCodimensionImmersionExtrinsicConnection

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionExtrinsicConnection.extrinsicTangentConnection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionExtrinsicConnection.extrinsicTangentConnection

/-- info: 'SteklovLean.HigherCodimensionImmersionExtrinsicConnection.extrinsicTangentConnection_torsion_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionExtrinsicConnection.extrinsicTangentConnection_torsion_eq_zero

/-- info: 'SteklovLean.HigherCodimensionImmersionExtrinsicConnection.extrinsicTangentConnection_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionExtrinsicConnection.extrinsicTangentConnection_metric

/-- info: 'SteklovLean.HigherCodimensionImmersionExtrinsicConnection.inducedLeviConnection_eq_extrinsic_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionExtrinsicConnection.inducedLeviConnection_eq_extrinsic_at

/-- info: 'SteklovLean.HigherCodimensionImmersionExtrinsicConnection.ambientPushforwardDifferential_eq_inducedLevi_add_secondFundamentalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionExtrinsicConnection.ambientPushforwardDifferential_eq_inducedLevi_add_secondFundamentalForm

end AxiomCheck
