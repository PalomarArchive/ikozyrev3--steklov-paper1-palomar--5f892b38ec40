module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionImmersionCoordinateGradient
public import SteklovLean.HigherCodimensionImmersionExtrinsicConnection
public import SteklovLean.CovariantHessian
public import SteklovLean.SecondOrderPre

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Intrinsic Hessians of ambient coordinates of an immersion

For the genuine pullback Riemannian metric, the already constructed tangential lift of an
ambient coordinate vector is exactly the metric gradient of the restricted coordinate.  This
file first proves that equality and the resulting differentiability of the actual coordinate
gradient section.  It then relates the induced Levi--Civita Hessian to the actual normal-valued
second fundamental form.
-/

noncomputable section

open Bundle Manifold
open scoped BigOperators Bundle ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionImmersionCoordinateHessian

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionCoordinateGradient HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionNormalProjection HigherCodimensionImmersionGaussFormula HigherCodimensionImmersionExtrinsicConnection
open HigherCodimensionImmersionGaussTensoriality
open HigherCodimensionImmersionPointwiseSecondFundamentalForm HigherCodimensionImmersionSecondFundamentalFormSymmetry
open HigherCodimensionImmersionLeviCivita
open HigherCodimensionMinimalCoordinateTrace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- The tangential lift of the ambient coordinate vector is the genuine Riemannian gradient of
the restricted coordinate for the pullback metric. -/
theorem coordinateGradient_eq_grad
    (F : C2Immersion n (M := M) I) (i : Fin n) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    coordinateGradient F p i =
      ContGrad.grad I (C2Immersion.immersionCoordinate F i) p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  apply ext_inner_right ℝ
  intro X
  change pullbackInner F p (coordinateGradient F p i) X =
    pullbackInner F p (ContGrad.grad I (C2Immersion.immersionCoordinate F i) p) X
  rw [pullbackInner_coordinateGradient_eq_mfderiv]
  exact ContGrad.mvfderiv_eq_inner_grad I
    (C2Immersion.immersionCoordinate F i) p X

/-- Fieldwise form of `coordinateGradient_eq_grad`. -/
theorem coordinateGradient_eq_grad_fun
    (F : C2Immersion n (M := M) I) (i : Fin n) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    (fun p ↦ coordinateGradient F p i) =
      ContGrad.grad I (C2Immersion.immersionCoordinate F i) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  funext p
  exact coordinateGradient_eq_grad F i p

/-- The actual coordinate-gradient section is C¹, derived from C² regularity of the immersion
and C¹ regularity of its pullback metric. -/
theorem coordinateGradient_contMDiff_one
    (F : C2Immersion n (M := M) I) (i : Fin n) :
    ContMDiff I I.tangent 1
      (T% (fun p ↦ coordinateGradient F p i)) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have hEq :
      (fun p ↦ (⟨p, coordinateGradient F p i⟩ : TangentBundle I M)) =
        (T% (ContGrad.grad I (C2Immersion.immersionCoordinate F i))) := by
    funext p
    exact congrArg (TotalSpace.mk' E p) (coordinateGradient_eq_grad F i p)
  rw [hEq]
  exact ContGrad.contMDiff_grad_of_contMDiff_two I
    (C2Immersion.immersionCoordinate_contMDiff_two F i)

/-- Pointwise differentiability form consumed by the vector Gauss theorem. -/
theorem coordinateGradient_mdifferentiableAt
    (F : C2Immersion n (M := M) I) (i : Fin n) (p : M) :
    MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, coordinateGradient F q i⟩ : TangentBundle I M)) p := by
  exact (coordinateGradient_contMDiff_one F i p).mdifferentiableAt one_ne_zero

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- Differentiating an ambient coordinate of an actual ambient pushforward applies that coordinate
to the actual ambient derivative. -/
theorem mvfderiv_ambientCoordinate_ambientPushforward
    (F : C2Immersion n (M := M) I) (i : Fin n) (p : M)
    (Y : ∀ q : M, TangentSpace I q)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (X : TangentSpace I p) :
    mvfderiv I
        (fun q ↦ ambientCoordinate i (ambientPushforward F Y q)) p X =
      ambientCoordinate i (ambientPushforwardDifferential F Y p X) := by
  have hPush := ambientPushforward_mdifferentiableAt F p Y hY
  let U := ambientPushforward F Y
  have hUc : DifferentiableWithinAt ℝ
      (fun y ↦ U ((extChartAt I p).symm y))
      (Set.range I) (extChartAt I p p) := by
    have h := MDifferentiableAt.differentiableWithinAt_writtenInExtChartAt hPush
    simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using h
  have hChain : HasFDerivWithinAt
      (fun y ↦ ambientCoordinate i (U ((extChartAt I p).symm y)))
      ((ambientCoordinate i).comp
        (fderivWithin ℝ (fun y ↦ U ((extChartAt I p).symm y))
          (Set.range I) (extChartAt I p p)))
      (Set.range I) (extChartAt I p p) :=
    (ambientCoordinate i).hasFDerivAt.comp_hasFDerivWithinAt _ hUc.hasFDerivWithinAt
  have hCoordChart : DifferentiableWithinAt ℝ
      (fun y ↦ ambientCoordinate i (U ((extChartAt I p).symm y)))
      (Set.range I) (extChartAt I p p) := hChain.differentiableWithinAt
  have hCoord : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
      (fun q ↦ ambientCoordinate i (U q)) p := by
    have hChartCont := hCoordChart.continuousWithinAt
    have hCont : ContinuousAt (fun q ↦ ambientCoordinate i (U q)) p := by
      rw [← continuousWithinAt_univ]
      rw [continuousWithinAt_iff_source (I := I)]
      simpa [Function.comp_def] using hChartCont
    rw [mdifferentiableAt_iff]
    refine ⟨hCont, ?_⟩
    simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using hCoordChart
  have hDerivative := hChain.fderivWithin I.uniqueDiffWithinAt_image
  have hDerivativeX := congrArg (fun L : E →L[ℝ] ℝ ↦ L (show E from X)) hDerivative
  rw [SteklovLean.ChartDeriv.mvfderiv_eq_fderivWithin I hCoord X]
  change
    (fderivWithin ℝ
      (fun y ↦ ambientCoordinate i (U ((extChartAt I p).symm y)))
      (Set.range I) (extChartAt I p p)) (show E from X) = _
  rw [hDerivativeX]
  rw [show fderivWithin ℝ (fun y ↦ U ((extChartAt I p).symm y))
      (Set.range I) (extChartAt I p p) = ambientPushforwardDifferential F Y p by
    symm
    exact ambientPushforwardDifferential_eq_chartDerivative F p Y hPush]
  rfl

/-- The intrinsic Levi--Civita Hessian of an ambient coordinate is the corresponding ambient
coordinate of the genuine pointwise second fundamental form.  With the project's Gauss
convention the sign is positive. -/
theorem coordinateHessian_inner_eq_secondFundamentalForm
    (F : C2Immersion n (M := M) I) (i : Fin n) (p : M)
    (X Y : TangentSpace I p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    pullbackInner F p
        (CovariantHessian.hessian I (inducedLeviConnection F)
          (C2Immersion.immersionCoordinate F i) p X) Y =
      inner ℝ (ambientStandardVector i)
        (pointwiseSecondFundamentalForm F p X Y : (AmbientN n)) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let G : ∀ q : M, TangentSpace I q := fun q ↦ coordinateGradient F q i
  let Xext : ∀ q : M, TangentSpace I q := tangentExtension p X
  let Yext : ∀ q : M, TangentSpace I q := tangentExtension p Y
  have hG : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, G q⟩ : TangentBundle I M)) p := by
    simpa only [G] using coordinateGradient_mdifferentiableAt F i p
  have hX : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Xext q⟩ : TangentBundle I M)) p := by
    simpa only [Xext] using tangentExtension_mdifferentiableAt p X
  have hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Yext q⟩ : TangentBundle I M)) p := by
    simpa only [Yext] using tangentExtension_mdifferentiableAt p Y
  have hMetric := extrinsicTangentConnection_metric F
  change TangentContorsion.TangentMetricCompatible
    (extrinsicTangentConnection F) at hMetric
  unfold TangentContorsion.TangentMetricCompatible at hMetric
  rw [CovariantDerivative.isMetricCompatible_iff] at hMetric
  have hMetricRule := hMetric hX hG hY
  have hMetricFunction :
      (fun q ↦ inner ℝ (G q) (Yext q)) =
        (fun q ↦ ambientCoordinate i (ambientPushforward F Yext q)) := by
    funext q
    change pullbackInner F q (G q) (Yext q) = _
    exact pullbackInner_coordinateGradient F q i (Yext q)
  rw [hMetricFunction] at hMetricRule
  have hXself : Xext p = X := by simp [Xext]
  have hYself : Yext p = Y := by simp [Yext]
  have hMetricRule' :
      mvfderiv I
          (fun q ↦ ambientCoordinate i (ambientPushforward F Yext q)) p X =
        inner ℝ (extrinsicTangentConnection F G p X) Y +
          inner ℝ (G p) (extrinsicTangentConnection F Yext p X) := by
    simpa only [hXself, hYself] using hMetricRule
  rw [mvfderiv_ambientCoordinate_ambientPushforward F i p Yext hY X] at hMetricRule'
  have hLeviG := inducedLeviConnection_eq_extrinsic_at F hG
  have hLeviY := inducedLeviConnection_eq_extrinsic_at F hY
  rw [← hLeviG, ← hLeviY] at hMetricRule'
  change
    ambientCoordinate i (ambientPushforwardDifferential F Yext p X) =
      pullbackInner F p
          (inducedLeviConnection F G p X) Y +
        pullbackInner F p (G p) (inducedLeviConnection F Yext p X)
    at hMetricRule'
  have hGauss :=
    ambientPushforwardDifferential_eq_inducedLevi_add_secondFundamentalForm
      F p Yext hY X
  have hGaussCoord := congrArg (ambientCoordinate i) hGauss
  rw [map_add] at hGaussCoord
  rw [← pullbackInner_coordinateGradient F p i] at hGaussCoord
  rw [secondFundamentalForm_apply_eq_pointwise_coe F p Yext hY
    (ambientPushforward_mdifferentiableAt F p Yext hY) X] at hGaussCoord
  rw [hYself] at hGaussCoord
  rw [show G = fun q ↦ coordinateGradient F q i by rfl] at hMetricRule'
  change pullbackInner F p
      (inducedLeviConnection F
        (ContGrad.grad I (C2Immersion.immersionCoordinate F i)) p X) Y = _
  rw [← coordinateGradient_eq_grad_fun F i]
  have hRaw :
      pullbackInner F p
          (inducedLeviConnection F (fun q ↦ coordinateGradient F q i) p X) Y =
        ambientCoordinate i
          (pointwiseSecondFundamentalForm F p Y X : (AmbientN n)) := by
    linear_combination hGaussCoord - hMetricRule'
  rw [hRaw]
  rw [pointwiseSecondFundamentalForm_symm F p X Y]
  exact ambientCoordinate_eq_inner_standardVector i
    (pointwiseSecondFundamentalForm F p X Y : (AmbientN n))

/-- The existing pointwise Hilbert--Schmidt Hessian density for an ambient coordinate is the
square root of the sum of squares of the corresponding ambient component of the genuine
pointwise second fundamental form in the selected orthonormal tangent basis. -/
theorem hessianHilbertSchmidtNorm_coordinate_eq
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2)
    (i : Fin n) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    SecondOrderPre.hessianHilbertSchmidtNorm I hE (inducedLeviConnection F)
        (C2Immersion.immersionCoordinate F i) p =
      Real.sqrt (∑ a : Fin 2, ∑ b : Fin 2,
        (inner ℝ (ambientStandardVector i)
          (pointwiseSecondFundamentalForm F p
            (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p a)
            (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p b) : (AmbientN n))) ^ 2) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let b := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  change
    Real.sqrt (∑ a : Fin 2,
      ‖CovariantHessian.hessian I (inducedLeviConnection F)
        (C2Immersion.immersionCoordinate F i) p (b a)‖ ^ 2) =
      Real.sqrt (∑ a : Fin 2, ∑ c : Fin 2,
        (inner ℝ (ambientStandardVector i)
          (pointwiseSecondFundamentalForm F p (b a) (b c) : (AmbientN n))) ^ 2)
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [← b.sum_sq_inner_left
    (CovariantHessian.hessian I (inducedLeviConnection F)
      (C2Immersion.immersionCoordinate F i) p (b a))]
  apply Finset.sum_congr rfl
  intro c hc
  congr 1
  change
    pullbackInner F p
        (CovariantHessian.hessian I (inducedLeviConnection F)
          (C2Immersion.immersionCoordinate F i) p (b a)) (b c) = _
  exact coordinateHessian_inner_eq_secondFundamentalForm F i p (b a) (b c)

end SteklovLean.HigherCodimensionImmersionCoordinateHessian

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinateHessian.coordinateGradient_eq_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinateHessian.coordinateGradient_eq_grad

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinateHessian.coordinateGradient_contMDiff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinateHessian.coordinateGradient_contMDiff_one

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinateHessian.mvfderiv_ambientCoordinate_ambientPushforward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinateHessian.mvfderiv_ambientCoordinate_ambientPushforward

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinateHessian.coordinateHessian_inner_eq_secondFundamentalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinateHessian.coordinateHessian_inner_eq_secondFundamentalForm

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinateHessian.hessianHilbertSchmidtNorm_coordinate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinateHessian.hessianHilbertSchmidtNorm_coordinate_eq

end AxiomCheck
