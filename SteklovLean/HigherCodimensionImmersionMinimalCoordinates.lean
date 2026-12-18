module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionImmersionCoordinateHessian
public import SteklovLean.HigherCodimensionMinimalCoordinateTrace

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Minimal immersions have harmonic ambient coordinates

This file contracts the genuine scalar Gauss formula for a `C2Immersion` in an orthonormal
two-frame.  The normal-valued pointwise second fundamental form is first composed with the actual
submodule inclusion into ambient Euclidean n-space.  Its half-trace is then the geometric mean-curvature
vector used here.  Consequently the induced Levi--Civita trace-Hessian of every ambient coordinate
is exactly twice the corresponding component of mean curvature, with the positive sign fixed by
the project's Gauss convention.
-/

noncomputable section

open Bundle Manifold
open scoped BigOperators Bundle ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionImmersionMinimalCoordinates

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric HigherCodimensionImmersionNormalProjection
open HigherCodimensionImmersionPointwiseSecondFundamentalForm HigherCodimensionImmersionCoordinateHessian
open HigherCodimensionImmersionLeviCivita HigherCodimensionMinimalCoordinateTrace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- The actual normal-valued pointwise second fundamental form, regarded as an ambient-valued
bilinear form through the genuine orthogonal-complement submodule inclusion. -/
def ambientPointwiseSecondFundamentalForm
    (F : C2Immersion n (M := M) I) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] (AmbientN n) :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  (((ContinuousLinearMap.compL ℝ (TangentSpace I p)
      ((tangentImage F p)ᗮ) (AmbientN n)) (((tangentImage F p)ᗮ).subtypeL)).comp
    (pointwiseSecondFundamentalForm F p))

@[simp]
theorem ambientPointwiseSecondFundamentalForm_apply
    (F : C2Immersion n (M := M) I) (p : M) (X Y : TangentSpace I p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    ambientPointwiseSecondFundamentalForm F p X Y =
      (pointwiseSecondFundamentalForm F p X Y : (AmbientN n)) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only [ambientPointwiseSecondFundamentalForm]
  rfl

/-- The actual pointwise mean-curvature vector of the immersion, with the surface convention
`H = (1/2) trace II`.  The chosen `Fin 2` frame is orthonormal for the genuine pullback metric. -/
def pointwiseMeanCurvature
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2) (p : M) : (AmbientN n) :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  meanCurvature (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p)
    (ambientPointwiseSecondFundamentalForm F p)

/-- Geometric pointwise minimality: the actual mean-curvature vector of the immersion vanishes. -/
def PointwiseMinimalAt
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2) (p : M) : Prop :=
  pointwiseMeanCurvature F hE p = 0

/-- Geometric minimality of the actual immersion at every point. -/
def IsMinimalImmersion
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2) : Prop :=
  ∀ p, PointwiseMinimalAt F hE p

/-- The induced Levi--Civita trace-Hessian of an ambient coordinate is exactly the scalar trace
of the corresponding coordinate contraction of the actual pointwise second fundamental form. -/
theorem coordinateLaplacian_eq_scalarTrace
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2)
    (i : Fin n) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    let b := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
    CovariantHessian.laplacian I (inducedLeviConnection F)
        (C2Immersion.immersionCoordinate F i) p =
      scalarTrace b
        (coordinateScalarForm i (ambientPointwiseSecondFundamentalForm F p)) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let b := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  dsimp only
  rw [show CovariantHessian.laplacian I (inducedLeviConnection F)
      (C2Immersion.immersionCoordinate F i) p =
      ∑ a : Fin 2, inner ℝ (b a)
        (CovariantHessian.hessian I (inducedLeviConnection F)
          (C2Immersion.immersionCoordinate F i) p (b a)) by
    exact LinearMap.trace_eq_sum_inner
      (CovariantHessian.hessian I (inducedLeviConnection F)
        (C2Immersion.immersionCoordinate F i) p).toLinearMap b]
  unfold scalarTrace
  apply Finset.sum_congr rfl
  intro a ha
  rw [real_inner_comm]
  change pullbackInner F p
      (CovariantHessian.hessian I (inducedLeviConnection F)
        (C2Immersion.immersionCoordinate F i) p (b a)) (b a) = _
  rw [coordinateHessian_inner_eq_secondFundamentalForm F i p (b a) (b a)]
  rw [coordinateScalarForm_apply, ambientPointwiseSecondFundamentalForm_apply]
  exact (ambientCoordinate_eq_inner_standardVector i
    (pointwiseSecondFundamentalForm F p (b a) (b a) : (AmbientN n))).symm

/-- Exact dimension-two mean-curvature identity, including its sign and factor two:
`Delta_g x_i = 2 <e_i,H>`. -/
theorem coordinateLaplacian_eq_two_inner_pointwiseMeanCurvature
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2)
    (i : Fin n) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    CovariantHessian.laplacian I (inducedLeviConnection F)
        (C2Immersion.immersionCoordinate F i) p =
      2 * inner ℝ (ambientStandardVector i) (pointwiseMeanCurvature F hE p) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let b := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  dsimp only
  rw [coordinateLaplacian_eq_scalarTrace F hE i p]
  rw [scalarTrace_coordinateScalarForm_eq_two_inner_meanCurvature]
  rfl

/-- A geometrically minimal immersion has harmonic ambient coordinate restrictions pointwise. -/
theorem coordinateLaplacian_eq_zero_of_pointwiseMinimalAt
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2)
    (i : Fin n) (p : M) (hminimal : PointwiseMinimalAt F hE p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    CovariantHessian.laplacian I (inducedLeviConnection F)
        (C2Immersion.immersionCoordinate F i) p = 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [coordinateLaplacian_eq_two_inner_pointwiseMeanCurvature F hE i p]
  rw [show pointwiseMeanCurvature F hE p = 0 from hminimal]
  simp

/-- Direct paper-shaped consumer: minimality gives simultaneous vanishing of the induced
Levi--Civita trace-Hessian of all ambient coordinate restrictions. -/
theorem all_coordinateLaplacians_eq_zero_of_minimal
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2)
    (hminimal : IsMinimalImmersion F hE) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    ∀ i : Fin n, ∀ p : M,
      CovariantHessian.laplacian I (inducedLeviConnection F)
        (C2Immersion.immersionCoordinate F i) p = 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro i p
  exact coordinateLaplacian_eq_zero_of_pointwiseMinimalAt F hE i p (hminimal p)

end SteklovLean.HigherCodimensionImmersionMinimalCoordinates

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionMinimalCoordinates.coordinateLaplacian_eq_scalarTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionMinimalCoordinates.coordinateLaplacian_eq_scalarTrace

/-- info: 'SteklovLean.HigherCodimensionImmersionMinimalCoordinates.coordinateLaplacian_eq_two_inner_pointwiseMeanCurvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionMinimalCoordinates.coordinateLaplacian_eq_two_inner_pointwiseMeanCurvature

/-- info: 'SteklovLean.HigherCodimensionImmersionMinimalCoordinates.coordinateLaplacian_eq_zero_of_pointwiseMinimalAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionMinimalCoordinates.coordinateLaplacian_eq_zero_of_pointwiseMinimalAt

/-- info: 'SteklovLean.HigherCodimensionImmersionMinimalCoordinates.all_coordinateLaplacians_eq_zero_of_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionMinimalCoordinates.all_coordinateLaplacians_eq_zero_of_minimal

end AxiomCheck
