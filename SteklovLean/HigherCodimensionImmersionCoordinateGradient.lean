module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionImmersionPullbackMetric
public import SteklovLean.HigherCodimensionImmersionNormalProjection
public import SteklovLean.HigherCodimensionMinimalCoordinateTrace

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Gradients of ambient coordinates for a genuine immersion

For a genuine C² immersion, the gradient of the restriction of an ambient coordinate is the
intrinsic lift of the tangential projection of the corresponding standard ambient vector.  This
file constructs that actual tangent vector and proves its defining identity against the genuine
pullback metric.  Applying the immersion differential recovers the tangential projection, so the
pullback-metric norm of the gradient is at most one.

All norms below are explicitly induced by the pullback metric through `dF`; no estimate is made in
the arbitrary model norm carried by `TangentSpace`.  This is a pointwise first-order result.  It
does not prove coordinate harmonicity, a Hessian identity, weighted Sobolev membership, or the
Paper 1 field `xco`.
-/

noncomputable section

open Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionImmersionCoordinateGradient

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionNormalProjection
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionMinimalCoordinateTrace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The actual intrinsic gradient of the `i`-th ambient coordinate, obtained by lifting the
orthogonal tangential projection of the standard ambient basis vector. -/
def coordinateGradient (F : C2Immersion n (M := M) I) (p : M) (i : Fin n) :
    TangentSpace I p :=
  tangentialLift F p (ambientStandardVector i)

/-- Pushing the coordinate gradient into ambient space gives exactly the tangential component of
the corresponding standard ambient vector. -/
theorem ambientDifferential_coordinateGradient
    (F : C2Immersion n (M := M) I) (p : M) (i : Fin n) :
    ambientDifferential F p (coordinateGradient F p i) =
      tangentComponent F p (ambientStandardVector i) := by
  exact ambientDifferential_tangentialLift F p (ambientStandardVector i)

/-- Orthogonal tangential projection does not change pairing against an immersed tangent vector. -/
theorem inner_tangentComponent_ambientDifferential
    (F : C2Immersion n (M := M) I) (p : M) (z : (AmbientN n))
    (X : TangentSpace I p) :
    (inner ℝ (tangentComponent F p z) (ambientDifferential F p X) : ℝ) =
      inner ℝ z (ambientDifferential F p X) := by
  have hnormal :
      (inner ℝ (normalComponent F p z) (ambientDifferential F p X) : ℝ) = 0 := by
    rw [real_inner_comm]
    rw [← tangentComponent_ambientDifferential F p X]
    exact inner_tangentComponent_normalComponent_eq_zero F p
      (ambientDifferential F p X) z
  calc
    (inner ℝ (tangentComponent F p z) (ambientDifferential F p X) : ℝ) =
        inner ℝ (tangentComponent F p z + normalComponent F p z)
          (ambientDifferential F p X) := by
            rw [inner_add_left, hnormal, add_zero]
    _ = inner ℝ z (ambientDifferential F p X) := by
      rw [tangentComponent_add_normalComponent]

/-- Exact gradient characterization in the actual pullback metric. -/
theorem pullbackInner_coordinateGradient
    (F : C2Immersion n (M := M) I) (p : M) (i : Fin n)
    (X : TangentSpace I p) :
    pullbackInner F p (coordinateGradient F p i) X =
      ambientCoordinate i (ambientDifferential F p X) := by
  rw [pullbackInner_apply, ambientDifferential_coordinateGradient]
  rw [inner_tangentComponent_ambientDifferential]
  exact (ambientCoordinate_eq_inner_standardVector i
    (ambientDifferential F p X)).symm

/-- The same characterization written as the genuine differential of the restricted coordinate. -/
theorem pullbackInner_coordinateGradient_eq_mfderiv
    (F : C2Immersion n (M := M) I) (p : M) (i : Fin n)
    (X : TangentSpace I p) :
    pullbackInner F p (coordinateGradient F p i) X =
      mfderiv I 𝓘(ℝ, ℝ) (C2Immersion.immersionCoordinate F i) p X := by
  rw [pullbackInner_coordinateGradient]
  exact (C2Immersion.mfderiv_immersionCoordinate_apply F i p X).symm

/-- The gradient characterization also agrees with the bundled coordinate differential used by
`HigherCodimensionImmersionInducedMetric`. -/
theorem pullbackInner_coordinateGradient_eq_coordinateDifferential
    (F : C2Immersion n (M := M) I) (p : M) (i : Fin n)
    (X : TangentSpace I p) :
    pullbackInner F p (coordinateGradient F p i) X =
      coordinateDifferential F i p X := by
  rw [pullbackInner_coordinateGradient, coordinateDifferential_eq]
  rfl

/-- The genuine pointwise norm induced by the pullback metric.  It is written through `dF` so it
cannot be confused with the unrelated model norm on `TangentSpace`. -/
def pullbackMetricNorm (F : C2Immersion n (M := M) I) (p : M)
    (X : TangentSpace I p) : ℝ :=
  ‖ambientDifferential F p X‖

omit [FiniteDimensional ℝ E] in
/-- The square of the pullback-metric norm is the pullback inner product with itself. -/
theorem pullbackMetricNorm_sq
    (F : C2Immersion n (M := M) I) (p : M) (X : TangentSpace I p) :
    pullbackMetricNorm F p X ^ 2 = pullbackInner F p X X := by
  rw [pullbackInner_apply, real_inner_self_eq_norm_sq]
  rfl

/-- Sharp pointwise pullback-metric norm bound for every ambient coordinate gradient. -/
theorem pullbackMetricNorm_coordinateGradient_le_one
    (F : C2Immersion n (M := M) I) (p : M) (i : Fin n) :
    pullbackMetricNorm F p (coordinateGradient F p i) ≤ 1 := by
  rw [pullbackMetricNorm, ambientDifferential_coordinateGradient]
  calc
    ‖tangentComponent F p (ambientStandardVector i)‖ ≤ ‖ambientStandardVector i‖ := by
      simpa [tangentComponent] using
        (tangentImage F p).norm_starProjection_apply_le (ambientStandardVector i)
    _ = 1 := by simp [ambientStandardVector]

/-- Sharp squared-norm form of the coordinate-gradient estimate. -/
theorem pullbackInner_coordinateGradient_self_le_one
    (F : C2Immersion n (M := M) I) (p : M) (i : Fin n) :
    pullbackInner F p (coordinateGradient F p i) (coordinateGradient F p i) ≤ 1 := by
  rw [← pullbackMetricNorm_sq]
  have h := pullbackMetricNorm_coordinateGradient_le_one F p i
  have hnonneg : 0 ≤ pullbackMetricNorm F p (coordinateGradient F p i) := norm_nonneg _
  nlinarith

end SteklovLean.HigherCodimensionImmersionCoordinateGradient

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinateGradient.ambientDifferential_coordinateGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinateGradient.ambientDifferential_coordinateGradient

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinateGradient.pullbackInner_coordinateGradient_eq_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinateGradient.pullbackInner_coordinateGradient_eq_mfderiv

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinateGradient.pullbackInner_coordinateGradient_eq_coordinateDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinateGradient.pullbackInner_coordinateGradient_eq_coordinateDifferential

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinateGradient.pullbackMetricNorm_coordinateGradient_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinateGradient.pullbackMetricNorm_coordinateGradient_le_one

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinateGradient.pullbackInner_coordinateGradient_self_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinateGradient.pullbackInner_coordinateGradient_self_le_one

end AxiomCheck
