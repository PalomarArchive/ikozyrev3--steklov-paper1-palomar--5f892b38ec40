module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionImmersionDifferentialInjective
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Tangent and normal projections of an immersed surface

For a genuine C² immersion into Euclidean n-space, the image of the pointwise differential
is a finite-dimensional closed subspace.  This file constructs the actual Hilbert-space
orthogonal projections onto that tangent image and its orthogonal complement.  It also constructs
the inverse of the differential onto its range, so the ambient tangential projection has a
canonical lift back to the intrinsic tangent space.

This is pointwise linear geometry only.  It does not define a normal bundle, differentiate the
projections, construct the second fundamental form, or prove the Gauss formula.
-/

noncomputable section

open Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionImmersionNormalProjection

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionDifferentialInjective

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The actual tangent plane in ambient Euclidean n-space: the range of the immersion
differential at `p`. -/
def tangentImage (F : C2Immersion n (M := M) I) (p : M) : Submodule ℝ (AmbientN n) :=
  LinearMap.range (ambientDifferential F p).toLinearMap

/-- The tangent image is finite-dimensional and therefore closed. -/
theorem tangentImage_isClosed (F : C2Immersion n (M := M) I) (p : M) :
    IsClosed (tangentImage F p : Set (AmbientN n)) :=
  (tangentImage F p).closed_of_finiteDimensional

/-- The tangent image, with its inherited norm, is complete. -/
noncomputable instance tangentImageCompleteSpace (F : C2Immersion n (M := M) I) (p : M) :
    CompleteSpace (tangentImage F p) :=
  FiniteDimensional.complete ℝ (tangentImage F p)

/-- Completeness of the tangent image, stated as completeness of the underlying subset. -/
theorem tangentImage_isComplete (F : C2Immersion n (M := M) I) (p : M) :
    IsComplete (tangentImage F p : Set (AmbientN n)) :=
  (tangentImage_isClosed F p).isComplete

/-- Orthogonal projection from ambient space onto the tangent-image subtype. -/
def tangentProjectionOnto (F : C2Immersion n (M := M) I) (p : M) :
    (AmbientN n) →L[ℝ] tangentImage F p :=
  (tangentImage F p).orthogonalProjectionOnto

/-- Orthogonal projection from ambient space onto the normal-subspace subtype. -/
def normalProjectionOnto (F : C2Immersion n (M := M) I) (p : M) :
    (AmbientN n) →L[ℝ] (tangentImage F p)ᗮ :=
  (tangentImage F p)ᗮ.orthogonalProjectionOnto

/-- The ambient-valued tangential component. -/
def tangentComponent (F : C2Immersion n (M := M) I) (p : M) : (AmbientN n) →L[ℝ] (AmbientN n) :=
  (tangentImage F p).starProjection

/-- The ambient-valued normal component. -/
def normalComponent (F : C2Immersion n (M := M) I) (p : M) : (AmbientN n) →L[ℝ] (AmbientN n) :=
  (tangentImage F p)ᗮ.starProjection

theorem tangentComponent_mem (F : C2Immersion n (M := M) I) (p : M) (z : (AmbientN n)) :
    tangentComponent F p z ∈ tangentImage F p :=
  Submodule.starProjection_apply_mem _ _

theorem normalComponent_mem (F : C2Immersion n (M := M) I) (p : M) (z : (AmbientN n)) :
    normalComponent F p z ∈ (tangentImage F p)ᗮ :=
  Submodule.starProjection_apply_mem _ _

/-- Every ambient vector is the sum of its tangential and normal components. -/
theorem tangentComponent_add_normalComponent
    (F : C2Immersion n (M := M) I) (p : M) (z : (AmbientN n)) :
    tangentComponent F p z + normalComponent F p z = z :=
  Submodule.starProjection_add_starProjection_orthogonal (K := tangentImage F p) z

/-- Tangential and normal components are orthogonal, even when taken from different vectors. -/
theorem inner_tangentComponent_normalComponent_eq_zero
    (F : C2Immersion n (M := M) I) (p : M) (z w : (AmbientN n)) :
    (inner ℝ (tangentComponent F p z) (normalComponent F p w) : ℝ) = 0 :=
  Submodule.inner_right_of_mem_orthogonal
    (tangentComponent_mem F p z) (normalComponent_mem F p w)

/-- A vector produced by the immersion differential has zero normal component. -/
theorem normalComponent_ambientDifferential
    (F : C2Immersion n (M := M) I) (p : M) (v : TangentSpace I p) :
    normalComponent F p (ambientDifferential F p v) = 0 := by
  apply Submodule.starProjection_orthogonal_apply_eq_zero
  exact LinearMap.mem_range_self (ambientDifferential F p).toLinearMap v

/-- A vector produced by the immersion differential is fixed by tangential projection. -/
theorem tangentComponent_ambientDifferential
    (F : C2Immersion n (M := M) I) (p : M) (v : TangentSpace I p) :
    tangentComponent F p (ambientDifferential F p v) = ambientDifferential F p v := by
  apply Submodule.starProjection_eq_self_iff.mpr
  exact LinearMap.mem_range_self (ambientDifferential F p).toLinearMap v

/-- The injective immersion differential, regarded as a continuous linear equivalence onto its
actual ambient range. -/
noncomputable local instance tangentSpaceT2Space (p : M) : T2Space (TangentSpace I p) :=
  inferInstanceAs (T2Space E)

noncomputable local instance tangentSpaceFiniteDimensional (p : M) :
    FiniteDimensional ℝ (TangentSpace I p) :=
  inferInstanceAs (FiniteDimensional ℝ E)

def differentialRangeEquiv (F : C2Immersion n (M := M) I) (p : M) :
    TangentSpace I p ≃L[ℝ] tangentImage F p :=
  (LinearEquiv.ofInjective (ambientDifferential F p).toLinearMap
    (ambientDifferential_injective F p)).toContinuousLinearEquiv

@[simp]
theorem coe_differentialRangeEquiv_apply
    (F : C2Immersion n (M := M) I) (p : M) (v : TangentSpace I p) :
    ((differentialRangeEquiv F p v : tangentImage F p) : (AmbientN n)) =
      ambientDifferential F p v := by
  rfl

@[simp]
theorem ambientDifferential_differentialRangeEquiv_symm
    (F : C2Immersion n (M := M) I) (p : M) (z : tangentImage F p) :
    ambientDifferential F p ((differentialRangeEquiv F p).symm z) = z := by
  simpa only [coe_differentialRangeEquiv_apply] using congrArg Subtype.val
    ((differentialRangeEquiv F p).apply_symm_apply z)

/-- Lift the ambient tangential component uniquely back to the intrinsic tangent space. -/
def tangentialLift (F : C2Immersion n (M := M) I) (p : M) :
    (AmbientN n) →L[ℝ] TangentSpace I p :=
  (differentialRangeEquiv F p).symm.toContinuousLinearMap.comp (tangentProjectionOnto F p)

/-- Applying the immersion differential after the lift recovers the ambient tangential
component. -/
theorem ambientDifferential_tangentialLift
    (F : C2Immersion n (M := M) I) (p : M) (z : (AmbientN n)) :
    ambientDifferential F p (tangentialLift F p z) = tangentComponent F p z := by
  change ambientDifferential F p
      ((differentialRangeEquiv F p).symm (tangentProjectionOnto F p z)) =
    (tangentProjectionOnto F p z : (AmbientN n))
  exact ambientDifferential_differentialRangeEquiv_symm F p (tangentProjectionOnto F p z)

/-- The tangential lift is a left inverse to the differential on intrinsic tangent vectors. -/
theorem tangentialLift_ambientDifferential
    (F : C2Immersion n (M := M) I) (p : M) (v : TangentSpace I p) :
    tangentialLift F p (ambientDifferential F p v) = v := by
  change (differentialRangeEquiv F p).symm
      (tangentProjectionOnto F p (ambientDifferential F p v)) = v
  have hproj : tangentProjectionOnto F p (ambientDifferential F p v) =
      differentialRangeEquiv F p v := by
    apply Subtype.ext
    change tangentComponent F p (ambientDifferential F p v) =
      (differentialRangeEquiv F p v : (AmbientN n))
    rw [coe_differentialRangeEquiv_apply]
    exact tangentComponent_ambientDifferential F p v
  rw [hproj]
  exact (differentialRangeEquiv F p).symm_apply_apply v

end SteklovLean.HigherCodimensionImmersionNormalProjection

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.tangentImage_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.tangentImage_isClosed

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.tangentImage_isComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.tangentImage_isComplete

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.tangentProjectionOnto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.tangentProjectionOnto

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.normalProjectionOnto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.normalProjectionOnto

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.tangentComponent_add_normalComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.tangentComponent_add_normalComponent

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.inner_tangentComponent_normalComponent_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.inner_tangentComponent_normalComponent_eq_zero

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.normalComponent_ambientDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.normalComponent_ambientDifferential

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.tangentComponent_ambientDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.tangentComponent_ambientDifferential

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.differentialRangeEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.differentialRangeEquiv

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.coe_differentialRangeEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.coe_differentialRangeEquiv_apply

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.ambientDifferential_differentialRangeEquiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.ambientDifferential_differentialRangeEquiv_symm

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.tangentialLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.tangentialLift

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.ambientDifferential_tangentialLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.ambientDifferential_tangentialLift

/-- info: 'SteklovLean.HigherCodimensionImmersionNormalProjection.tangentialLift_ambientDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionNormalProjection.tangentialLift_ambientDifferential

end AxiomCheck
