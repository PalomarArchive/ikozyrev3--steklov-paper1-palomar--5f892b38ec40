module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionImmersionNormalProjection

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Pointwise Gauss decomposition for an immersed surface

For a genuine C² immersion and an intrinsic vector field `Y`, this file differentiates the
actual ambient pushforward `p ↦ dFₚ(Yₚ)`.  Its tangential and normal orthogonal projections define
an extrinsic tangential derivative and a vector-valued second fundamental form.  The Gauss
decomposition and its projection, normality, orthogonality, and linearity statements then follow
from the genuine Hilbert-space projections constructed in `HigherCodimensionImmersionNormalProjection`.

This is deliberately not yet a Levi--Civita theorem.  We do not identify the extrinsic
tangential derivative with `inducedLeviConnection`, prove symmetry of the second fundamental
form, define or trace mean curvature, or assert minimality or coordinate harmonicity.
-/

noncomputable section

open Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionImmersionGaussFormula

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionNormalProjection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The actual ambient pushforward of an intrinsic vector field. -/
def ambientPushforward (F : C2Immersion n (M := M) I)
    (Y : ∀ p : M, TangentSpace I p) : M → (AmbientN n) :=
  fun p ↦ ambientDifferential F p (Y p)

/-- The manifold differential of the ambient pushforward, canonically valued in `(AmbientN n)`.

As for Mathlib's `mvfderiv`, this expression is the genuine derivative when the displayed
ambient pushforward is manifold-differentiable at `p`; the theorem
`hasMFDerivAt_ambientPushforward` below records that semantic condition explicitly. -/
def ambientPushforwardDifferential (F : C2Immersion n (M := M) I)
    (Y : ∀ p : M, TangentSpace I p) (p : M) :
    TangentSpace I p →L[ℝ] (AmbientN n) :=
  mvfderiv I (ambientPushforward F Y) p

/-- The directional ambient derivative of the pushed-forward vector field. -/
def ambientDirectionalDerivative (F : C2Immersion n (M := M) I)
    (Y : ∀ p : M, TangentSpace I p) (p : M) (X : TangentSpace I p) : (AmbientN n) :=
  ambientPushforwardDifferential F Y p X

/-- Under the explicit differentiability hypothesis, the bundled differential above is the
actual manifold derivative of the ambient pushforward. -/
theorem hasMFDerivAt_ambientPushforward
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p) (p : M)
    (hY : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) (ambientPushforward F Y) p) :
    HasMFDerivAt I 𝓘(ℝ, (AmbientN n)) (ambientPushforward F Y) p
      (ambientPushforwardDifferential F Y p) := by
  exact hY.hasMFDerivAt

/-- The tangential part of the ambient derivative, lifted back to the intrinsic tangent space.

The result is an actual continuous linear map in the differentiating direction `X`. -/
def extrinsicTangentDerivative (F : C2Immersion n (M := M) I)
    (Y : ∀ p : M, TangentSpace I p) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  (tangentialLift F p).comp (ambientPushforwardDifferential F Y p)

/-- The vector-valued second fundamental form with the second slot supplied by the field `Y`.

It is the normal part of the actual ambient derivative and is a continuous linear map in `X`.
No symmetry or bilinearity in a pointwise value `Y p` is claimed at this stage. -/
def secondFundamentalForm (F : C2Immersion n (M := M) I)
    (Y : ∀ p : M, TangentSpace I p) (p : M) :
    TangentSpace I p →L[ℝ] (AmbientN n) :=
  (normalComponent F p).comp (ambientPushforwardDifferential F Y p)

/-- Tangential projection of the ambient derivative is the pushforward of the extrinsic
tangential derivative. -/
theorem tangentComponent_ambientDirectionalDerivative
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p)
    (p : M) (X : TangentSpace I p) :
    tangentComponent F p (ambientDirectionalDerivative F Y p X) =
      ambientDifferential F p (extrinsicTangentDerivative F Y p X) := by
  symm
  exact ambientDifferential_tangentialLift F p
    (ambientPushforwardDifferential F Y p X)

/-- Normal projection of the ambient derivative is exactly the second fundamental form. -/
theorem normalComponent_ambientDirectionalDerivative
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p)
    (p : M) (X : TangentSpace I p) :
    normalComponent F p (ambientDirectionalDerivative F Y p X) =
      secondFundamentalForm F Y p X := by
  rfl

/-- Exact pointwise Gauss decomposition of the ambient derivative. -/
theorem gauss_decomposition
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p)
    (p : M) (X : TangentSpace I p) :
    ambientDirectionalDerivative F Y p X =
      ambientDifferential F p (extrinsicTangentDerivative F Y p X) +
        secondFundamentalForm F Y p X := by
  rw [← tangentComponent_ambientDirectionalDerivative F Y p X,
    ← normalComponent_ambientDirectionalDerivative F Y p X]
  exact (tangentComponent_add_normalComponent F p
    (ambientDirectionalDerivative F Y p X)).symm

/-- The second fundamental form is pointwise normal to the immersed tangent plane. -/
theorem secondFundamentalForm_mem_normal
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p)
    (p : M) (X : TangentSpace I p) :
    secondFundamentalForm F Y p X ∈ (tangentImage F p)ᗮ :=
  normalComponent_mem F p (ambientPushforwardDifferential F Y p X)

/-- The second fundamental form is orthogonal to every pushed-forward tangent vector. -/
theorem inner_ambientDifferential_secondFundamentalForm_eq_zero
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p)
    (p : M) (X Z : TangentSpace I p) :
    (inner ℝ (ambientDifferential F p Z) (secondFundamentalForm F Y p X) : ℝ) = 0 :=
  Submodule.inner_right_of_mem_orthogonal
    (LinearMap.mem_range_self (ambientDifferential F p).toLinearMap Z)
    (secondFundamentalForm_mem_normal F Y p X)

/-- The Gauss decomposition as an equality of continuous linear maps in `X`. -/
theorem ambientPushforwardDifferential_eq_gaussSum
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p) (p : M) :
    ambientPushforwardDifferential F Y p =
      (ambientDifferential F p).comp (extrinsicTangentDerivative F Y p) +
        secondFundamentalForm F Y p := by
  apply ContinuousLinearMap.ext
  intro X
  exact gauss_decomposition F Y p X

@[simp]
theorem extrinsicTangentDerivative_add
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p)
    (p : M) (X Z : TangentSpace I p) :
    extrinsicTangentDerivative F Y p (X + Z) =
      extrinsicTangentDerivative F Y p X + extrinsicTangentDerivative F Y p Z :=
  map_add _ _ _

@[simp]
theorem extrinsicTangentDerivative_smul
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p)
    (p : M) (a : ℝ) (X : TangentSpace I p) :
    extrinsicTangentDerivative F Y p (a • X) =
      a • extrinsicTangentDerivative F Y p X :=
  map_smul _ _ _

@[simp]
theorem secondFundamentalForm_add
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p)
    (p : M) (X Z : TangentSpace I p) :
    secondFundamentalForm F Y p (X + Z) =
      secondFundamentalForm F Y p X + secondFundamentalForm F Y p Z :=
  map_add _ _ _

@[simp]
theorem secondFundamentalForm_smul
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p)
    (p : M) (a : ℝ) (X : TangentSpace I p) :
    secondFundamentalForm F Y p (a • X) = a • secondFundamentalForm F Y p X :=
  map_smul _ _ _

end SteklovLean.HigherCodimensionImmersionGaussFormula

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionGaussFormula.hasMFDerivAt_ambientPushforward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionGaussFormula.hasMFDerivAt_ambientPushforward

/-- info: 'SteklovLean.HigherCodimensionImmersionGaussFormula.gauss_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionGaussFormula.gauss_decomposition

/-- info: 'SteklovLean.HigherCodimensionImmersionGaussFormula.secondFundamentalForm_mem_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionGaussFormula.secondFundamentalForm_mem_normal

/-- info: 'SteklovLean.HigherCodimensionImmersionGaussFormula.inner_ambientDifferential_secondFundamentalForm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionGaussFormula.inner_ambientDifferential_secondFundamentalForm_eq_zero

/-- info: 'SteklovLean.HigherCodimensionImmersionGaussFormula.ambientPushforwardDifferential_eq_gaussSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionGaussFormula.ambientPushforwardDifferential_eq_gaussSum

end AxiomCheck
