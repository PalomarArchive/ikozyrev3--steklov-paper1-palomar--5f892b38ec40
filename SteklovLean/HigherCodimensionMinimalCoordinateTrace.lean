module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HessianTrace
public import SteklovLean.HigherCodimensionImmersionGaussFormula

@[expose] public section

open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace SteklovLean.HigherCodimensionMinimalCoordinateTrace

variable {n : ℕ}

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Mean-curvature trace and ambient coordinate traces

This is the finite-dimensional algebraic endpoint of the identity
`Δ x_i = 2 ⟪e_i, H⟫`.  A vector-valued continuous bilinear form on a real two-dimensional
inner-product space is contracted in an orthonormal two-frame, and its mean-curvature vector is
defined with the convention `H = (1 / 2) traceII`.  Applying an ambient coordinate functional
commutes exactly with this contraction.  Thus `H = 0` kills all ambient scalar coordinate traces;
the converse follows because the standard ambient coordinates separate points.

The contraction uses the same `OrthonormalBasis (Fin 2)` convention as `HessianTrace`, and the
target is the actual `HigherCodimensionImmersionCoordinates.(AmbientN n)` used by `HigherCodimensionImmersionGaussFormula`.  No symmetry
is needed for these trace identities.  In particular, this module does not assert that the
field-dependent normal term currently named `HigherCodimensionImmersionGaussFormula.secondFundamentalForm` is
already tensorial in its second slot, nor does it identify any scalar trace with an intrinsic
Laplacian or with `Paper1AnalyticInput.lap`.
-/

open HigherCodimensionImmersionCoordinates

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- A continuous vector-valued bilinear form on the tangent plane. -/
abbrev VectorBilinearForm (n : ℕ) := T →L[ℝ] T →L[ℝ] (AmbientN n)

/-- A continuous scalar-valued bilinear form on the tangent plane. -/
abbrev ScalarBilinearForm := T →L[ℝ] T →L[ℝ] ℝ

/-- The `i`-th standard vector of the actual ambient Euclidean n-space. -/
def ambientStandardVector (i : Fin n) : (AmbientN n) := EuclideanSpace.single i 1

/-- Apply the `i`-th ambient coordinate functional to a vector-valued bilinear form. -/
def coordinateScalarForm (i : Fin n) (II : VectorBilinearForm n (T := T)) :
    ScalarBilinearForm (T := T) :=
  ((ContinuousLinearMap.compL ℝ T (AmbientN n) ℝ) (ambientCoordinate i)).comp II

@[simp]
theorem coordinateScalarForm_apply (i : Fin n) (II : VectorBilinearForm n (T := T))
    (X Y : T) :
    coordinateScalarForm i II X Y = ambientCoordinate i (II X Y) :=
  rfl

/-- Metric contraction of a vector-valued bilinear form in an orthonormal two-frame. -/
def traceII (b : OrthonormalBasis (Fin 2) ℝ T) (II : VectorBilinearForm n (T := T)) :
    (AmbientN n) :=
  ∑ a, II (b a) (b a)

/-- Metric contraction of a scalar-valued bilinear form in the same two-frame. -/
def scalarTrace (b : OrthonormalBasis (Fin 2) ℝ T)
    (h : ScalarBilinearForm (T := T)) : ℝ :=
  ∑ a, h (b a) (b a)

/-- Applying a coordinate functional commutes with the metric contraction. -/
theorem scalarTrace_coordinateScalarForm_eq_coordinate_traceII
    (b : OrthonormalBasis (Fin 2) ℝ T) (II : VectorBilinearForm n (T := T)) (i : Fin n) :
    scalarTrace b (coordinateScalarForm i II) = ambientCoordinate i (traceII b II) := by
  simp [scalarTrace, traceII, coordinateScalarForm]

/-- The ambient coordinate functional is inner product with the corresponding standard vector. -/
theorem ambientCoordinate_eq_inner_standardVector (i : Fin n) (v : (AmbientN n)) :
    ambientCoordinate i v = (inner ℝ (ambientStandardVector i) v : ℝ) := by
  simp [ambientStandardVector, EuclideanSpace.inner_single_left]

/-- Coordinate contraction is exactly the standard-vector component of `traceII`. -/
theorem scalarTrace_coordinateScalarForm_eq_inner_traceII
    (b : OrthonormalBasis (Fin 2) ℝ T) (II : VectorBilinearForm n (T := T)) (i : Fin n) :
    scalarTrace b (coordinateScalarForm i II) =
      (inner ℝ (ambientStandardVector i) (traceII b II) : ℝ) := by
  rw [scalarTrace_coordinateScalarForm_eq_coordinate_traceII,
    ambientCoordinate_eq_inner_standardVector]

/-- Mean-curvature convention for a two-dimensional tangent plane: `H = (1 / 2) traceII`. -/
def meanCurvature (b : OrthonormalBasis (Fin 2) ℝ T) (II : VectorBilinearForm n (T := T)) :
    (AmbientN n) :=
  (1 / 2 : ℝ) • traceII b II

/-- Exact normalization, including the factor two: `2 H = traceII`. -/
theorem two_smul_meanCurvature (b : OrthonormalBasis (Fin 2) ℝ T)
    (II : VectorBilinearForm n (T := T)) :
    (2 : ℝ) • meanCurvature b II = traceII b II := by
  simp [meanCurvature, smul_smul]

/-- The scalar trace of the `i`-th coordinate form is `2 ⟪e_i, H⟫`. -/
theorem scalarTrace_coordinateScalarForm_eq_two_inner_meanCurvature
    (b : OrthonormalBasis (Fin 2) ℝ T) (II : VectorBilinearForm n (T := T)) (i : Fin n) :
    scalarTrace b (coordinateScalarForm i II) =
      2 * (inner ℝ (ambientStandardVector i) (meanCurvature b II) : ℝ) := by
  rw [scalarTrace_coordinateScalarForm_eq_inner_traceII]
  rw [← two_smul_meanCurvature]
  rw [real_inner_smul_right]

/-- Minimality kills each scalar ambient-coordinate trace. -/
theorem scalarTrace_coordinateScalarForm_eq_zero_of_meanCurvature_eq_zero
    (b : OrthonormalBasis (Fin 2) ℝ T) (II : VectorBilinearForm n (T := T))
    (hminimal : meanCurvature b II = 0) (i : Fin n) :
    scalarTrace b (coordinateScalarForm i II) = 0 := by
  rw [scalarTrace_coordinateScalarForm_eq_two_inner_meanCurvature, hminimal]
  simp

/-- Minimality kills all ambient scalar coordinate traces simultaneously. -/
theorem all_scalarCoordinateTraces_eq_zero_of_meanCurvature_eq_zero
    (b : OrthonormalBasis (Fin 2) ℝ T) (II : VectorBilinearForm n (T := T))
    (hminimal : meanCurvature b II = 0) :
    ∀ i : Fin n, scalarTrace b (coordinateScalarForm i II) = 0 :=
  fun i ↦ scalarTrace_coordinateScalarForm_eq_zero_of_meanCurvature_eq_zero
    b II hminimal i

/-- Conversely, the vanishing ambient coordinate traces force `H = 0`. -/
theorem meanCurvature_eq_zero_of_all_scalarCoordinateTraces_eq_zero
    (b : OrthonormalBasis (Fin 2) ℝ T) (II : VectorBilinearForm n (T := T))
    (hcoord : ∀ i : Fin n, scalarTrace b (coordinateScalarForm i II) = 0) :
    meanCurvature b II = 0 := by
  have htraceCoord : ∀ i : Fin n, ambientCoordinate i (traceII b II) = 0 := by
    intro i
    rw [← scalarTrace_coordinateScalarForm_eq_coordinate_traceII]
    exact hcoord i
  have htrace : traceII b II = 0 := by
    ext i
    exact htraceCoord i
  simp [meanCurvature, htrace]

/-- Minimality is equivalent to vanishing of all ambient scalar coordinate traces. -/
theorem meanCurvature_eq_zero_iff_all_scalarCoordinateTraces_eq_zero
    (b : OrthonormalBasis (Fin 2) ℝ T) (II : VectorBilinearForm n (T := T)) :
    meanCurvature b II = 0 ↔
      ∀ i : Fin n, scalarTrace b (coordinateScalarForm i II) = 0 := by
  constructor
  · exact all_scalarCoordinateTraces_eq_zero_of_meanCurvature_eq_zero b II
  · exact meanCurvature_eq_zero_of_all_scalarCoordinateTraces_eq_zero b II

end SteklovLean.HigherCodimensionMinimalCoordinateTrace

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionMinimalCoordinateTrace.scalarTrace_coordinateScalarForm_eq_inner_traceII' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionMinimalCoordinateTrace.scalarTrace_coordinateScalarForm_eq_inner_traceII

/-- info: 'SteklovLean.HigherCodimensionMinimalCoordinateTrace.two_smul_meanCurvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionMinimalCoordinateTrace.two_smul_meanCurvature

/-- info: 'SteklovLean.HigherCodimensionMinimalCoordinateTrace.scalarTrace_coordinateScalarForm_eq_two_inner_meanCurvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionMinimalCoordinateTrace.scalarTrace_coordinateScalarForm_eq_two_inner_meanCurvature

/-- info: 'SteklovLean.HigherCodimensionMinimalCoordinateTrace.all_scalarCoordinateTraces_eq_zero_of_meanCurvature_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionMinimalCoordinateTrace.all_scalarCoordinateTraces_eq_zero_of_meanCurvature_eq_zero

/-- info: 'SteklovLean.HigherCodimensionMinimalCoordinateTrace.meanCurvature_eq_zero_of_all_scalarCoordinateTraces_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionMinimalCoordinateTrace.meanCurvature_eq_zero_of_all_scalarCoordinateTraces_eq_zero

/-- info: 'SteklovLean.HigherCodimensionMinimalCoordinateTrace.meanCurvature_eq_zero_iff_all_scalarCoordinateTraces_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionMinimalCoordinateTrace.meanCurvature_eq_zero_iff_all_scalarCoordinateTraces_eq_zero

end AxiomCheck
