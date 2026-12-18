module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.ImmersionCoordinates
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

/-!
# The first fundamental form in ambient coordinates

For a genuine C² immersion into Euclidean three-space, this file packages its vector-valued
manifold differential and proves the coordinate formula for the pullback Euclidean inner product.
It is deliberately a first-order layer: it neither assumes nor proves minimality, coordinate
harmonicity, a Gauss formula, or an identification with a Laplace--Beltrami operator.
-/

noncomputable section

open Manifold
open scoped BigOperators ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.ImmersionInducedMetric

open SteklovLean.ImmersionCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The differential of the immersion, canonically valued in ambient Euclidean space rather than
in a tangent space at the image point. -/
def ambientDifferential (F : C2Immersion (M := M) I) (p : M) :
    TangentSpace I p →L[ℝ] Ambient3 :=
  mvfderiv I F.toFun p

/-- The real-valued differential of one ambient coordinate of the immersion. -/
def coordinateDifferential (F : C2Immersion (M := M) I) (i : Fin 3) (p : M) :
    TangentSpace I p →L[ℝ] ℝ :=
  mvfderiv I (C2Immersion.immersionCoordinate F i) p

/-- Coordinate differentiation commutes with projection from ambient Euclidean space. -/
theorem coordinateDifferential_eq (F : C2Immersion (M := M) I) (i : Fin 3) (p : M) :
    coordinateDifferential F i p =
      (ambientCoordinate i).comp (ambientDifferential F p) := by
  unfold coordinateDifferential ambientDifferential mvfderiv
  rw [C2Immersion.mfderiv_immersionCoordinate]
  rfl

/-- The pullback of the Euclidean inner product by the differential of the immersion.  This is the
pointwise first fundamental form; positive-definiteness is intentionally not claimed here. -/
def firstFundamentalForm (F : C2Immersion (M := M) I) (p : M)
    (v w : TangentSpace I p) : ℝ :=
  (inner ℝ (ambientDifferential F p v) (ambientDifferential F p w) : ℝ)

/-- The induced first fundamental form is the sum of products of the three scalar coordinate
differentials. -/
theorem firstFundamentalForm_eq_sum_coordinates
    (F : C2Immersion (M := M) I) (p : M) (v w : TangentSpace I p) :
    firstFundamentalForm F p v w =
      ∑ i : Fin 3, coordinateDifferential F i p v * coordinateDifferential F i p w := by
  rw [firstFundamentalForm, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinateDifferential_eq]
  simp [mul_comm]

end SteklovLean.ImmersionInducedMetric

section AxiomCheck

/-- info: 'SteklovLean.ImmersionInducedMetric.coordinateDifferential_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionInducedMetric.coordinateDifferential_eq

/-- info: 'SteklovLean.ImmersionInducedMetric.firstFundamentalForm_eq_sum_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionInducedMetric.firstFundamentalForm_eq_sum_coordinates

end AxiomCheck
