module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionImmersionInducedMetric
public import SteklovLean.Paper1Input

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Exterior free-boundary orientation for an actual immersion

This file strengthens the reduction behind Paper 1 field 14.  At an actual boundary point of a
genuine immersion, unit length, radiality, and the exterior orientation determine the ambient
image of the outward conormal.  Applying an actual ambient coordinate differential gives
`d_ν x_i = -x_i` pointwise.

The final carrier-facing theorem uses only a semantic realization of the abstract trace and
conormal operators on all represented fields.  It does not assume the coordinate conormal
identity, the field `fb`, or an equality with the desired endpoint.
-/

noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open Paper1Input

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- Pointwise geometric data for the exterior free-boundary orientation of an actual immersion.

`radial` is the free-boundary orthogonality statement after identifying the radial line, while
`exteriorOrientation` selects the negative radial direction.  Neither the ambient vector identity
nor any coordinate derivative identity is a field. -/
structure ExteriorFreeBoundaryPointData (F : C2Immersion n (M := M) I) (p : M) where
  outwardConormal : TangentSpace I p
  scale : ℝ
  position_unit : ‖F.toFun p‖ = 1
  ambientConormal_unit :
    ‖ambientDifferential F p outwardConormal‖ = 1
  radial :
    ambientDifferential F p outwardConormal = scale • F.toFun p
  exteriorOrientation : scale < 0

/-- Unit radial free-boundary geometry plus the exterior orientation determines the ambient
outward conormal exactly. -/
theorem ExteriorFreeBoundaryPointData.ambientDifferential_outwardConormal_eq_neg_position
    {F : C2Immersion n (M := M) I} {p : M}
    (G : ExteriorFreeBoundaryPointData F p) :
    ambientDifferential F p G.outwardConormal = -F.toFun p :=
  oriented_unit_collinear_eq_neg G.position_unit G.ambientConormal_unit G.radial
    G.exteriorOrientation

/-- The actual differential of every ambient coordinate satisfies the exterior free-boundary
identity at the geometric boundary point. -/
theorem ExteriorFreeBoundaryPointData.coordinateDifferential_eq_neg_coordinate
    {F : C2Immersion n (M := M) I} {p : M}
    (G : ExteriorFreeBoundaryPointData F p) (i : Fin n) :
    coordinateDifferential F i p G.outwardConormal =
      -F.immersionCoordinate i p := by
  rw [coordinateDifferential_eq]
  change ambientCoordinate i (ambientDifferential F p G.outwardConormal) =
    -F.immersionCoordinate i p
  rw [G.ambientDifferential_outwardConormal_eq_neg_position]
  rfl

variable {Boundary W2 W0 B32 B12 : Type*}
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]

/-- A semantic bridge from an actual exterior free-boundary immersion to the abstract Paper 1
carrier operators.

The two realization laws describe the supplied trace and conormal operators on every represented
field, not merely on the coordinate family.  The only coordinate-specific datum says that the
already harmonic carrier elements represent the actual ambient coordinate restrictions.
Thus no coordinate conormal equality, free-boundary sign, or endpoint-shaped premise is present.
-/
structure Paper1GeometricFBInput
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (Boundary W2 W0 B32 B12 : Type*)
    [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12] where
  immersion : C2Immersion n (M := M) I
  lap : W2 →L[ℝ] W0
  tr : W2 →L[ℝ] B32
  conormal : W2 →L[ℝ] B12
  j32 : B32 →L[ℝ] B12
  xco : Fin n → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))
  boundaryPoint : Boundary → M
  pointGeometry : ∀ b, ExteriorFreeBoundaryPointData immersion (boundaryPoint b)
  representative : W2 →ₗ[ℝ] (M → ℝ)
  representative_xco : ∀ i, representative (xco i : W2) = immersion.immersionCoordinate i
  boundaryReading : B12 →ₗ[ℝ] (Boundary → ℝ)
  boundaryReading_injective : Function.Injective boundaryReading
  trace_realization : ∀ u b,
    boundaryReading (j32 (tr u)) b = representative u (boundaryPoint b)
  conormal_realization : ∀ u b,
    boundaryReading (conormal u) b =
      mvfderiv I (representative u) (boundaryPoint b)
        (pointGeometry b).outwardConormal

/-- The genuine pointwise exterior free-boundary calculation implies the exact Paper 1 field-14
carrier identity. -/
theorem paper1_fb_of_geometric_immersion
    (P : Paper1GeometricFBInput (n := n) (M := M) I Boundary W2 W0 B32 B12) :
    ∀ i, P.conormal (P.xco i : W2) = -(P.j32 (P.tr (P.xco i : W2))) := by
  intro i
  apply P.boundaryReading_injective
  funext b
  calc
    P.boundaryReading (P.conormal (P.xco i : W2)) b =
        mvfderiv I (P.representative (P.xco i : W2))
          (P.boundaryPoint b) (P.pointGeometry b).outwardConormal :=
      P.conormal_realization (P.xco i : W2) b
    _ = coordinateDifferential P.immersion i
          (P.boundaryPoint b) (P.pointGeometry b).outwardConormal := by
      rw [P.representative_xco i]
      rfl
    _ = -P.immersion.immersionCoordinate i (P.boundaryPoint b) :=
      (P.pointGeometry b).coordinateDifferential_eq_neg_coordinate i
    _ = -P.boundaryReading (P.j32 (P.tr (P.xco i : W2))) b := by
      rw [P.trace_realization (P.xco i : W2) b, P.representative_xco i]
    _ = P.boundaryReading (-(P.j32 (P.tr (P.xco i : W2)))) b := by simp

/-- Direct Paper1-shaped consumer. -/
theorem paper1_geometric_fb_consumer
    (P : Paper1GeometricFBInput (n := n) (M := M) I Boundary W2 W0 B32 B12) :
    ∀ i, P.conormal (P.xco i : W2) = -(P.j32 (P.tr (P.xco i : W2))) :=
  paper1_fb_of_geometric_immersion P

end SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation.ExteriorFreeBoundaryPointData.coordinateDifferential_eq_neg_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation.ExteriorFreeBoundaryPointData.coordinateDifferential_eq_neg_coordinate

/-- info: 'SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation.paper1_fb_of_geometric_immersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation.paper1_fb_of_geometric_immersion

/-- info: 'SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation.paper1_geometric_fb_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation.paper1_geometric_fb_consumer

end AxiomCheck
