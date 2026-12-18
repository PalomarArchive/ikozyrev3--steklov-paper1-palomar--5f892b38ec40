module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Source-shaped exterior free-boundary orientation

This module removes the radiality and sign fields from the pointwise exterior free-boundary
reduction.  The free-boundary input is stated as orthogonality to the tangent space of the unit
sphere.  The exterior-side input is an actual inward curve whose immersed image remains in the
exterior domain, expressed as a one-sided local minimum of squared radius.  Differentiating this
minimum determines the sign.

Mathlib does not currently construct an outward unit conormal or an inward curve from a smooth
manifold-with-boundary chart.  Those are retained as the minimal geometric constructor seam.  The
ambient radial multiplier, its negativity, `dF(nu) = -F`, and all coordinate identities are
conclusions.
-/

open Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry

variable {n : ℕ}

open SteklovLean.HigherCodimensionImmersionCoordinates
open SteklovLean.HigherCodimensionImmersionInducedMetric
open SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- Source-shaped pointwise exterior free-boundary data.

`freeBoundary_orthogonal` is the usual orthogonal-intersection condition with the sphere, stated
without a radial multiplier.  `inwardCurve` is the only manifold-with-boundary constructor seam:
it starts at the boundary point, has immersed one-sided derivative opposite to the outward
conormal, and stays on the exterior side.  No sign or coordinate equation is a field. -/
structure IntrinsicExteriorFreeBoundaryPointData
    (F : C2Immersion n (M := M) I) (p : M) where
  outwardConormal : TangentSpace I p
  position_unit : ‖F.toFun p‖ = 1
  conormal_induced_unit :
    firstFundamentalForm F p outwardConormal outwardConormal = 1
  freeBoundary_orthogonal : ∀ w : (AmbientN n),
    (inner ℝ (F.toFun p) w : ℝ) = 0 →
      (inner ℝ (ambientDifferential F p outwardConormal) w : ℝ) = 0
  inwardCurve : ℝ → M
  inwardCurve_zero : inwardCurve 0 = p
  inwardCurve_ambient_hasDerivWithinAt :
    HasDerivWithinAt (F.toFun ∘ inwardCurve)
      (-ambientDifferential F p outwardConormal) (Ici 0) 0
  exterior_domain :
    IsLocalMinOn (fun t ↦ ‖F.toFun (inwardCurve t)‖ ^ 2) (Ici 0) 0

namespace IntrinsicExteriorFreeBoundaryPointData

variable {F : C2Immersion n (M := M) I} {p : M}
    (G : IntrinsicExteriorFreeBoundaryPointData F p)

/-- Intrinsic unit length in the induced metric gives unit ambient differential. -/
theorem ambientConormal_unit :
    ‖ambientDifferential F p G.outwardConormal‖ = 1 := by
  have hsquare : ‖ambientDifferential F p G.outwardConormal‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact G.conormal_induced_unit
  nlinarith [norm_nonneg (ambientDifferential F p G.outwardConormal)]

/-- Sphere orthogonality puts the immersed conormal in the radial line. -/
theorem ambientConormal_mem_radialSpan :
    ambientDifferential F p G.outwardConormal ∈ ℝ ∙ F.toFun p := by
  let K : Submodule ℝ (AmbientN n) := ℝ ∙ F.toFun p
  have hu : ambientDifferential F p G.outwardConormal ∈ Kᗮᗮ := by
    rw [Submodule.mem_orthogonal']
    intro w hw
    have hwp : (inner ℝ (F.toFun p) w : ℝ) = 0 := by
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    exact G.freeBoundary_orthogonal w hwp
  have hproj : K.HasOrthogonalProjection := inferInstance
  rw [K.orthogonal_orthogonal] at hu
  exact hu

/-- The radial multiplier obtained from the genuine sphere-orthogonality statement. -/
noncomputable def radialScale : ℝ :=
  Classical.choose (Submodule.mem_span_singleton.mp G.ambientConormal_mem_radialSpan)

/-- Radiality is derived, not accepted. -/
theorem ambientConormal_eq_scale_position :
    ambientDifferential F p G.outwardConormal = G.radialScale • F.toFun p := by
  exact (Classical.choose_spec
    (Submodule.mem_span_singleton.mp G.ambientConormal_mem_radialSpan)).symm

/-- The actual exterior-side inward curve makes the outward squared-radius derivative
nonpositive. -/
theorem inner_position_ambientConormal_nonpos :
    (inner ℝ (F.toFun p) (ambientDifferential F p G.outwardConormal) : ℝ) ≤ 0 := by
  have hcurve := G.inwardCurve_ambient_hasDerivWithinAt.norm_sq
  simp only [Function.comp_apply, G.inwardCurve_zero] at hcurve
  have hone : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Set.mem_Ici.mpr (Set.mem_Ioi.mp hx).le
  have hnonneg := G.exterior_domain.hasFDerivWithinAt_nonneg
    hcurve.hasFDerivWithinAt hone
  have hscalar : 0 ≤
      2 * inner ℝ (F.toFun p) (-(ambientDifferential F p G.outwardConormal)) := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hnonneg
  rw [inner_neg_right] at hscalar
  linarith

/-- The radial multiplier has the exterior sign.  The strictness is forced by unit length, not by
an extra transversality or sign hypothesis. -/
theorem radialScale_neg : G.radialScale < 0 := by
  have hle : G.radialScale ≤ 0 := by
    have h := G.inner_position_ambientConormal_nonpos
    rw [G.ambientConormal_eq_scale_position, real_inner_smul_right,
      real_inner_self_eq_norm_sq, G.position_unit] at h
    simpa using h
  have hne : G.radialScale ≠ 0 := by
    intro hz
    have hu := G.ambientConormal_unit
    rw [G.ambientConormal_eq_scale_position, hz, zero_smul, norm_zero] at hu
    norm_num at hu
  exact lt_of_le_of_ne hle hne

/-- The source-shaped geometry constructs the older radial/sign package without accepting either
of those endpoint-shaped fields. -/
noncomputable def toExteriorFreeBoundaryPointData :
    ExteriorFreeBoundaryPointData F p where
  outwardConormal := G.outwardConormal
  scale := G.radialScale
  position_unit := G.position_unit
  ambientConormal_unit := G.ambientConormal_unit
  radial := G.ambientConormal_eq_scale_position
  exteriorOrientation := G.radialScale_neg

/-- Exact exterior free-boundary conormal identity derived from sphere orthogonality and the
one-sided exterior-domain condition. -/
theorem ambientDifferential_outwardConormal_eq_neg_position :
    ambientDifferential F p G.outwardConormal = -F.toFun p :=
  G.toExteriorFreeBoundaryPointData.ambientDifferential_outwardConormal_eq_neg_position

/-- Every ambient coordinate consequently satisfies the exterior Steklov sign pointwise. -/
theorem coordinateDifferential_eq_neg_coordinate (i : Fin n) :
    coordinateDifferential F i p G.outwardConormal = -F.immersionCoordinate i p :=
  G.toExteriorFreeBoundaryPointData.coordinateDifferential_eq_neg_coordinate i

end IntrinsicExteriorFreeBoundaryPointData

end SteklovLean.HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry.IntrinsicExteriorFreeBoundaryPointData.ambientConormal_eq_scale_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry.IntrinsicExteriorFreeBoundaryPointData.ambientConormal_eq_scale_position

/-- info: 'SteklovLean.HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry.IntrinsicExteriorFreeBoundaryPointData.radialScale_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry.IntrinsicExteriorFreeBoundaryPointData.radialScale_neg

/-- info: 'SteklovLean.HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry.IntrinsicExteriorFreeBoundaryPointData.coordinateDifferential_eq_neg_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry.IntrinsicExteriorFreeBoundaryPointData.coordinateDifferential_eq_neg_coordinate

end AxiomCheck
