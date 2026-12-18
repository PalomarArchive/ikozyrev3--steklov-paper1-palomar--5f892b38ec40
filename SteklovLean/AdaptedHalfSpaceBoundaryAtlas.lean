module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HalfSpaceBoundaryChartGeometry
public import SteklovLean.ImmersionNormalProjection
public import SteklovLean.ImmersionGaussTensoriality

@[expose] public section

/-!
# An adapted conormal from an arbitrary manifold boundary chart

This file removes the Fermi-chart assumption from the half-space reduction.  Starting with an
ordinary centred extended chart, it projects the inward coordinate direction off the immersed
boundary tangent space.  The resulting direction is inward, orthogonal to the boundary for the
induced metric, and is normalized to construct the intrinsic outward unit conormal.

Mathlib exposes the extended chart and its within-derivative.  The dependent tangent-space
transport is not a definitional equality, but `mfderivWithin_range_extChartAt_symm` together with
an explicit basepoint rewrite closes that API seam.  The canonical constructor below builds
`CenteredBoundaryAtlasCompatibility` from the actual chart, and the source-facing
`ExteriorFreeBoundaryExtChartData` therefore carries no derivative-compatibility contract.
No radiality, sign, equation `dF(ν) = -F`, or coordinate identity is a field.
-/

open Manifold Set Filter
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.AdaptedHalfSpaceBoundaryAtlas

open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionDifferentialInjective
open SteklovLean.HalfSpaceBoundaryChartGeometry
open SteklovLean.IntrinsicExteriorFreeBoundaryGeometry

variable {n : ℕ} [NeZero n]

/-- The coordinate boundary hyperplane, as a real submodule. -/
def boundaryTangentSubmodule : Submodule ℝ (HalfSpaceAmbient n) where
  carrier := {v | IsBoundaryTangent v}
  zero_mem' := by simp [IsBoundaryTangent]
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq, IsBoundaryTangent, PiLp.add_apply] at hu hv ⊢
    rw [hu, hv, add_zero]
  smul_mem' := by
    intro c v hv
    simp only [Set.mem_ofPred_eq, IsBoundaryTangent, PiLp.smul_apply, smul_eq_mul] at hv ⊢
    rw [hv, mul_zero]

@[simp]
theorem mem_boundaryTangentSubmodule_iff (v : HalfSpaceAmbient n) :
    v ∈ boundaryTangentSubmodule (n := n) ↔ IsBoundaryTangent v := Iff.rfl

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- The ordinary extended chart, translated so that the boundary point has coordinate zero. -/
noncomputable def centeredExtChartInv (p : M) (y : HalfSpaceAmbient n) : M :=
  (extChartAt (𝓡∂ n) p).symm (extChartAt (𝓡∂ n) p p + y)

@[simp]
theorem centeredExtChartInv_zero (p : M) :
    centeredExtChartInv (n := n) p 0 = p := by
  rw [centeredExtChartInv, add_zero]
  exact (extChartAt (𝓡∂ n) p).left_inv (mem_extChartAt_source p)

/-- The exact residual in Mathlib's current manifold-with-boundary API.  It packages the
dependent tangent lift of centred extended-chart coordinates, its injectivity, and the within
chain rule for the actual immersion. -/
structure CenteredBoundaryAtlasCompatibility
    (F : C2Immersion (M := M) (𝓡∂ n)) (p : M) where
  tangentLift : HalfSpaceAmbient n →L[ℝ] TangentSpace (𝓡∂ n) p
  tangentLift_injective : Function.Injective tangentLift
  chartDerivative : HalfSpaceAmbient n →L[ℝ] Ambient3
  chartDerivative_eq : ∀ v,
    chartDerivative v = ambientDifferential F p (tangentLift v)
  chart_hasFDerivWithinAt :
    HasFDerivWithinAt (F.toFun ∘ centeredExtChartInv (n := n) p)
      chartDerivative sourceHalfSpace 0

section CanonicalExtChartCompatibility

variable [IsManifold (𝓡∂ n) 1 M]

omit [IsManifold (𝓡∂ n) 1 M] in
/-- At a boundary point, the first coordinate of the extended-chart centre is zero. -/
theorem extChartAt_self_apply_zero_eq_zero (p : M)
    (hp : (𝓡∂ n).IsBoundaryPoint p) :
    extChartAt (𝓡∂ n) p p 0 = 0 := by
  unfold ModelWithCorners.IsBoundaryPoint at hp
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hp
  exact hp.symm

omit [IsManifold (𝓡∂ n) 1 M] in
/-- Translation by a boundary chart centre sends the standard source half-space into the model
half-space. -/
theorem centeredExtChart_shift_mapsTo (p : M)
    (hp : (𝓡∂ n).IsBoundaryPoint p) :
    MapsTo (fun y : HalfSpaceAmbient n ↦ extChartAt (𝓡∂ n) p p + y)
      sourceHalfSpace (range (𝓡∂ n)) := by
  intro y hy
  rw [range_modelWithCornersEuclideanHalfSpace, Set.mem_ofPred_eq]
  rw [sourceHalfSpace, Set.mem_ofPred_eq] at hy
  rw [PiLp.add_apply, extChartAt_self_apply_zero_eq_zero p hp, zero_add]
  exact hy

/-- The centred inverse extended chart has identity one-sided derivative at a boundary point.
The proof uses Mathlib's actual `mfderivWithin_range_extChartAt_symm` theorem; the `using!`
conversion only transports the phantom tangent-space basepoint and the equivalent Euclidean
model instances. -/
theorem centeredExtChartInv_hasMFDerivWithinAt_id
    (p : M) (hp : (𝓡∂ n).IsBoundaryPoint p) :
    HasMFDerivWithinAt 𝓘(ℝ, HalfSpaceAmbient n) (𝓡∂ n)
      (centeredExtChartInv (n := n) p) sourceHalfSpace 0
      (ContinuousLinearMap.id ℝ (HalfSpaceAmbient n)) := by
  let c : HalfSpaceAmbient n := extChartAt (𝓡∂ n) p p
  let shift : HalfSpaceAmbient n → HalfSpaceAmbient n := fun y ↦ c + y
  have hshiftF : HasFDerivWithinAt shift
      (ContinuousLinearMap.id ℝ (HalfSpaceAmbient n)) sourceHalfSpace 0 := by
    simpa [shift, c] using
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : HalfSpaceAmbient n)).const_add c).hasFDerivWithinAt
  have hshift := hshiftF.hasMFDerivWithinAt
  have hinv : HasMFDerivWithinAt 𝓘(ℝ, HalfSpaceAmbient n) (𝓡∂ n)
      (extChartAt (𝓡∂ n) p).symm (range (𝓡∂ n)) c
      (ContinuousLinearMap.id ℝ _) := by
    have hd := (mdifferentiableWithinAt_extChartAt_symm
      (I := 𝓡∂ n) (x := p) (mem_extChartAt_target p)).hasMFDerivWithinAt
    rw [mfderivWithin_range_extChartAt_symm] at hd
    simpa [c] using hd
  have hmaps : sourceHalfSpace ⊆ shift ⁻¹' range (𝓡∂ n) := by
    intro y hy
    exact centeredExtChart_shift_mapsTo p hp hy
  have hinv0 : HasMFDerivWithinAt 𝓘(ℝ, HalfSpaceAmbient n) (𝓡∂ n)
      (extChartAt (𝓡∂ n) p).symm (range (𝓡∂ n)) (shift 0)
      (ContinuousLinearMap.id ℝ _) := by
    rw [show shift 0 = c by simp [shift]]
    exact hinv
  have hcomp := HasMFDerivWithinAt.comp 0 hinv0 hshift hmaps
  simpa [centeredExtChartInv, shift, c] using! hcomp

/-- The derivative of the actual immersion in the centred extended chart is its intrinsic
ambient differential. -/
theorem immersion_centeredExtChartInv_hasFDerivWithinAt
    (F : C2Immersion (M := M) (𝓡∂ n)) (p : M)
    (hp : (𝓡∂ n).IsBoundaryPoint p) :
    HasFDerivWithinAt (F.toFun ∘ centeredExtChartInv (n := n) p)
      (ambientDifferential F p) sourceHalfSpace 0 := by
  have hinv := centeredExtChartInv_hasMFDerivWithinAt_id p hp
  have hF : HasMFDerivAt (𝓡∂ n) 𝓘(ℝ, Ambient3) F.toFun p
      (mfderiv (𝓡∂ n) 𝓘(ℝ, Ambient3) F.toFun p) :=
    (F.contMDiff_two.mdifferentiableAt (by norm_num)).hasMFDerivAt
  have hF0 : HasMFDerivAt (𝓡∂ n) 𝓘(ℝ, Ambient3) F.toFun
      (centeredExtChartInv (n := n) p 0)
      (mfderiv (𝓡∂ n) 𝓘(ℝ, Ambient3) F.toFun p) := by
    rw [centeredExtChartInv_zero]
    exact hF
  have hmaps : sourceHalfSpace ⊆
      (centeredExtChartInv (n := n) p) ⁻¹' (Set.univ : Set M) := by
    intro y hy
    trivial
  have hcomp := HasMFDerivWithinAt.comp 0 hF0.hasMFDerivWithinAt hinv hmaps
  simpa [ambientDifferential] using! hcomp.hasFDerivWithinAt

/-- Canonical compatibility datum constructed entirely from the actual extended chart and
immersion differential. -/
noncomputable def canonicalCenteredBoundaryAtlasCompatibility
    (F : C2Immersion (M := M) (𝓡∂ n)) (p : M)
    (hp : (𝓡∂ n).IsBoundaryPoint p) :
    CenteredBoundaryAtlasCompatibility F p where
  tangentLift := ContinuousLinearMap.id ℝ (HalfSpaceAmbient n)
  tangentLift_injective := Function.injective_id
  chartDerivative := ambientDifferential F p
  chartDerivative_eq := fun _ ↦ rfl
  chart_hasFDerivWithinAt := immersion_centeredExtChartInv_hasFDerivWithinAt F p hp

end CanonicalExtChartCompatibility

namespace CenteredBoundaryAtlasCompatibility

variable {F : C2Immersion (M := M) (𝓡∂ n)} {p : M}
    (A : CenteredBoundaryAtlasCompatibility F p)

theorem chartDerivative_injective : Function.Injective A.chartDerivative := by
  intro u v huv
  apply A.tangentLift_injective
  apply ambientDifferential_injective F p
  rw [← A.chartDerivative_eq u, ← A.chartDerivative_eq v]
  exact huv

end CenteredBoundaryAtlasCompatibility

/-- Genuine exterior free-boundary geometry in an arbitrary half-space chart.  The boundary
tangent image lies in the sphere tangent space, while `position_mem_chartRange` is the standard
orthogonal-intersection statement that the sphere radial vector lies in the surface tangent
plane.  The exterior condition is a one-sided local radius minimum. -/
structure ExteriorFreeBoundaryAtlasData
    (F : C2Immersion (M := M) (𝓡∂ n)) (p : M) where
  boundaryPoint : (𝓡∂ n).IsBoundaryPoint p
  atlas : CenteredBoundaryAtlasCompatibility F p
  position_unit : ‖F.toFun p‖ = 1
  boundary_tangent_sphere : ∀ v : HalfSpaceAmbient n,
    IsBoundaryTangent v →
      (inner ℝ (F.toFun p) (atlas.chartDerivative v) : ℝ) = 0
  position_mem_chartRange :
    F.toFun p ∈ LinearMap.range atlas.chartDerivative.toLinearMap
  exterior_halfspace :
    IsLocalMinOn (fun y ↦ ‖F.toFun (centeredExtChartInv (n := n) p y)‖ ^ 2)
      sourceHalfSpace 0

section ExtChartGeometry

variable [IsManifold (𝓡∂ n) 1 M]

/-- Exterior free-boundary inputs stated directly for the actual extended chart.  Unlike
`ExteriorFreeBoundaryAtlasData`, this source structure has no atlas-compatibility field: that
datum is constructed canonically from Mathlib's `extChartAt` derivative. -/
structure ExteriorFreeBoundaryExtChartData
    (F : C2Immersion (M := M) (𝓡∂ n)) (p : M) where
  boundaryPoint : (𝓡∂ n).IsBoundaryPoint p
  position_unit : ‖F.toFun p‖ = 1
  boundary_tangent_sphere : ∀ v : HalfSpaceAmbient n,
    IsBoundaryTangent v →
      (inner ℝ (F.toFun p) (ambientDifferential F p v) : ℝ) = 0
  position_mem_chartRange :
    F.toFun p ∈ LinearMap.range (ambientDifferential F p).toLinearMap
  exterior_halfspace :
    IsLocalMinOn (fun y ↦ ‖F.toFun (centeredExtChartInv (n := n) p y)‖ ^ 2)
      sourceHalfSpace 0

namespace ExteriorFreeBoundaryExtChartData

variable {F : C2Immersion (M := M) (𝓡∂ n)} {p : M}
    (G : ExteriorFreeBoundaryExtChartData F p)

/-- The actual extended chart supplies the complete adapted-atlas datum; no tangent lift,
chart derivative, injectivity, or within-chain-rule premise is required. -/
noncomputable def toExteriorFreeBoundaryAtlasData :
    ExteriorFreeBoundaryAtlasData F p where
  boundaryPoint := G.boundaryPoint
  atlas := canonicalCenteredBoundaryAtlasCompatibility F p G.boundaryPoint
  position_unit := G.position_unit
  boundary_tangent_sphere := G.boundary_tangent_sphere
  position_mem_chartRange := G.position_mem_chartRange
  exterior_halfspace := G.exterior_halfspace

end ExteriorFreeBoundaryExtChartData

end ExtChartGeometry

namespace ExteriorFreeBoundaryAtlasData

variable {F : C2Immersion (M := M) (𝓡∂ n)} {p : M}
    (G : ExteriorFreeBoundaryAtlasData F p)

/-- Ambient image of the chart boundary tangent hyperplane. -/
def boundaryAmbientSubmodule : Submodule ℝ Ambient3 :=
  (boundaryTangentSubmodule (n := n)).map G.atlas.chartDerivative.toLinearMap

/-- The Euclidean tangential projection of the naive inward chart direction. -/
noncomputable def inwardTangentialProjection : Ambient3 :=
  G.boundaryAmbientSubmodule.starProjection
    (G.atlas.chartDerivative (inwardAxis (n := n)))

theorem inwardTangentialProjection_mem :
    G.inwardTangentialProjection ∈ G.boundaryAmbientSubmodule :=
  Submodule.starProjection_apply_mem _ _

theorem exists_tangentialCorrection :
    ∃ v : HalfSpaceAmbient n,
      IsBoundaryTangent v ∧
        G.atlas.chartDerivative v = G.inwardTangentialProjection := by
  rcases G.inwardTangentialProjection_mem with ⟨v, hv, hAv⟩
  exact ⟨v, hv, hAv⟩

/-- Coordinate correction whose immersed image is the boundary-tangential projection. -/
noncomputable def tangentialCorrection : HalfSpaceAmbient n :=
  Classical.choose G.exists_tangentialCorrection

theorem tangentialCorrection_boundary :
    IsBoundaryTangent G.tangentialCorrection :=
  (Classical.choose_spec G.exists_tangentialCorrection).1

theorem chartDerivative_tangentialCorrection :
    G.atlas.chartDerivative G.tangentialCorrection = G.inwardTangentialProjection :=
  (Classical.choose_spec G.exists_tangentialCorrection).2

/-- The inward chart direction after removing its induced-metric boundary-tangent component. -/
noncomputable def adaptedInwardCoordinate : HalfSpaceAmbient n :=
  inwardAxis (n := n) - G.tangentialCorrection

@[simp]
theorem adaptedInwardCoordinate_apply_zero : G.adaptedInwardCoordinate 0 = 1 := by
  rw [adaptedInwardCoordinate, PiLp.sub_apply, inwardAxis_apply_zero,
    G.tangentialCorrection_boundary]
  norm_num

theorem chartDerivative_adaptedInwardCoordinate :
    G.atlas.chartDerivative G.adaptedInwardCoordinate =
      G.atlas.chartDerivative (inwardAxis (n := n)) - G.inwardTangentialProjection := by
  rw [adaptedInwardCoordinate, map_sub, G.chartDerivative_tangentialCorrection]

theorem chartDerivative_adaptedInwardCoordinate_boundary_orthogonal
    (v : HalfSpaceAmbient n) (hv : IsBoundaryTangent v) :
    (inner ℝ (G.atlas.chartDerivative G.adaptedInwardCoordinate)
      (G.atlas.chartDerivative v) : ℝ) = 0 := by
  rw [G.chartDerivative_adaptedInwardCoordinate]
  apply Submodule.starProjection_inner_eq_zero
  exact ⟨v, hv, rfl⟩

theorem chartDerivative_adaptedInwardCoordinate_ne_zero :
    G.atlas.chartDerivative G.adaptedInwardCoordinate ≠ 0 := by
  intro hzero
  have hcoord : G.adaptedInwardCoordinate = 0 :=
    G.atlas.chartDerivative_injective (by simpa using hzero)
  have hbad : (1 : ℝ) = 0 := by
    simpa using congrArg (fun v : HalfSpaceAmbient n ↦ v 0) hcoord
  norm_num at hbad

/-- Induced length of the projected inward direction. -/
noncomputable def adaptedInwardNorm : ℝ :=
  ‖G.atlas.chartDerivative G.adaptedInwardCoordinate‖

theorem adaptedInwardNorm_pos : 0 < G.adaptedInwardNorm := by
  rw [adaptedInwardNorm, norm_pos_iff]
  exact G.chartDerivative_adaptedInwardCoordinate_ne_zero

/-- Unit-speed inward coordinate velocity. -/
noncomputable def inwardVelocity : HalfSpaceAmbient n :=
  G.adaptedInwardNorm⁻¹ • G.adaptedInwardCoordinate

@[simp]
theorem inwardVelocity_apply_zero : G.inwardVelocity 0 = G.adaptedInwardNorm⁻¹ := by
  simp [inwardVelocity]

/-- Intrinsic outward unit conormal: the negative of the lifted inward velocity. -/
noncomputable def outwardConormal : TangentSpace (𝓡∂ n) p :=
  -G.atlas.tangentLift G.inwardVelocity

theorem ambientDifferential_outwardConormal :
    ambientDifferential F p G.outwardConormal =
      -(G.adaptedInwardNorm⁻¹ •
        G.atlas.chartDerivative G.adaptedInwardCoordinate) := by
  simp only [outwardConormal, inwardVelocity, map_neg, map_smul]
  rw [← G.atlas.chartDerivative_eq G.adaptedInwardCoordinate]

theorem outwardConormal_induced_unit :
    firstFundamentalForm F p G.outwardConormal G.outwardConormal = 1 := by
  rw [firstFundamentalForm, real_inner_self_eq_norm_sq,
    G.ambientDifferential_outwardConormal, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos G.adaptedInwardNorm_pos,
    adaptedInwardNorm]
  field_simp [G.chartDerivative_adaptedInwardCoordinate_ne_zero]

theorem outwardConormal_boundary_orthogonal
    (v : HalfSpaceAmbient n) (hv : IsBoundaryTangent v) :
    firstFundamentalForm F p G.outwardConormal (G.atlas.tangentLift v) = 0 := by
  rw [firstFundamentalForm, G.ambientDifferential_outwardConormal,
    ← G.atlas.chartDerivative_eq v]
  rw [inner_neg_left, inner_smul_left,
    G.chartDerivative_adaptedInwardCoordinate_boundary_orthogonal v hv]
  simp

/-- A chart coordinate whose immersed image is the ambient position vector. -/
noncomputable def positionCoordinate : HalfSpaceAmbient n :=
  Classical.choose G.position_mem_chartRange

theorem chartDerivative_positionCoordinate :
    G.atlas.chartDerivative G.positionCoordinate = F.toFun p :=
  Classical.choose_spec G.position_mem_chartRange

theorem positionCoordinate_apply_zero_ne : G.positionCoordinate 0 ≠ 0 := by
  intro hzero
  have htangent : IsBoundaryTangent G.positionCoordinate := hzero
  have horth := G.boundary_tangent_sphere G.positionCoordinate htangent
  rw [G.chartDerivative_positionCoordinate, real_inner_self_eq_norm_sq,
    G.position_unit] at horth
  norm_num at horth

/-- The position coordinate rescaled to have inward coordinate one. -/
noncomputable def radialInwardCoordinate : HalfSpaceAmbient n :=
  (G.positionCoordinate 0)⁻¹ • G.positionCoordinate

@[simp]
theorem radialInwardCoordinate_apply_zero : G.radialInwardCoordinate 0 = 1 := by
  rw [radialInwardCoordinate, PiLp.smul_apply, smul_eq_mul,
    inv_mul_cancel₀ G.positionCoordinate_apply_zero_ne]

theorem chartDerivative_radialInwardCoordinate :
    G.atlas.chartDerivative G.radialInwardCoordinate =
      (G.positionCoordinate 0)⁻¹ • F.toFun p := by
  rw [radialInwardCoordinate, map_smul, G.chartDerivative_positionCoordinate]

theorem chartDerivative_adaptedInwardCoordinate_orthogonal_to_boundary
    (w : Ambient3) (hw : w ∈ G.boundaryAmbientSubmodule) :
    (inner ℝ (G.atlas.chartDerivative G.adaptedInwardCoordinate) w : ℝ) = 0 := by
  rcases hw with ⟨v, hv, rfl⟩
  exact G.chartDerivative_adaptedInwardCoordinate_boundary_orthogonal v hv

theorem position_orthogonal_to_boundary
    (w : Ambient3) (hw : w ∈ G.boundaryAmbientSubmodule) :
    (inner ℝ (F.toFun p) w : ℝ) = 0 := by
  rcases hw with ⟨v, hv, rfl⟩
  exact G.boundary_tangent_sphere v hv

theorem adapted_sub_radial_mem_boundary :
    G.atlas.chartDerivative
        (G.adaptedInwardCoordinate - G.radialInwardCoordinate) ∈
      G.boundaryAmbientSubmodule := by
  refine ⟨G.adaptedInwardCoordinate - G.radialInwardCoordinate, ?_, rfl⟩
  show (G.adaptedInwardCoordinate - G.radialInwardCoordinate) 0 = 0
  rw [PiLp.sub_apply, G.adaptedInwardCoordinate_apply_zero,
    G.radialInwardCoordinate_apply_zero, sub_self]

/-- Orthogonal projection makes the adapted direction equal to the rescaled radial coordinate.
This is the free-boundary radiality conclusion, not an input field. -/
theorem chartDerivative_adaptedInwardCoordinate_eq_radial :
    G.atlas.chartDerivative G.adaptedInwardCoordinate =
      (G.positionCoordinate 0)⁻¹ • F.toFun p := by
  let d : Ambient3 := G.atlas.chartDerivative
    (G.adaptedInwardCoordinate - G.radialInwardCoordinate)
  have hdmem : d ∈ G.boundaryAmbientSubmodule :=
    G.adapted_sub_radial_mem_boundary
  have hadapt :
      (inner ℝ (G.atlas.chartDerivative G.adaptedInwardCoordinate) d : ℝ) = 0 :=
    G.chartDerivative_adaptedInwardCoordinate_orthogonal_to_boundary d hdmem
  have hposition : (inner ℝ (F.toFun p) d : ℝ) = 0 :=
    G.position_orthogonal_to_boundary d hdmem
  have hradial :
      (inner ℝ (G.atlas.chartDerivative G.radialInwardCoordinate) d : ℝ) = 0 := by
    rw [G.chartDerivative_radialInwardCoordinate, inner_smul_left, hposition, mul_zero]
  have hdinner : (inner ℝ d d : ℝ) = 0 := by
    calc
      (inner ℝ d d : ℝ) = inner ℝ
          (G.atlas.chartDerivative G.adaptedInwardCoordinate -
            G.atlas.chartDerivative G.radialInwardCoordinate) d := by simp [d]
      _ = inner ℝ (G.atlas.chartDerivative G.adaptedInwardCoordinate) d -
          inner ℝ (G.atlas.chartDerivative G.radialInwardCoordinate) d := by
            rw [inner_sub_left]
      _ = 0 := by rw [hadapt, hradial, sub_self]
  have hd : d = 0 := by
    rw [real_inner_self_eq_norm_sq] at hdinner
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hdinner)
  have hcoords :
      G.atlas.chartDerivative G.adaptedInwardCoordinate =
        G.atlas.chartDerivative G.radialInwardCoordinate := by
    apply sub_eq_zero.mp
    simpa [d, map_sub] using hd
  rw [hcoords, G.chartDerivative_radialInwardCoordinate]

/-- The constructed outward conormal satisfies the geometric free-boundary orthogonality to the
unit sphere. -/
theorem outwardConormal_sphere_orthogonal (w : Ambient3)
    (hw : (inner ℝ (F.toFun p) w : ℝ) = 0) :
    (inner ℝ (ambientDifferential F p G.outwardConormal) w : ℝ) = 0 := by
  rw [G.ambientDifferential_outwardConormal,
    G.chartDerivative_adaptedInwardCoordinate_eq_radial]
  simp [inner_smul_left, hw]

/-- The inward source line in the centered extended chart. -/
noncomputable def inwardCurve (t : ℝ) : M :=
  centeredExtChartInv (n := n) p (t • G.inwardVelocity)

@[simp]
theorem inwardCurve_zero : G.inwardCurve 0 = p := by
  simp [inwardCurve]

theorem inward_line_mem_sourceHalfSpace {t : ℝ} (ht : 0 ≤ t) :
    t • G.inwardVelocity ∈ sourceHalfSpace := by
  rw [sourceHalfSpace, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul,
    G.inwardVelocity_apply_zero]
  exact mul_nonneg ht (inv_nonneg.mpr G.adaptedInwardNorm_pos.le)

/-- The within derivative of the immersed inward curve is derived by the Euclidean chain rule
from the single atlas-compatibility field. -/
theorem inwardCurve_ambient_hasDerivWithinAt :
    HasDerivWithinAt (F.toFun ∘ G.inwardCurve)
      (-ambientDifferential F p G.outwardConormal) (Ici 0) 0 := by
  have hline : HasDerivWithinAt (fun t : ℝ ↦ t • G.inwardVelocity)
      G.inwardVelocity (Ici 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const G.inwardVelocity).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ ↦ t • G.inwardVelocity) (Ici 0) sourceHalfSpace := by
    intro t ht
    exact G.inward_line_mem_sourceHalfSpace ht
  have hcomp := G.atlas.chart_hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq
    0 hline hmaps (by simp)
  have hvalue : G.atlas.chartDerivative G.inwardVelocity =
      -ambientDifferential F p G.outwardConormal := by
    rw [inwardVelocity, map_smul, G.ambientDifferential_outwardConormal]
    simp
  simpa [inwardCurve, Function.comp_def, hvalue] using hcomp

/-- The chart-level exterior condition restricts to the genuine inward curve. -/
theorem inwardCurve_exterior_domain :
    IsLocalMinOn (fun t ↦ ‖F.toFun (G.inwardCurve t)‖ ^ 2) (Ici 0) 0 := by
  have hsubset : Ici (0 : ℝ) ⊆
      (fun t : ℝ ↦ t • G.inwardVelocity) ⁻¹' sourceHalfSpace := by
    intro t ht
    exact G.inward_line_mem_sourceHalfSpace ht
  have hcontinuous : ContinuousOn (fun t : ℝ ↦ t • G.inwardVelocity) (Ici 0) :=
    (continuous_id.smul continuous_const).continuousOn
  have hlocal : IsLocalMinOn
      (fun y ↦ ‖F.toFun (centeredExtChartInv (n := n) p y)‖ ^ 2)
      sourceHalfSpace ((0 : ℝ) • G.inwardVelocity) := by
    simpa using G.exterior_halfspace
  simpa [inwardCurve, Function.comp_def] using
    hlocal.comp_continuousOn
      (g := fun t : ℝ ↦ t • G.inwardVelocity) hsubset hcontinuous (by simp)

/-- An arbitrary compatible boundary atlas constructs the complete source-shaped intrinsic
exterior free-boundary point datum. -/
noncomputable def toIntrinsicExteriorFreeBoundaryPointData :
    IntrinsicExteriorFreeBoundaryPointData F p where
  outwardConormal := G.outwardConormal
  position_unit := G.position_unit
  conormal_induced_unit := G.outwardConormal_induced_unit
  freeBoundary_orthogonal := G.outwardConormal_sphere_orthogonal
  inwardCurve := G.inwardCurve
  inwardCurve_zero := G.inwardCurve_zero
  inwardCurve_ambient_hasDerivWithinAt := G.inwardCurve_ambient_hasDerivWithinAt
  exterior_domain := G.inwardCurve_exterior_domain

/-- The exact exterior coordinate identity follows; it is not part of the atlas datum. -/
theorem coordinateDifferential_eq_neg_coordinate (i : Fin 3) :
    coordinateDifferential F i p G.outwardConormal =
      -F.immersionCoordinate i p :=
  G.toIntrinsicExteriorFreeBoundaryPointData.coordinateDifferential_eq_neg_coordinate i

end ExteriorFreeBoundaryAtlasData

namespace ExteriorFreeBoundaryExtChartData

variable [IsManifold (𝓡∂ n) 1 M]
variable {F : C2Immersion (M := M) (𝓡∂ n)} {p : M}
    (G : ExteriorFreeBoundaryExtChartData F p)

/-- Intrinsic outward unit conormal constructed from the actual extended chart. -/
noncomputable def outwardConormal : TangentSpace (𝓡∂ n) p :=
  G.toExteriorFreeBoundaryAtlasData.outwardConormal

/-- The actual extended-chart geometry constructs the full intrinsic point datum. -/
noncomputable def toIntrinsicExteriorFreeBoundaryPointData :
    IntrinsicExteriorFreeBoundaryPointData F p :=
  G.toExteriorFreeBoundaryAtlasData.toIntrinsicExteriorFreeBoundaryPointData

/-- Paper-1 exterior coordinate law from actual extended-chart geometry, with no compatibility,
radiality, sign, immersed-curve derivative, or endpoint coordinate premise. -/
theorem coordinateDifferential_eq_neg_coordinate (i : Fin 3) :
    coordinateDifferential F i p G.outwardConormal =
      -F.immersionCoordinate i p :=
  G.toIntrinsicExteriorFreeBoundaryPointData.coordinateDifferential_eq_neg_coordinate i

end ExteriorFreeBoundaryExtChartData

end SteklovLean.AdaptedHalfSpaceBoundaryAtlas

section AxiomCheck

/-- info: 'SteklovLean.AdaptedHalfSpaceBoundaryAtlas.centeredExtChartInv_hasMFDerivWithinAt_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AdaptedHalfSpaceBoundaryAtlas.centeredExtChartInv_hasMFDerivWithinAt_id

/-- info: 'SteklovLean.AdaptedHalfSpaceBoundaryAtlas.canonicalCenteredBoundaryAtlasCompatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AdaptedHalfSpaceBoundaryAtlas.canonicalCenteredBoundaryAtlasCompatibility

/-- info: 'SteklovLean.AdaptedHalfSpaceBoundaryAtlas.ExteriorFreeBoundaryAtlasData.outwardConormal_boundary_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AdaptedHalfSpaceBoundaryAtlas.ExteriorFreeBoundaryAtlasData.outwardConormal_boundary_orthogonal

/-- info: 'SteklovLean.AdaptedHalfSpaceBoundaryAtlas.ExteriorFreeBoundaryAtlasData.inwardCurve_ambient_hasDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AdaptedHalfSpaceBoundaryAtlas.ExteriorFreeBoundaryAtlasData.inwardCurve_ambient_hasDerivWithinAt

/-- info: 'SteklovLean.AdaptedHalfSpaceBoundaryAtlas.ExteriorFreeBoundaryAtlasData.coordinateDifferential_eq_neg_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AdaptedHalfSpaceBoundaryAtlas.ExteriorFreeBoundaryAtlasData.coordinateDifferential_eq_neg_coordinate

/-- info: 'SteklovLean.AdaptedHalfSpaceBoundaryAtlas.ExteriorFreeBoundaryExtChartData.coordinateDifferential_eq_neg_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AdaptedHalfSpaceBoundaryAtlas.ExteriorFreeBoundaryExtChartData.coordinateDifferential_eq_neg_coordinate

end AxiomCheck
