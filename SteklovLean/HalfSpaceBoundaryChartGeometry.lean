module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.IntrinsicExteriorFreeBoundaryGeometry
public import SteklovLean.ImmersionDifferentialInjective
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section

/-!
# A half-space chart constructor for the exterior free-boundary conormal

Mathlib supplies the Euclidean half-space model `𝓡∂ n`, but it does not currently construct
the Riemannian outward conormal of a manifold boundary.  This file isolates the missing API at the
level of an adapted local half-space parametrization.  The outward coordinate axis is normalized
in the induced metric, and the inward curve is obtained by travelling along the opposite,
rescaled half-space axis.

The datum records the derivative of the full chart parametrization `F ∘ chartInv`, not the
derivative of the final one-dimensional curve.  The latter is proved by the ordinary chain rule.
No radial multiplier, sign, equation `dF(nu) = -F`, or coordinate conormal identity is a field.
-/

open Manifold Set Filter
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.HalfSpaceBoundaryChartGeometry

open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionDifferentialInjective
open SteklovLean.IntrinsicExteriorFreeBoundaryGeometry

variable {n : ℕ} [NeZero n]

/-- The ambient vector space of the standard `n`-dimensional half-space model. -/
abbrev HalfSpaceAmbient (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit coordinate vector pointing into the standard half-space `{x₀ ≥ 0}`. -/
noncomputable def inwardAxis : HalfSpaceAmbient n :=
  EuclideanSpace.single 0 1

/-- The coordinate vector pointing out of the standard half-space. -/
noncomputable def outwardAxis : HalfSpaceAmbient n :=
  -inwardAxis (n := n)

/-- The coordinate tangent space of the boundary hyperplane. -/
def IsBoundaryTangent (v : HalfSpaceAmbient n) : Prop :=
  v 0 = 0

/-- The closed source half-space used by the extended local chart. -/
def sourceHalfSpace : Set (HalfSpaceAmbient n) :=
  {v | 0 ≤ v 0}

@[simp]
theorem inwardAxis_apply_zero : inwardAxis (n := n) 0 = 1 := by
  simp [inwardAxis]

@[simp]
theorem norm_inwardAxis : ‖inwardAxis (n := n)‖ = 1 := by
  simp [inwardAxis]

theorem inwardAxis_ne_zero : inwardAxis (n := n) ≠ 0 := by
  intro h
  have hz := congrArg (fun v : HalfSpaceAmbient n ↦ v 0) h
  simp at hz

theorem outwardAxis_ne_zero : outwardAxis (n := n) ≠ 0 := by
  simpa [outwardAxis] using inwardAxis_ne_zero (n := n)

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- Minimal adapted half-space chart data at an exterior free boundary.

The chart is centered at `0`, a boundary point of the source half-space.  Its first coordinate is
assumed boundary-normal for the induced metric.  `chartImmersion_hasFDerivAt` is the explicit
`n`-dimensional chart derivative; the derivative of the final inward curve is not assumed.
`exterior_halfspace` is the local exterior-domain statement, written on the extended chart. -/
structure ExteriorFreeBoundaryHalfSpaceChartData
    (F : C2Immersion (M := M) (𝓡∂ n)) where
  chartInv : HalfSpaceAmbient n → M
  chartAmbientDerivative : HalfSpaceAmbient n →L[ℝ] Ambient3
  chartImmersion_hasFDerivAt :
    HasFDerivAt (F.toFun ∘ chartInv)
      chartAmbientDerivative 0
  chartAmbientDerivative_eq : ∀ v : HalfSpaceAmbient n,
    chartAmbientDerivative v =
      ambientDifferential F (chartInv 0)
        (v : TangentSpace (𝓡∂ n) (chartInv 0))
  position_unit : ‖F.toFun (chartInv 0)‖ = 1
  boundary_normal : ∀ v : TangentSpace (𝓡∂ n) (chartInv 0),
    IsBoundaryTangent v →
      firstFundamentalForm F (chartInv 0)
        (outwardAxis (n := n) : TangentSpace (𝓡∂ n) (chartInv 0)) v = 0
  meetsSphereOrthogonally : ∀ w : Ambient3,
    (inner ℝ (F.toFun (chartInv 0)) w : ℝ) = 0 →
      (inner ℝ (ambientDifferential F (chartInv 0)
        (outwardAxis (n := n) : TangentSpace (𝓡∂ n) (chartInv 0))) w : ℝ) = 0
  exterior_halfspace :
    IsLocalMinOn (fun y ↦ ‖F.toFun (chartInv y)‖ ^ 2) sourceHalfSpace 0

namespace ExteriorFreeBoundaryHalfSpaceChartData

variable {F : C2Immersion (M := M) (𝓡∂ n)}
    (G : ExteriorFreeBoundaryHalfSpaceChartData F)

/-- The outward half-space axis, read in the tangent space at the chart center. -/
noncomputable def rawOutwardConormal : TangentSpace (𝓡∂ n) (G.chartInv 0) :=
  outwardAxis (n := n)

/-- Length of the raw outward coordinate axis in the induced metric. -/
noncomputable def rawConormalNorm : ℝ :=
  ‖ambientDifferential F (G.chartInv 0) G.rawOutwardConormal‖

theorem rawConormalNorm_pos : 0 < G.rawConormalNorm := by
  rw [rawConormalNorm, norm_pos_iff]
  intro hzero
  have hmap : ambientDifferential F (G.chartInv 0) G.rawOutwardConormal =
      ambientDifferential F (G.chartInv 0) 0 := by
    simpa using hzero
  exact outwardAxis_ne_zero (n := n)
    (show G.rawOutwardConormal = 0 from
      (ambientDifferential_injective F (G.chartInv 0)) hmap)

/-- The intrinsic outward unit conormal constructed from the adapted half-space axis. -/
noncomputable def outwardConormal : TangentSpace (𝓡∂ n) (G.chartInv 0) :=
  G.rawConormalNorm⁻¹ • G.rawOutwardConormal

/-- The normalized chart conormal has unit ambient length. -/
theorem ambientDifferential_outwardConormal_norm :
    ‖ambientDifferential F (G.chartInv 0) G.outwardConormal‖ = 1 := by
  rw [outwardConormal, map_smul, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos G.rawConormalNorm_pos]
  exact inv_mul_cancel₀ G.rawConormalNorm_pos.ne'

/-- Hence the constructed conormal is intrinsically unit for the induced metric. -/
theorem outwardConormal_induced_unit :
    firstFundamentalForm F (G.chartInv 0) G.outwardConormal G.outwardConormal = 1 := by
  rw [firstFundamentalForm, real_inner_self_eq_norm_sq,
    G.ambientDifferential_outwardConormal_norm]
  norm_num

/-- The constructed vector is genuinely normal to the boundary hyperplane in the induced metric. -/
theorem outwardConormal_boundary_orthogonal
    (v : TangentSpace (𝓡∂ n) (G.chartInv 0)) (hv : IsBoundaryTangent v) :
    firstFundamentalForm F (G.chartInv 0) G.outwardConormal v = 0 := by
  have hnormal := G.boundary_normal v hv
  unfold firstFundamentalForm at hnormal
  rw [outwardConormal, firstFundamentalForm, map_smul, real_inner_smul_left,
    show (inner ℝ (ambientDifferential F (G.chartInv 0) G.rawOutwardConormal)
      (ambientDifferential F (G.chartInv 0) v) : ℝ) = 0 by
        simpa [rawOutwardConormal] using hnormal]
  simp

/-- Free-boundary orthogonality passes from the raw adapted axis to its normalization. -/
theorem outwardConormal_sphere_orthogonal (w : Ambient3)
    (hw : (inner ℝ (F.toFun (G.chartInv 0)) w : ℝ) = 0) :
    (inner ℝ (ambientDifferential F (G.chartInv 0) G.outwardConormal) w : ℝ) = 0 := by
  rw [outwardConormal, map_smul, real_inner_smul_left,
    show (inner ℝ (ambientDifferential F (G.chartInv 0) G.rawOutwardConormal) w : ℝ) = 0 by
      simpa [rawOutwardConormal] using G.meetsSphereOrthogonally w hw]
  simp

/-- Source velocity of the unit-speed inward chart curve. -/
noncomputable def inwardVelocity : HalfSpaceAmbient n :=
  G.rawConormalNorm⁻¹ • inwardAxis (n := n)

/-- The actual inward source curve obtained from the half-space chart. -/
noncomputable def inwardCurve (t : ℝ) : M :=
  G.chartInv (t • G.inwardVelocity)

@[simp]
theorem inwardCurve_zero : G.inwardCurve 0 = G.chartInv 0 := by
  simp [inwardCurve]

/-- The inward source line remains in the half-space for nonnegative time. -/
theorem inward_line_mem_sourceHalfSpace {t : ℝ} (ht : 0 ≤ t) :
    t • G.inwardVelocity ∈ sourceHalfSpace := by
  rw [sourceHalfSpace, Set.mem_ofPred_eq]
  simp only [inwardVelocity, PiLp.smul_apply, smul_eq_mul, inwardAxis_apply_zero]
  simpa using mul_nonneg ht (inv_nonneg.mpr G.rawConormalNorm_pos.le)

/-- The derivative of the immersed inward curve follows from the full chart derivative. -/
theorem inwardCurve_ambient_hasDerivAt :
    HasDerivAt (F.toFun ∘ G.inwardCurve)
      (-ambientDifferential F (G.chartInv 0) G.outwardConormal) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • G.inwardVelocity) G.inwardVelocity 0 :=
    by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const G.inwardVelocity
  have hcomp : HasDerivAt
      ((F.toFun ∘ G.chartInv) ∘ fun t : ℝ ↦ t • G.inwardVelocity)
      (G.chartAmbientDerivative G.inwardVelocity) 0 :=
    G.chartImmersion_hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hvalue : G.chartAmbientDerivative G.inwardVelocity =
      -ambientDifferential F (G.chartInv 0) G.outwardConormal := by
    have hraw : G.chartAmbientDerivative (outwardAxis (n := n)) =
        ambientDifferential F (G.chartInv 0) G.rawOutwardConormal := by
      simpa [rawOutwardConormal] using
        G.chartAmbientDerivative_eq (outwardAxis (n := n))
    have hnormalized :
        ambientDifferential F (G.chartInv 0) G.outwardConormal =
          G.rawConormalNorm⁻¹ •
            ambientDifferential F (G.chartInv 0) G.rawOutwardConormal := by
      rw [outwardConormal, map_smul]
    rw [inwardVelocity, map_smul,
      show inwardAxis (n := n) = -outwardAxis (n := n) by simp [outwardAxis],
      map_neg, hraw, hnormalized]
    simp
  simpa [inwardCurve, Function.comp_def, ContinuousLinearMap.comp_apply,
    hvalue] using hcomp

/-- The source half-space exterior condition restricts to the inward curve. -/
theorem inwardCurve_exterior_domain :
    IsLocalMinOn (fun t ↦ ‖F.toFun (G.inwardCurve t)‖ ^ 2) (Ici 0) 0 := by
  have hsubset : Ici (0 : ℝ) ⊆
      (fun t : ℝ ↦ t • G.inwardVelocity) ⁻¹' sourceHalfSpace := by
    intro t ht
    exact G.inward_line_mem_sourceHalfSpace ht
  have hcontinuous : ContinuousOn (fun t : ℝ ↦ t • G.inwardVelocity) (Ici 0) :=
    (continuous_id.smul continuous_const).continuousOn
  have hlocal : IsLocalMinOn (fun y ↦ ‖F.toFun (G.chartInv y)‖ ^ 2)
      sourceHalfSpace ((0 : ℝ) • G.inwardVelocity) := by
    simpa using G.exterior_halfspace
  simpa [inwardCurve, Function.comp_def] using
    hlocal.comp_continuousOn
      (g := fun t : ℝ ↦ t • G.inwardVelocity) hsubset hcontinuous (by simp)

/-- The adapted half-space chart constructs the source-shaped exterior free-boundary package. -/
noncomputable def toIntrinsicExteriorFreeBoundaryPointData :
    IntrinsicExteriorFreeBoundaryPointData F (G.chartInv 0) where
  outwardConormal := G.outwardConormal
  position_unit := G.position_unit
  conormal_induced_unit := G.outwardConormal_induced_unit
  freeBoundary_orthogonal := G.outwardConormal_sphere_orthogonal
  inwardCurve := G.inwardCurve
  inwardCurve_zero := G.inwardCurve_zero
  inwardCurve_ambient_hasDerivWithinAt := G.inwardCurve_ambient_hasDerivAt.hasDerivWithinAt
  exterior_domain := G.inwardCurve_exterior_domain

/-- The exact exterior coordinate law now follows without a curve-derivative or conormal-identity
premise. -/
theorem coordinateDifferential_eq_neg_coordinate (i : Fin 3) :
    coordinateDifferential F i (G.chartInv 0) G.outwardConormal =
      -F.immersionCoordinate i (G.chartInv 0) :=
  G.toIntrinsicExteriorFreeBoundaryPointData.coordinateDifferential_eq_neg_coordinate i

end ExteriorFreeBoundaryHalfSpaceChartData

end SteklovLean.HalfSpaceBoundaryChartGeometry

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceBoundaryChartGeometry.ExteriorFreeBoundaryHalfSpaceChartData.outwardConormal_boundary_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryChartGeometry.ExteriorFreeBoundaryHalfSpaceChartData.outwardConormal_boundary_orthogonal

/-- info: 'SteklovLean.HalfSpaceBoundaryChartGeometry.ExteriorFreeBoundaryHalfSpaceChartData.inwardCurve_ambient_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryChartGeometry.ExteriorFreeBoundaryHalfSpaceChartData.inwardCurve_ambient_hasDerivAt

/-- info: 'SteklovLean.HalfSpaceBoundaryChartGeometry.ExteriorFreeBoundaryHalfSpaceChartData.coordinateDifferential_eq_neg_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryChartGeometry.ExteriorFreeBoundaryHalfSpaceChartData.coordinateDifferential_eq_neg_coordinate

end AxiomCheck
