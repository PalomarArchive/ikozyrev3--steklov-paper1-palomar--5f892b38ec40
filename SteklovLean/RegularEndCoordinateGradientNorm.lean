module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndCoordinateGrowth
public import SteklovLean.ImmersionCoordinateGradient

@[expose] public section

/-!
# Coordinate-gradient norms on the literal regular graph cylinder

This file constructs the first-order coordinate field on the same literal exterior graph-cylinder
carrier as `RegularEndCoordinateGrowth`.  At each base point, the `i`-th standard ambient vector is
projected tangentially by subtracting its component along the explicit unit graph normal.  The
resulting norm is continuous for a `C¹` height and is sharply bounded by one.

The construction is entirely in the explicit Euclidean graph model.  It does not assert that this
carrier has already been bundled as the abstract `C2Immersion` used by
`ImmersionCoordinateGradient`; that remaining type-level identification is recorded separately.
No Hessian estimate, harmonicity, weighted Sobolev membership, or Paper 1 `xco` field is claimed.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace SteklovLean.RegularEndCoordinateGradientNorm

open HuberOssermanGraphCarrier
open ImmersionCoordinates
open MinimalCoordinateTrace
open RegularEndGraph
open RegularEndCoordinateGrowth

/-- The `i`-th standard basis vector in the nested `WithLp` graph ambient space. -/
def graphAmbientStandardVector (i : Fin 3) : GraphAmbient :=
  if i = 0 then
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ).symm
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (1, 0), 0)
  else if i = 1 then
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ).symm
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (0, 1), 0)
  else
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ).symm
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (0, 0), 1)

/-- Every explicit graph-ambient standard vector has Euclidean norm one. -/
@[simp] theorem norm_graphAmbientStandardVector (i : Fin 3) :
    ‖graphAmbientStandardVector i‖ = 1 := by
  fin_cases i <;> simp [graphAmbientStandardVector, WithLp.prod_norm_eq_of_L2]

/-- The explicit graph-ambient basis is exactly the standard basis after the existing
coordinate-preserving reading in `Ambient3`. -/
@[simp] theorem graphAmbientToAmbient3_graphAmbientStandardVector (i : Fin 3) :
    graphAmbientToAmbient3 (graphAmbientStandardVector i) = ambientStandardVector i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [graphAmbientStandardVector, graphAmbientToAmbient3, ambientStandardVector]

/-- Explicit tangential projection along the unit normal of a graph. -/
def graphTangentialComponent
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (z : GraphAmbient) : GraphAmbient :=
  z - graphNormalComponent f' z

/-- The explicit tangential projection varies continuously with the supplied graph differential. -/
theorem continuous_graphTangentialComponent (z : GraphAmbient) :
    Continuous (fun f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
      graphTangentialComponent f' z) := by
  have hn : Continuous (fun f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦ graphUnitNormal f') :=
    continuous_graphUnitNormal
  have hc : Continuous (fun f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
      (inner ℝ (graphUnitNormal f') z : ℝ)) := hn.inner continuous_const
  exact continuous_const.sub (hc.smul hn)

/-- The explicitly projected vector belongs to the range of the actual graph differential. -/
theorem graphTangentialComponent_mem_range
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (z : GraphAmbient) :
    graphTangentialComponent f' z ∈ (graphDifferential f').range := by
  have hright : Function.RightInverse (graphTangentNormalLinearMapLeftInverse f')
      (graphTangentNormalLinearMap f') :=
    (graphTangentNormalLinearMapLeftInverse_leftInverse f').rightInverse_of_surjective
      (graphTangentNormalLinearMap_surjective f')
  let v := graphBaseProjection
    (z - (inner ℝ (graphUnitNormal f') z : ℝ) • graphUnitNormal f')
  refine ⟨v, ?_⟩
  have hz := hright z
  change graphDifferential f' v = graphTangentialComponent f' z
  rw [graphTangentialComponent, graphNormalComponent]
  change graphDifferential f' v =
    z - (inner ℝ (graphUnitNormal f') z : ℝ) • graphUnitNormal f'
  change graphTangentNormalLinearMap f'
      (graphTangentNormalLinearMapLeftInverse f' z) = z at hz
  rw [graphTangentNormalLinearMap_apply] at hz
  change graphDifferential f' v +
      (inner ℝ (graphUnitNormal f') z : ℝ) • graphUnitNormal f' = z at hz
  exact eq_sub_of_add_eq hz

/-- Pythagorean identity for the explicit tangential projection. -/
theorem norm_sq_graphTangentialComponent
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (z : GraphAmbient) :
    ‖graphTangentialComponent f' z‖ ^ 2 =
      ‖z‖ ^ 2 - (inner ℝ (graphUnitNormal f') z : ℝ) ^ 2 := by
  let n := graphUnitNormal f'
  let c : ℝ := inner ℝ n z
  have hn : (inner ℝ n n : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_graphUnitNormal]
    norm_num
  change ‖z - c • n‖ ^ 2 = ‖z‖ ^ 2 - c ^ 2
  calc
    ‖z - c • n‖ ^ 2 = (inner ℝ (z - c • n) (z - c • n) : ℝ) :=
      (real_inner_self_eq_norm_sq (z - c • n)).symm
    _ = (inner ℝ z z : ℝ) - c ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_smul_left, hn]
      rw [← real_inner_comm z n]
      rw [show (inner ℝ n z : ℝ) = c from rfl]
      ring
    _ = ‖z‖ ^ 2 - c ^ 2 := by rw [real_inner_self_eq_norm_sq]

/-- Orthogonal removal of the normal component cannot increase ambient norm. -/
theorem norm_graphTangentialComponent_le
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (z : GraphAmbient) :
    ‖graphTangentialComponent f' z‖ ≤ ‖z‖ := by
  have hsq := norm_sq_graphTangentialComponent f' z
  nlinarith [sq_nonneg (inner ℝ (graphUnitNormal f') z : ℝ),
    norm_nonneg (graphTangentialComponent f' z), norm_nonneg z]

/-- The actual tangential projection of the `i`-th coordinate vector along the literal graph. -/
def exteriorCoordinateTangentialVector {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (i : Fin 3)
    (p : positiveExteriorCylinderDomain R) : GraphAmbient :=
  graphTangentialComponent
    (fderiv ℝ f (exteriorBaseCylinderMap hR p.1 : WithLp 2 (ℝ × ℝ)))
    (graphAmbientStandardVector i)

/-- Complex-valued scalar norm field in the shape used by `EndPointwiseBounds.gradient`. -/
def exteriorCoordinateGradientNorm {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (i : Fin 3) :
    positiveExteriorCylinderDomain R → ℂ :=
  fun p ↦ (‖exteriorCoordinateTangentialVector hR f i p‖ : ℝ)

/-- A `C¹` graph height gives a continuous actual coordinate-gradient norm field. -/
theorem continuous_exteriorCoordinateGradientNorm {R : ℝ} (hR : 0 < R)
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (exteriorCoordinateGradientNorm hR f i) := by
  have hbase : Continuous (fun p : positiveExteriorCylinderDomain R ↦
      (exteriorBaseCylinderMap hR p.1 : WithLp 2 (ℝ × ℝ))) := by
    have hval : Continuous (fun x : exteriorBase R ↦
        (x : WithLp 2 (ℝ × ℝ))) := continuous_subtype_val
    exact hval.comp ((continuous_exteriorBaseCylinderMap hR).comp continuous_subtype_val)
  have hderiv : Continuous (fun p : positiveExteriorCylinderDomain R ↦
      fderiv ℝ f (exteriorBaseCylinderMap hR p.1 : WithLp 2 (ℝ × ℝ))) :=
    (hf.continuous_fderiv (by norm_num)).comp hbase
  exact Complex.continuous_ofReal.comp
    (continuous_norm.comp
      ((continuous_graphTangentialComponent (graphAmbientStandardVector i)).comp hderiv))

/-- Sharp unit bound for the actual coordinate-gradient norm on the literal graph cylinder. -/
theorem norm_exteriorCoordinateGradientNorm_le_one {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (i : Fin 3)
    (p : positiveExteriorCylinderDomain R) :
    ‖exteriorCoordinateGradientNorm hR f i p‖ ≤ 1 := by
  rw [exteriorCoordinateGradientNorm, Complex.norm_real]
  simp only [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_graphTangentialComponent_le _ _).trans_eq
    (norm_graphAmbientStandardVector i)

/-- The two first-order properties required by the future `EndPointwiseBounds.gradient` slot,
stated directly on the literal positive graph-cylinder carrier.  The remaining carrier transport
to `FlatCylinder` is deliberately not hidden in this statement. -/
theorem exteriorCoordinateGradientNorm_firstOrderBounds {R : ℝ} (hR : 0 < R)
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (exteriorCoordinateGradientNorm hR f i) ∧
      ∀ p, ‖exteriorCoordinateGradientNorm hR f i p‖ ≤ 1 :=
  ⟨continuous_exteriorCoordinateGradientNorm hR hf i,
    norm_exteriorCoordinateGradientNorm_le_one hR f i⟩

end SteklovLean.RegularEndCoordinateGradientNorm

section AxiomCheck

/-- info: 'SteklovLean.RegularEndCoordinateGradientNorm.norm_sq_graphTangentialComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGradientNorm.norm_sq_graphTangentialComponent

/-- info: 'SteklovLean.RegularEndCoordinateGradientNorm.graphTangentialComponent_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGradientNorm.graphTangentialComponent_mem_range

/-- info: 'SteklovLean.RegularEndCoordinateGradientNorm.continuous_exteriorCoordinateGradientNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGradientNorm.continuous_exteriorCoordinateGradientNorm

/-- info: 'SteklovLean.RegularEndCoordinateGradientNorm.norm_exteriorCoordinateGradientNorm_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGradientNorm.norm_exteriorCoordinateGradientNorm_le_one

/-- info: 'SteklovLean.RegularEndCoordinateGradientNorm.exteriorCoordinateGradientNorm_firstOrderBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGradientNorm.exteriorCoordinateGradientNorm_firstOrderBounds

end AxiomCheck
