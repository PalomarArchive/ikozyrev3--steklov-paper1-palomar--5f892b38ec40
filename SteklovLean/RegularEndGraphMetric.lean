module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndGraph
public import Mathlib.Topology.VectorBundle.Riemannian

@[expose] public section

/-!
# Bundled pullback form for a Euclidean graph

The graph differential already gives the exact pointwise Gram form of a parametrized graph.
This file packages that calculation as a continuous bilinear form and records the properties
needed before constructing a Riemannian metric on the parameter domain.

This is deliberately a linear prerequisite.  It does not construct a tangent-bundle metric on an
exterior end, identify a graph measure with Hausdorff measure, or provide the missing Huber--Osserman
uniformization.
-/

noncomputable section

open scoped InnerProductSpace
open InnerProductSpace
open Bornology

namespace SteklovLean.RegularEndGraph

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

/-! ## The bundled form and its continuity -/

/-- The Euclidean Gram form pulled back by a graph differential. -/
def graphPullbackBilinForm (f' : GraphBase →L[ℝ] ℝ) :
    LinearMap.BilinForm ℝ GraphBase :=
  LinearMap.mk₂ ℝ (fun v w ↦ graphPullbackMetric f' v w)
    (by
      intro v₁ v₂ w
      simp [graphPullbackMetric_apply]
      ring)
    (by
      intro c v w
      simp [graphPullbackMetric_apply]
      ring)
    (by
      intro v w₁ w₂
      simp [graphPullbackMetric_apply]
      ring)
    (by
      intro c v w
      simp [graphPullbackMetric_apply]
      ring)

@[simp] theorem graphPullbackBilinForm_apply
    (f' : GraphBase →L[ℝ] ℝ) (v w : GraphBase) :
    graphPullbackBilinForm f' v w = graphPullbackMetric f' v w := by
  rfl

/-- The bilinear form is symmetric because it is a pulled-back Euclidean inner product. -/
theorem graphPullbackBilinForm_symm
    (f' : GraphBase →L[ℝ] ℝ) (v w : GraphBase) :
    graphPullbackBilinForm f' v w = graphPullbackBilinForm f' w v := by
  rw [graphPullbackBilinForm_apply, graphPullbackBilinForm_apply,
    graphPullbackMetric_apply, graphPullbackMetric_apply, real_inner_comm]
  ring

/-- The bilinear form is strictly positive on every nonzero direction. -/
theorem graphPullbackBilinForm_pos
    (f' : GraphBase →L[ℝ] ℝ) {v : GraphBase} (hv : v ≠ 0) :
    0 < graphPullbackBilinForm f' v v := by
  rw [graphPullbackBilinForm_apply]
  exact graphPullbackMetric_self_pos f' hv

/-- The Euclidean squared norm is dominated by the graph Gram form. -/
theorem norm_sq_le_graphPullbackBilinForm_self
    (f' : GraphBase →L[ℝ] ℝ) (v : GraphBase) :
    ‖v‖ ^ 2 ≤ graphPullbackBilinForm f' v v := by
  rw [graphPullbackBilinForm_apply]
  exact norm_sq_le_graphPullbackMetric_self f' v

/-! ## The boundedness prerequisite for a Riemannian metric -/

/-- The unit set of the graph form is contained in the Euclidean unit ball.  This is the exact
boundedness input required by Mathlib's `RiemannianMetric.isVonNBounded` field. -/
theorem graphPullbackBilinForm_unit_subset_unitBall
    (f' : GraphBase →L[ℝ] ℝ) :
    {v : GraphBase | graphPullbackBilinForm f' v v < 1} ⊆ Metric.ball (0 : GraphBase) 1 := by
  intro v hv
  rw [Metric.mem_ball, dist_zero_right]
  have hnormsq : ‖v‖ ^ 2 < 1 :=
    lt_of_le_of_lt (norm_sq_le_graphPullbackBilinForm_self f' v) hv
  nlinarith [norm_nonneg ‖v‖]

/-- The graph form's unit set is von Neumann bounded. -/
theorem isVonNBounded_graphPullbackBilinForm_unit
    (f' : GraphBase →L[ℝ] ℝ) :
    IsVonNBounded ℝ {v : GraphBase | graphPullbackBilinForm f' v v < 1} := by
  exact Bornology.IsVonNBounded.subset
    (graphPullbackBilinForm_unit_subset_unitBall f')
    (NormedSpace.isVonNBounded_ball ℝ GraphBase 1)

/-! ## The two-dimensional determinant bridge -/

/-- In the fixed Cartesian orthonormal basis, the determinant of the bundled graph Gram form is
the explicit Cartesian graph determinant.  This is a coordinate-level bridge from the bundled
metric object to the density calculation in `RegularEndGraph`; it does not identify a coordinate
measure with Hausdorff or induced area. -/
theorem graphPullbackBilinForm_toMatrix_det_cartesian
    (f' : GraphBase →L[ℝ] ℝ) :
    (LinearMap.BilinForm.toMatrix polarCoordinateOrthonormalBasis.toBasis
      (graphPullbackBilinForm f')).det =
      1 + (f' (polarCoordinateOrthonormalBasis 0)) ^ 2 +
        (f' (polarCoordinateOrthonormalBasis 1)) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [LinearMap.BilinForm.toMatrix_apply, graphPullbackBilinForm_apply]
  rw [graphPullbackMetric_apply, graphPullbackMetric_apply,
    graphPullbackMetric_apply, graphPullbackMetric_apply]
  have hb (i : Fin 2) : polarCoordinateOrthonormalBasis.toBasis i =
      polarCoordinateOrthonormalBasis i :=
    congrFun polarCoordinateOrthonormalBasis.coe_toBasis i
  simp only [hb]
  rw [polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    polarCoordinateOrthonormalBasis.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]
  ring

/- The nonnegative square root of the bundled determinant is exactly the tangent norm
determinant.  This is the load-bearing scalar identification available before the missing
nonlinear area formula. -/
theorem sqrt_graphPullbackBilinForm_toMatrix_det_cartesian
    (f' : GraphBase →L[ℝ] ℝ) :
    Real.sqrt ((LinearMap.BilinForm.toMatrix polarCoordinateOrthonormalBasis.toBasis
      (graphPullbackBilinForm f')).det) =
      (graphDifferential f').toLinearMap.normDet := by
  rw [graphPullbackBilinForm_toMatrix_det_cartesian]
  exact (graphDifferential_normDet_eq_cartesianAreaDensity f').symm

/-- The bundled determinant formula can be instantiated with the actual derivative of a supplied
graph height.  This is still a pointwise coordinate identity: it does not identify the
coordinate density with Hausdorff or induced graph area. -/
theorem sqrt_graphPullbackBilinForm_toMatrix_det_cartesian_of_fderiv
    (f : GraphBase → ℝ) (x : GraphBase) :
    Real.sqrt ((LinearMap.BilinForm.toMatrix polarCoordinateOrthonormalBasis.toBasis
      (graphPullbackBilinForm (fderiv ℝ f x))).det) =
      graphCartesianCoordinateAreaDensity f x := by
  rw [sqrt_graphPullbackBilinForm_toMatrix_det_cartesian,
    graphDifferential_fderiv_normDet_eq_graphCartesianCoordinateAreaDensity]

/-! ## The continuous two-linear representative -/

/-- The form also has a bundled continuous representative, so it can be inserted into the
continuous metric structures once a base-point dependent tangent trivialization is supplied. -/
def graphPullbackInnerCLM (f' : GraphBase →L[ℝ] ℝ) :
    GraphBase →L[ℝ] GraphBase →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (graphPullbackBilinForm f') (‖graphDifferential f'‖ ^ 2) (by
    intro v w
    calc
      ‖(graphPullbackBilinForm f') v w‖ = |graphPullbackMetric f' v w| := by
        rw [Real.norm_eq_abs, graphPullbackBilinForm_apply]
      _ ≤ ‖graphDifferential f' v‖ * ‖graphDifferential f' w‖ := by
        exact abs_real_inner_le_norm _ _
      _ ≤ (‖graphDifferential f'‖ * ‖v‖) *
          (‖graphDifferential f'‖ * ‖w‖) := by
        exact mul_le_mul ((graphDifferential f').le_opNorm v)
          ((graphDifferential f').le_opNorm w) (norm_nonneg _) (by positivity)
      _ = ‖graphDifferential f'‖ ^ 2 * ‖v‖ * ‖w‖ := by ring)

@[simp] theorem graphPullbackInnerCLM_apply
    (f' : GraphBase →L[ℝ] ℝ) (v w : GraphBase) :
    graphPullbackInnerCLM f' v w = graphPullbackMetric f' v w := by
  rw [graphPullbackInnerCLM, LinearMap.mkContinuous₂_apply]
  rfl

theorem graphPullbackInnerCLM_symm
    (f' : GraphBase →L[ℝ] ℝ) (v w : GraphBase) :
    graphPullbackInnerCLM f' v w = graphPullbackInnerCLM f' w v := by
  rw [graphPullbackInnerCLM_apply, graphPullbackInnerCLM_apply,
    graphPullbackMetric_apply, graphPullbackMetric_apply, real_inner_comm]
  ring

/-! ## Continuity under a varying height differential -/

/-- A continuous field of height differentials gives a continuous field of graph differentials.
This is a coordinate-level prerequisite only; no tangent-bundle trivialization is asserted. -/
theorem continuous_graphDifferential_of_continuous
    {X : Type*} [TopologicalSpace X]
    {f' : X → GraphBase →L[ℝ] ℝ}
    (hf' : Continuous f') :
    Continuous (fun x ↦ graphDifferential (f' x)) := by
  rw [continuous_clm_apply]
  intro v
  unfold graphDifferential
  have hEval : Continuous (fun x ↦ f' x v) := by
    exact (continuous_clm_apply.mp hf') v
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ GraphBase ℝ).symm.continuous.comp
    (continuous_const.prodMk hEval)

/-- A continuous field of height differentials gives a continuous field of bundled graph forms.
This does not construct the induced metric on a geometric end. -/
theorem continuous_graphPullbackInnerCLM_of_continuous
    {X : Type*} [TopologicalSpace X]
    {f' : X → GraphBase →L[ℝ] ℝ}
    (hf' : Continuous f') :
    Continuous (fun x ↦ graphPullbackInnerCLM (f' x)) := by
  have hdiff : Continuous (fun x ↦ graphDifferential (f' x)) :=
    continuous_graphDifferential_of_continuous hf'
  rw [continuous_clm_apply]
  intro v
  rw [continuous_clm_apply]
  intro w
  simp_rw [graphPullbackInnerCLM_apply]
  unfold graphPullbackMetric
  exact (hdiff.clm_apply (continuous_const : Continuous fun _ : X ↦ v)).inner
    (hdiff.clm_apply (continuous_const : Continuous fun _ : X ↦ w))

/-- The bundled graph form is a continuous Riemannian metric on an explicitly trivial vector
bundle over any topological base, when a continuous height-differential field is supplied. This is
not a metric on the tangent bundle of the graph and does not assert that the field is induced by
the paper's regular end. -/
def graphPullbackContinuousRiemannianMetric {X : Type*} [TopologicalSpace X]
    {f' : X → GraphBase →L[ℝ] ℝ} (hf' : Continuous f') :
    Bundle.ContinuousRiemannianMetric GraphBase (fun _ : X ↦ GraphBase) where
  inner := fun x ↦ graphPullbackInnerCLM (f' x)
  symm := fun x v w ↦ graphPullbackInnerCLM_symm (f' x) v w
  pos := fun x v hv ↦ graphPullbackBilinForm_pos (f' x) hv
  isVonNBounded := fun x ↦ isVonNBounded_graphPullbackBilinForm_unit (f' x)
  continuous := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    have hcont : Continuous (fun x ↦ graphPullbackInnerCLM (f' x)) :=
      continuous_graphPullbackInnerCLM_of_continuous hf'
    convert! hcont.continuousAt
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      graphPullbackInnerCLM_apply]

/-- A genuinely supplied `C¹` graph height provides the continuous differential field required by
the preceding trivial-bundle metric construction. This remains a parameter-domain reduction: it
does not identify the metric with the induced metric on the graph image. -/
def graphPullbackContinuousRiemannianMetricOfContDiff
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 1 f) :
    Bundle.ContinuousRiemannianMetric GraphBase (fun _ : GraphBase ↦ GraphBase) :=
  graphPullbackContinuousRiemannianMetric (f' := fderiv ℝ f)
    (hf.continuous_fderiv (by norm_num))

/-- The `C¹` graph-height metric has the exact pointwise Gram form of the graph differential. -/
@[simp] theorem graphPullbackContinuousRiemannianMetricOfContDiff_inner_apply
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 1 f)
    (x v w : GraphBase) :
    (graphPullbackContinuousRiemannianMetricOfContDiff hf).inner x v w =
      graphPullbackMetric (fderiv ℝ f x) v w := by
  simp [graphPullbackContinuousRiemannianMetricOfContDiff,
    graphPullbackContinuousRiemannianMetric, graphPullbackInnerCLM_apply]

end SteklovLean.RegularEndGraph

section AxiomCheck

/-- info: 'SteklovLean.RegularEndGraph.graphPullbackBilinForm' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.graphPullbackBilinForm

/-- info: 'SteklovLean.RegularEndGraph.graphPullbackBilinForm_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.graphPullbackBilinForm_apply

/-- info: 'SteklovLean.RegularEndGraph.graphPullbackBilinForm_symm' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.graphPullbackBilinForm_symm

/-- info: 'SteklovLean.RegularEndGraph.graphPullbackBilinForm_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.graphPullbackBilinForm_pos

/-- info: 'SteklovLean.RegularEndGraph.norm_sq_le_graphPullbackBilinForm_self' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.norm_sq_le_graphPullbackBilinForm_self

/-- info: 'SteklovLean.RegularEndGraph.graphPullbackBilinForm_unit_subset_unitBall' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.graphPullbackBilinForm_unit_subset_unitBall

/-- info: 'SteklovLean.RegularEndGraph.isVonNBounded_graphPullbackBilinForm_unit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.isVonNBounded_graphPullbackBilinForm_unit

/-- info: 'SteklovLean.RegularEndGraph.graphPullbackBilinForm_toMatrix_det_cartesian' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.graphPullbackBilinForm_toMatrix_det_cartesian

/-- info: 'SteklovLean.RegularEndGraph.sqrt_graphPullbackBilinForm_toMatrix_det_cartesian' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.sqrt_graphPullbackBilinForm_toMatrix_det_cartesian

/-- info: 'SteklovLean.RegularEndGraph.sqrt_graphPullbackBilinForm_toMatrix_det_cartesian_of_fderiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.sqrt_graphPullbackBilinForm_toMatrix_det_cartesian_of_fderiv

/-- info: 'SteklovLean.RegularEndGraph.graphPullbackInnerCLM' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.graphPullbackInnerCLM

/-- info: 'SteklovLean.RegularEndGraph.graphPullbackInnerCLM_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.graphPullbackInnerCLM_apply

/-- info: 'SteklovLean.RegularEndGraph.graphPullbackInnerCLM_symm' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.graphPullbackInnerCLM_symm

/-! The two continuity bridges use only the standard topology and finite-dimensional CLM API. -/

/-- info: 'SteklovLean.RegularEndGraph.continuous_graphDifferential_of_continuous' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.continuous_graphDifferential_of_continuous

/-- info: 'SteklovLean.RegularEndGraph.continuous_graphPullbackInnerCLM_of_continuous' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.continuous_graphPullbackInnerCLM_of_continuous

/-- info: 'SteklovLean.RegularEndGraph.graphPullbackContinuousRiemannianMetric' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.graphPullbackContinuousRiemannianMetric

/-- info: 'SteklovLean.RegularEndGraph.graphPullbackContinuousRiemannianMetricOfContDiff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.graphPullbackContinuousRiemannianMetricOfContDiff

/-- info: 'SteklovLean.RegularEndGraph.graphPullbackContinuousRiemannianMetricOfContDiff_inner_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.graphPullbackContinuousRiemannianMetricOfContDiff_inner_apply

end AxiomCheck
