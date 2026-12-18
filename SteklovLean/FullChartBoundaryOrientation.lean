module

public import SteklovLean.FullChartPlaneTransitionBounds
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Orientation of the actual boundary chart derivative

The normal coordinate of the genuine transition has a local minimum on
the closed half-plane. The positive tangent cone and invertibility imply
that its normal derivative is strictly positive and its tangential
derivative is zero. No orientation assumption is added.
-/

noncomputable section

open Manifold Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartBoundaryOrientation

open FullChartAffineWeakJet AffineHaarWeakTransport FullChartBoundaryPullbackApprox
open FullChartPlaneTransitionBounds FullChartBoundaryTransition
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The genuine overlap is a neighborhood relative to the closed half-plane. -/
theorem planeOverlap_mem_nhdsWithin
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {x : CoordinatePlane} (hx : x ∈ planeOverlap e z c d) :
    planeOverlap e z c d ∈ 𝓝[upperHalfPlane] x := by
  have hU := ((𝓡∂ 2).transContinuousLinearEquiv e).extendCoordChange_source_mem_nhdsWithin hx
  have hA : Tendsto (affine (coordinateFrame e) (-coordinateFrame e z)).symm
      (𝓝[upperHalfPlane] x)
      (𝓝[range ((𝓡∂ 2).transContinuousLinearEquiv e)]
        ((affine (coordinateFrame e) (-coordinateFrame e z)).symm x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(affine (coordinateFrame e) (-coordinateFrame e z)).symm.continuous.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact uncenter_mem_range e z hz hy
  exact hA hU

private theorem mem_positive_cone (t : ℝ) (v : CoordinatePlane) (hv : 0 ≤ v 0) :
    v ∈ posTangentConeAt upperHalfPlane (boundaryPoint t) := by
  apply mem_posTangentConeAt_of_frequently_mem
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with r hr
  change 0 ≤ (boundaryPoint t + r • v) 0
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, boundaryPoint, Fin.isValue,
    ↓reduceIte, zero_add] using mul_nonneg (le_of_lt hr) hv

private theorem normal_isLocalMinOn
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    IsLocalMinOn (fun x ↦ planeTransition e z w c d x 0) upperHalfPlane (boundaryPoint t) := by
  have hx := (boundary_mem_planeOverlap_iff e z c d t).mpr ht
  change ∀ᶠ x in 𝓝[upperHalfPlane] (boundaryPoint t),
    planeTransition e z w c d (boundaryPoint t) 0 ≤ planeTransition e z w c d x 0
  filter_upwards [planeOverlap_mem_nhdsWithin e z c d hz hx] with x hx
  rw [planeTransition_boundary e z w c d hz hw ht]
  exact planeOverlap_subset_upper e w d c hw (planeTransition_mem_overlap e z w c d hx)

private theorem normal_hasFDerivWithinAt
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    HasFDerivWithinAt (fun x ↦ planeTransition e z w c d x 0)
      ((ContinuousLinearMap.proj (0 : Fin 2)).comp
        (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane (boundaryPoint t)))
      upperHalfPlane (boundaryPoint t) := by
  exact (ContinuousLinearMap.proj (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt _
    ((contDiffWithinAt_planeTransition e z w c d hz
      ((boundary_mem_planeOverlap_iff e z c d t).mpr ht)).differentiableWithinAt
        (by simp)).hasFDerivWithinAt

theorem normal_derivative_nonneg
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    0 ≤ fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane
      (boundaryPoint t) (coordinateAxis 0) 0 := by
  exact (normal_isLocalMinOn e z w c d hz hw ht).hasFDerivWithinAt_nonneg
    (normal_hasFDerivWithinAt e z w c d hz ht)
    (mem_positive_cone t (coordinateAxis 0) (by simp [coordinateAxis_apply]))

/-- Tangent directions remain tangent under the full chart derivative. -/
theorem tangent_normal_derivative_zero
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane
      (boundaryPoint t) (coordinateAxis 1) 0 = 0 := by
  exact (normal_isLocalMinOn e z w c d hz hw ht).hasFDerivWithinAt_eq_zero
    (normal_hasFDerivWithinAt e z w c d hz ht)
    (mem_positive_cone t (coordinateAxis 1) (by simp [coordinateAxis_apply]))
    (mem_positive_cone t (-coordinateAxis 1) (by simp [coordinateAxis_apply]))

/-- The normal coordinate scales by a single actual derivative component. -/
theorem normal_component_transition
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) (v : CoordinatePlane) :
    fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane (boundaryPoint t) v 0 =
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane
        (boundaryPoint t) (coordinateAxis 0) 0) * v 0 := by
  have hv : v = v 0 • coordinateAxis 0 + v 1 • coordinateAxis 1 := by
    ext i
    fin_cases i <;> simp [coordinateAxis_apply]
  calc
    _ = (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane (boundaryPoint t)
        (v 0 • coordinateAxis 0 + v 1 • coordinateAxis 1)) 0 := by rw [← hv]
    _ = _ := by
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        tangent_normal_derivative_zero e z w c d hz hw ht, mul_zero, add_zero]
      exact mul_comm _ _

/-- Invertibility excludes a zero normal derivative, so outward direction
is preserved without imposing an orientation hypothesis. -/
theorem normal_derivative_pos
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    0 < fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane
      (boundaryPoint t) (coordinateAxis 0) 0 := by
  refine lt_of_le_of_ne (normal_derivative_nonneg e z w c d hz hw ht) ?_
  intro hzero
  obtain ⟨L, hL⟩ := isInvertible_fderivWithin_planeTransition e z w c d hz
    ((boundary_mem_planeOverlap_iff e z c d t).mpr ht)
  have H := normal_component_transition e z w c d hz hw ht (L.symm (coordinateAxis 0))
  rw [← hzero, zero_mul, ← hL] at H
  exact one_ne_zero (by simpa only [ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, coordinateAxis_apply, ↓reduceIte] using H)

end SteklovLean.FullChartBoundaryOrientation

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryOrientation.planeOverlap_mem_nhdsWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryOrientation.planeOverlap_mem_nhdsWithin

/-- info: 'SteklovLean.FullChartBoundaryOrientation.normal_derivative_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryOrientation.normal_derivative_nonneg

/-- info: 'SteklovLean.FullChartBoundaryOrientation.tangent_normal_derivative_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryOrientation.tangent_normal_derivative_zero

/-- info: 'SteklovLean.FullChartBoundaryOrientation.normal_component_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryOrientation.normal_component_transition

/-- info: 'SteklovLean.FullChartBoundaryOrientation.normal_derivative_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryOrientation.normal_derivative_pos

end AxiomCheck
