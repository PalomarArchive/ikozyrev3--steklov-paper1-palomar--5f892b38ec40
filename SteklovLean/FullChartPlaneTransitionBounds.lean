module

public import SteklovLean.FullChartBoundaryPullbackApprox

@[expose] public section

/-!
# Derivative and Jacobian bounds for the actual full chart transition

The centered two-dimensional derivative is conjugate to the genuine extended
chart derivative. Its invertibility, positive compact Jacobian lower bound,
and compact first and second derivative bounds are consequences of geometry.
All derivatives are taken within the closed half-plane, including at the
physical boundary.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartPlaneTransitionBounds

open FullChartAffineWeakJet AffineHaarWeakTransport FullChartBoundaryPullbackApprox
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)

/-- Centering the genuine closed model range yields a point of the closed half-plane. -/
theorem center_mem_upper
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {y : E} (hy : y ∈ range ((𝓡∂ 2).transContinuousLinearEquiv e)) :
    affine (coordinateFrame e) (-coordinateFrame e z) y ∈ upperHalfPlane := by
  have hz0 : coordinateFrame e z 0 = 0 := coordinate_zero_of_model_boundary e z hz
  have hy0 : 0 ≤ coordinateFrame e y 0 := by
    rw [ModelWithCorners.transContinuousLinearEquiv_range] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    rw [range_modelWithCornersEuclideanHalfSpace] at hv
    simpa only [coordinateFrame, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply, modelCoordinateEquiv_apply] using (show 0 ≤ v 0 from hv)
  change 0 ≤ coordinateFrame e y 0 + -(coordinateFrame e z 0)
  simpa only [hz0, neg_zero, add_zero] using hy0

private theorem hasFDerivAt_center (y : E) :
    HasFDerivAt (affine (coordinateFrame e) (-coordinateFrame e z))
      (coordinateFrame e : E →L[ℝ] CoordinatePlane) y :=
  (coordinateFrame e).hasFDerivAt.add_const _

private theorem hasFDerivAt_uncenter (x : CoordinatePlane) :
    HasFDerivAt (affine (coordinateFrame e) (-coordinateFrame e z)).symm
      ((coordinateFrame e).symm : CoordinatePlane →L[ℝ] E) x := by
  change HasFDerivAt (fun y ↦ (affine (coordinateFrame e) (-coordinateFrame e z)).symm y) _ x
  simp only [affine_symm_apply]
  have H :=
    (coordinateFrame e).symm.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (-coordinateFrame e z))
  simp only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] at H
  exact H

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (w : E) (c d : M)

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
theorem planeOverlap_subset_upper
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    planeOverlap e z c d ⊆ upperHalfPlane := by
  intro x hx
  have hy := extChartAt_target_subset_range (I := ((𝓡∂ 2).transContinuousLinearEquiv e)) c hx.1
  simpa only [Homeomorph.apply_symm_apply] using center_mem_upper e z hz hy

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The inverse physical chart change remains valid on the transported full overlap. -/
theorem planeTransition_mem_overlap {x : CoordinatePlane} (hx : x ∈ planeOverlap e z c d) :
    planeTransition e z w c d x ∈ planeOverlap e w d c := by
  let T := (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm.trans
    (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d)
  have H := T.map_source hx
  change (affine (coordinateFrame e) (-coordinateFrame e w)).symm
    (planeTransition e z w c d x) ∈
      ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d).symm.trans
        (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c)).source
  unfold planeTransition
  rw [Homeomorph.symm_apply_apply]
  simpa only [T, PartialEquiv.trans_target, PartialEquiv.trans_source,
    PartialEquiv.symm_target, PartialEquiv.symm_source, inter_comm,
    PartialEquiv.coe_trans, Function.comp_apply] using H

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The reverse centered transition is the actual inverse on the full overlap. -/
theorem planeTransition_inverse {x : CoordinatePlane} (hx : x ∈ planeOverlap e z c d) :
    planeTransition e w z d c (planeTransition e z w c d x) = x := by
  let T := (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm.trans
    (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d)
  unfold planeTransition
  rw [Homeomorph.symm_apply_apply]
  change affine (coordinateFrame e) (-coordinateFrame e z)
    (T.symm (T ((affine (coordinateFrame e) (-coordinateFrame e z)).symm x))) = x
  rw [T.left_inv hx, Homeomorph.apply_symm_apply]

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
theorem injOn_planeTransition : InjOn (planeTransition e z w c d) (planeOverlap e z c d) := by
  intro x hx y hy hxy
  rw [← planeTransition_inverse e z w c d hx, ← planeTransition_inverse e z w c d hy, hxy]

/-- Exact affine conjugation of the true chart derivative, including at boundary points. -/
theorem fderivWithin_planeTransition
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {x : CoordinatePlane} (hx : x ∈ planeOverlap e z c d) :
    fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x =
      (coordinateFrame e : E →L[ℝ] CoordinatePlane).comp
        ((fderivWithin ℝ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d ∘
          (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm)
          ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm.trans
            (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d)).source
          ((affine (coordinateFrame e) (-coordinateFrame e z)).symm x)).comp
            ((coordinateFrame e).symm : CoordinatePlane →L[ℝ] E)) := by
  have ht := hasFDerivWithinAt_ext_coord_change
    (I := ((𝓡∂ 2).transContinuousLinearEquiv e)) (n := ∞) (by simp) d c _ hx
  have hn := ((𝓡∂ 2).transContinuousLinearEquiv e).extendCoordChange_source_mem_nhdsWithin hx
  have hm := (ht.mono_of_mem_nhdsWithin hn).comp x (hasFDerivAt_uncenter e z x).hasFDerivWithinAt
    (fun y hy ↦ uncenter_mem_range e z hz hy)
  have ho := (hasFDerivAt_center e w _).comp_hasFDerivWithinAt x hm
  exact ho.fderivWithin (uniqueDiffOn_upper x (planeOverlap_subset_upper e z c d hz hx))

theorem isInvertible_fderivWithin_planeTransition
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {x : CoordinatePlane} (hx : x ∈ planeOverlap e z c d) :
    (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x).IsInvertible := by
  rw [fderivWithin_planeTransition e z w c d hz hx]
  simp only [ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]
  exact isInvertible_fderivWithin_ext_coord_change
    (I := ((𝓡∂ 2).transContinuousLinearEquiv e)) (n := ∞) (by simp) d c hx

theorem det_fderivWithin_planeTransition_ne_zero
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {x : CoordinatePlane} (hx : x ∈ planeOverlap e z c d) :
    (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x).det ≠ 0 := by
  obtain ⟨L, hL⟩ := isInvertible_fderivWithin_planeTransition e z w c d hz hx
  rw [← hL]
  exact L.isUnit_det'.ne_zero

theorem continuousOn_firstDerivative
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    ContinuousOn (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane)
      (planeOverlap e z c d) := by
  intro x hx
  exact ((contDiffWithinAt_planeTransition e z w c d hz hx).continuousWithinAt_fderivWithin
    uniqueDiffOn_upper (by simp) (planeOverlap_subset_upper e z c d hz hx)).mono
      (planeOverlap_subset_upper e z c d hz)

theorem continuousOn_secondDerivative
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    ContinuousOn (fderivWithin ℝ
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane) upperHalfPlane)
      (planeOverlap e z c d) := by
  intro x hx
  have h1 : ContDiffWithinAt ℝ 1 (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane)
      upperHalfPlane x :=
    (contDiffWithinAt_planeTransition e z w c d hz hx).fderivWithin_right uniqueDiffOn_upper
      (by norm_num) (planeOverlap_subset_upper e z c d hz hx)
  exact (h1.continuousWithinAt_fderivWithin uniqueDiffOn_upper one_ne_zero
    (planeOverlap_subset_upper e z c d hz hx)).mono (planeOverlap_subset_upper e z c d hz)

/-- Both orders of derivative are uniformly bounded on each compact physical overlap. -/
theorem exists_derivative_bounds
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {K : Set CoordinatePlane} (hK : IsCompact K) (hKU : K ⊆ planeOverlap e z c d) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K,
      ‖fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x‖ ≤ B ∧
      ‖fderivWithin ℝ (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane)
        upperHalfPlane x‖ ≤ B := by
  obtain ⟨B1, hB1, hb1⟩ := (hK.image_of_continuousOn
    ((continuousOn_firstDerivative e z w c d hz).mono hKU)).isBounded.exists_pos_norm_le
  have hc2 : ContinuousOn (fun x : CoordinatePlane ↦
      ‖fderivWithin ℝ (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane)
        upperHalfPlane x‖) K :=
    ContinuousOn.norm (E := CoordinatePlane →L[ℝ] CoordinatePlane →L[ℝ] CoordinatePlane)
      ((continuousOn_secondDerivative e z w c d hz).mono hKU)
  obtain ⟨B2, _, hb2⟩ := (hK.image_of_continuousOn hc2).isBounded.exists_pos_norm_le
  exact ⟨max B1 B2, hB1.trans_le (le_max_left _ _), fun x hx ↦
    ⟨(hb1 _ (mem_image_of_mem _ hx)).trans (le_max_left _ _),
      (by
        have H := (hb2 _ (mem_image_of_mem _ hx)).trans (le_max_right B1 B2)
        rw [Real.norm_eq_abs, abs_of_nonneg
          (norm_nonneg (fderivWithin ℝ
            (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane) upperHalfPlane x))] at H
        exact H)⟩⟩

/-- Positive lower and finite upper Jacobian bounds are derived before any Sobolev input. -/
theorem exists_jacobian_bounds
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {K : Set CoordinatePlane} (hK : IsCompact K) (hKU : K ⊆ planeOverlap e z c d) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ x ∈ K,
      a ≤ |(fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x).det| ∧
      |(fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x).det| ≤ B := by
  have hc : ContinuousOn (fun x ↦ |(fderivWithin ℝ
      (planeTransition e z w c d) upperHalfPlane x).det|) K := by
    intro x hx
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
      (((continuousOn_firstDerivative e z w c d hz).mono hKU) x hx)).abs
  obtain ⟨a, ha, hlow⟩ := hK.exists_forall_le' hc
    (fun x hx ↦ abs_pos.mpr (det_fderivWithin_planeTransition_ne_zero e z w c d hz (hKU hx)))
  obtain ⟨B, hB, hup⟩ := (hK.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨a, B, ha, hB, fun x hx ↦ ⟨hlow x hx, ?_⟩⟩
  simpa only [Real.norm_eq_abs, abs_abs] using hup _ (mem_image_of_mem _ hx)

/-- info: 'SteklovLean.FullChartPlaneTransitionBounds.center_mem_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms center_mem_upper

/-- info: 'SteklovLean.FullChartPlaneTransitionBounds.planeOverlap_subset_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms planeOverlap_subset_upper

/-- info: 'SteklovLean.FullChartPlaneTransitionBounds.planeTransition_mem_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms planeTransition_mem_overlap

/-- info: 'SteklovLean.FullChartPlaneTransitionBounds.planeTransition_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms planeTransition_inverse

/-- info: 'SteklovLean.FullChartPlaneTransitionBounds.injOn_planeTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms injOn_planeTransition

/-- info: 'SteklovLean.FullChartPlaneTransitionBounds.fderivWithin_planeTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fderivWithin_planeTransition

/-- info: 'SteklovLean.FullChartPlaneTransitionBounds.isInvertible_fderivWithin_planeTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isInvertible_fderivWithin_planeTransition

/-- info: 'SteklovLean.FullChartPlaneTransitionBounds.det_fderivWithin_planeTransition_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms det_fderivWithin_planeTransition_ne_zero

/-- info: 'SteklovLean.FullChartPlaneTransitionBounds.continuousOn_firstDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_firstDerivative

/-- info: 'SteklovLean.FullChartPlaneTransitionBounds.continuousOn_secondDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_secondDerivative

/-- info: 'SteklovLean.FullChartPlaneTransitionBounds.exists_derivative_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_derivative_bounds

/-- info: 'SteklovLean.FullChartPlaneTransitionBounds.exists_jacobian_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_jacobian_bounds

end SteklovLean.FullChartPlaneTransitionBounds
