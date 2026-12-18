module

public import SteklovLean.Palomar.Paper1.Bridge.ArticleGraphEnd
public import SteklovLean.ExteriorBoundedGradientHeight
public import SteklovLean.ExteriorGraphImmersionWitness

@[expose] public section

/-! B2.5: the genuine graph tail still covers the original surface off a compact set. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

theorem originalGraph_frame_eq (x : {y : Plane // S.graphEnd.radius < ‖y‖}) :
    S.graphEnd.frame (S.position (S.graphEnd.chart x)) =
      ExteriorGraphImmersionWitness.Lce (graphModelIsometry x, S.graphEnd.height x) := by
  rw [ExteriorGraphImmersionWitness.Lce_apply]
  apply WithLp.ofLp_injective
  rw [S.graphEnd.graph_eq]
  funext i
  fin_cases i <;>
    simp [ExteriorGraphImmersionWitness.Lce, RegularEndCoordinateGrowth.graphAmbientToAmbient3,
      graphModelIsometry_apply]

theorem originalGraph_far_mem_tail (x : {y : Plane // S.graphEnd.radius < ‖y‖})
    (hx : graphTailRadius S.graphEnd < ‖(x : Plane)‖) :
    (S.graphEnd.chart x : M) ∈ graphTailSet S.graphEnd := by
  let y : RegularEndSmoothParametrization.positiveExteriorBase (graphTailRadius S.graphEnd) :=
    ⟨graphModelIsometry x, by
      change graphTailRadius S.graphEnd < ‖graphModelIsometry (x : Plane)‖ ∧
        1 < ‖graphModelIsometry (x : Plane)‖
      rw [graphModelIsometry.norm_map]
      exact ⟨hx, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
        ((le_max_right _ _).trans hx.le)⟩⟩
  refine ⟨y, ?_⟩
  change (S.graphEnd.chart (graphTailBaseMap S.graphEnd y) : M) = _
  congr 2
  apply Subtype.ext
  exact graphModelIsometry.symm_apply_apply x

theorem graphTail_compact_cover : ∃ K : Set M, IsCompact K ∧
    K ∪ (articleGraphEnd S).endSet = univ := by
  obtain ⟨C, hC⟩ := S.graphEnd.slope_bound
  obtain ⟨B, hB, hheight⟩ := ExteriorBoundedGradientHeight.exists_height_bound
    (S := graphTailRadius S.graphEnd) S.graphEnd.radius_pos
    (le_max_right C 0) (S.graphEnd.smooth.of_le (by norm_num))
    (fun x hx ↦ (hC x hx).trans (le_max_left C 0))
  let L := ExteriorGraphImmersionWitness.Lce.toContinuousLinearMap
  let bound := ‖L‖ * (max (graphTailRadius S.graphEnd) 0 + B) +
    ‖S.graphEnd.frame (0 : Ambient)‖
  let K := S.core ∪ S.position ⁻¹' closedBall (0 : Ambient) bound
  refine ⟨K, S.core_compact.union
    (S.proper.isCompact_preimage (isCompact_closedBall _ _)), ?_⟩
  apply eq_univ_of_forall
  intro p
  by_cases hp : p ∈ S.core
  · exact Or.inl (Or.inl hp)
  have hsource : p ∈ S.graphEnd.source := by rw [S.end_complement]; exact hp
  let x := S.graphEnd.chart.symm ⟨p, hsource⟩
  have hxp : (S.graphEnd.chart x : M) = p := by simp [x]
  by_cases hx : graphTailRadius S.graphEnd < ‖(x : Plane)‖
  · exact Or.inr (hxp ▸ originalGraph_far_mem_tail S x hx)
  apply Or.inl
  apply Or.inr
  change ‖S.position p - 0‖ ≤ bound
  rw [sub_zero]
  have hrad := le_of_not_gt hx
  have hh := hheight x x.2 hrad
  have hprod : ‖(graphModelIsometry x, S.graphEnd.height x)‖ ≤
      max (graphTailRadius S.graphEnd) 0 + B := by
    rw [Prod.norm_def, graphModelIsometry.norm_map, Real.norm_eq_abs]
    exact max_le (by linarith [le_max_left (graphTailRadius S.graphEnd) 0])
      (by linarith [le_max_right (graphTailRadius S.graphEnd) 0])
  have hframe := originalGraph_frame_eq S x
  rw [hxp] at hframe
  calc
    ‖S.position p‖ = dist (S.graphEnd.frame (S.position p)) (S.graphEnd.frame 0) := by
      rw [S.graphEnd.frame.dist_map, dist_zero_right]
    _ ≤ ‖S.graphEnd.frame (S.position p)‖ + ‖S.graphEnd.frame 0‖ := by
      rw [dist_eq_norm]; exact norm_sub_le _ _
    _ ≤ bound := by
      rw [hframe]
      exact add_le_add ((L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hprod (norm_nonneg L))) le_rfl

end Palomar.Paper1.Bridge
