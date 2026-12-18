module

public import SteklovLean.Palomar.Paper1.Bridge.GraphTail

@[expose] public section

/-! The norm bound of Challenge implies every literal Cartesian word estimate. -/
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped ContDiff
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {M : Type*} [TopologicalSpace M] {F : M → Ambient} (G : GraphEnd F)

def graphHeight : GraphPlane → ℝ := G.height ∘ graphModelIsometry.symm

theorem graphHeight_smooth :
    ContDiffOn ℝ ∞ (graphHeight G) {x | graphTailRadius G < ‖x‖} := by
  apply G.smooth.comp graphModelIsometry.symm.toContinuousLinearEquiv.contDiff.contDiffOn
  intro x hx
  change G.radius < ‖graphModelIsometry.symm x‖
  rw [graphModelIsometry.symm.norm_map]
  exact lt_of_le_of_lt (le_max_left _ _) hx

theorem graph_differentiated_remainder (n : ℕ) (α : Fin n → Fin 2) :
    ∃ Cn : ℝ, 0 ≤ Cn ∧ ∃ T : ℝ, ∀ x : GraphPlane, T < ‖x‖ →
      |iteratedFDeriv ℝ n
        (RegularEndGraph.cartesianRegularResidual (graphHeight G) G.A G.B
          (graphModelIsometry G.C).ofLp) x
        (fun i ↦ RegularEndGraph.polarCoordinateOrthonormalBasis (α i))| ≤
          Cn / ‖x‖ ^ (n + 2) := by
  obtain ⟨D, R, hR⟩ := G.remainder_bound n
  refine ⟨max D 0, le_max_right _ _, R, fun x hx ↦ ?_⟩
  let r : Plane → ℝ := fun y ↦ G.height y - G.A * Real.log ‖y‖ - G.B -
    inner ℝ G.C y / ‖y‖ ^ 2
  have hnorm : ‖iteratedFDeriv ℝ n
      (RegularEndGraph.cartesianRegularResidual (graphHeight G) G.A G.B
        (graphModelIsometry G.C).ofLp) x‖ =
      ‖iteratedFDeriv ℝ n r (graphModelIsometry.symm x)‖ := by
    rw [show RegularEndGraph.cartesianRegularResidual (graphHeight G) G.A G.B
      (graphModelIsometry G.C).ofLp = r ∘ graphModelIsometry.symm from
        graph_residual_transport G.height G.A G.B G.C]
    exact graphModelIsometry.symm.norm_iteratedFDeriv_comp_right r x n
  have hword := (iteratedFDeriv ℝ n
    (RegularEndGraph.cartesianRegularResidual (graphHeight G) G.A G.B
      (graphModelIsometry G.C).ofLp) x).le_opNorm
        (fun i ↦ RegularEndGraph.polarCoordinateOrthonormalBasis (α i))
  simp only [RegularEndGraph.polarCoordinateOrthonormalBasis.orthonormal.norm_eq_one,
    Finset.prod_const_one, mul_one, Real.norm_eq_abs] at hword
  calc
    _ ≤ ‖iteratedFDeriv ℝ n r (graphModelIsometry.symm x)‖ := hword.trans_eq hnorm
    _ ≤ D / ‖x‖ ^ (n + 2) := by
      simpa only [graphModelIsometry.symm.norm_map] using
        hR (graphModelIsometry.symm x) (by simpa only [graphModelIsometry.symm.norm_map] using hx)
    _ ≤ max D 0 / ‖x‖ ^ (n + 2) :=
      div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)

theorem graphHeight_bounded_gradient : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : GraphPlane, graphTailRadius G < ‖x‖ → ‖fderiv ℝ (graphHeight G) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := G.slope_bound
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hn := graphModelIsometry.symm.norm_iteratedFDeriv_comp_right G.height x 1
  simp only [norm_iteratedFDeriv_one] at hn
  change ‖fderiv ℝ (G.height ∘ graphModelIsometry.symm) x‖ ≤ max C 0
  rw [hn]
  exact (hC _ (by
    rw [graphModelIsometry.symm.norm_map]
    exact lt_of_le_of_lt (le_max_left _ _) hx)).trans (le_max_left _ _)

end Palomar.Paper1.Bridge
