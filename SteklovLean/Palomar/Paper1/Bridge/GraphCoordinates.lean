module

public import SteklovLean.Palomar.Paper1.Bridge.ExteriorGeometry
public import SteklovLean.IndependentEndBoundaryCoordinates
public import SteklovLean.RegularEndArticleCarrier

@[expose] public section

/-! B2.4: exact isometric change between the two Cartesian graph carriers. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace Palomar.Paper1.Bridge
open SteklovLean
abbrev GraphPlane := WithLp 2 (ℝ × ℝ)

def graphModelIsometry : Plane ≃ₗᵢ[ℝ] GraphPlane :=
  RegularEndGraph.polarCoordinateOrthonormalBasis.repr.symm

theorem graphModelIsometry_toContinuousLinearEquiv :
    graphModelIsometry.toContinuousLinearEquiv = IndependentEndBoundaryCoordinates.modelEquiv := rfl

theorem graphModelIsometry_apply (x : Plane) :
    graphModelIsometry x = WithLp.toLp 2 (x 0, x 1) := by
  have hx := RegularEndGraph.polarCoordinateOrthonormalBasis.sum_repr (graphModelIsometry x)
  simp only [graphModelIsometry, LinearIsometryEquiv.apply_symm_apply] at hx
  rw [Fin.sum_univ_two, RegularEndGraph.polarCoordinateOrthonormalBasis_zero,
    RegularEndGraph.polarCoordinateOrthonormalBasis_one] at hx
  refine hx.symm.trans ?_
  apply WithLp.ofLp_injective
  ext <;> simp

@[simp] theorem graphModelIsometry_symm_zero (x : GraphPlane) :
    graphModelIsometry.symm x 0 = x.ofLp.1 := by
  have h := congrArg (fun y : GraphPlane ↦ y.ofLp.1)
    (graphModelIsometry_apply (graphModelIsometry.symm x))
  simpa using h.symm

@[simp] theorem graphModelIsometry_symm_one (x : GraphPlane) :
    graphModelIsometry.symm x 1 = x.ofLp.2 := by
  have h := congrArg (fun y : GraphPlane ↦ y.ofLp.2)
    (graphModelIsometry_apply (graphModelIsometry.symm x))
  simpa using h.symm

theorem graph_inner_coordinates (C y : Plane) :
    inner ℝ C y = C 0 * y 0 + C 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, real_inner_comm, mul_comm]

theorem graph_residual_transport (h : Plane → ℝ) (A B : ℝ) (C : Plane) :
    RegularEndGraph.cartesianRegularResidual (h ∘ graphModelIsometry.symm) A B
      ((graphModelIsometry C).ofLp) =
    (fun y : Plane ↦ h y - A * Real.log ‖y‖ - B - inner ℝ C y / ‖y‖ ^ 2) ∘
      graphModelIsometry.symm := by
  funext x
  simp only [RegularEndGraph.cartesianRegularResidual, Function.comp_apply,
    graphModelIsometry.symm.norm_map, graph_inner_coordinates,
    graphModelIsometry_symm_zero, graphModelIsometry_symm_one, graphModelIsometry_apply]

end Palomar.Paper1.Bridge
