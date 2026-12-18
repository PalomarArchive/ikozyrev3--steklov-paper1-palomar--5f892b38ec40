module
public import SteklovLean.Palomar.Paper1.BridgeV2.MetricFrame
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold Bundle
open scoped ContDiff Manifold
namespace Palomar.Paper1.BridgeV2
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

abbrev basis2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
@[simp] theorem basis2_apply (i : Fin 2) : basis2 i = planeBasis i :=
  EuclideanSpace.basisFun_apply (Fin 2) ℝ i

theorem bilinear_basis_expand (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) (v w : Plane) :
    B v w = ∑ i : Fin 2, ∑ j : Fin 2,
      (basis2.repr v) i * (basis2.repr w) j * B (planeBasis i) (planeBasis j) := by
  classical
  conv_lhs => rw [← basis2.sum_repr v, ← basis2.sum_repr w]
  simp only [map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, basis2_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def formInChart (g : V2.Metric (M := M)) (p : M) (x : Plane) :
    Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  let D := mfderivWithin 𝓘(ℝ, Plane) I (extChartAt I p).symm (range I) x
  ContinuousLinearMap.bilinearComp (g.tensor ((extChartAt I p).symm x)) D D

@[simp] theorem formInChart_basis (g : V2.Metric (M := M)) (p : M)
    (x : Plane) (i j : Fin 2) :
    formInChart g p x (planeBasis i) (planeBasis j) = V2.metricInChart g.tensor p x i j := rfl

theorem formInChart_contDiffOn (g : V2.Metric (M := M)) (p : M) :
    ContDiffOn ℝ ∞ (formInChart g p) (extChartAt I p).target := by
  classical
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have heq : (fun x ↦ formInChart g p x v w) = fun x ↦
      ∑ i : Fin 2, ∑ j : Fin 2,
        (basis2.repr v) i * (basis2.repr w) j * V2.metricInChart g.tensor p x i j := by
    funext x
    rw [bilinear_basis_expand]
    simp only [formInChart_basis]
  rw [heq]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    contDiffOn_const.mul (g.smooth p i j)

theorem formInChart_eq_frame (g : V2.Metric (M := M)) (p : M) {x : Plane}
    (hx : x ∈ (extChartAt I p).target) :
    formInChart g p x = ContinuousLinearMap.bilinearComp
      (g.tensor ((extChartAt I p).symm x))
      (SteklovLean.chartFrame I p ((extChartAt I p).symm x))
      (SteklovLean.chartFrame I p ((extChartAt I p).symm x)) := by
  unfold formInChart
  rw [inverse_chart_derivative_eq_frame p hx]
end Palomar.Paper1.BridgeV2
