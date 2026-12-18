module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

/-! # Quantitative derivative bounds for a genuine inverse

The derivative identity follows from the actual partial homeomorphism.
A forward differential within one half of the identity forces a uniformly
bounded inverse differential and transfers the full forward error bound.
-/
noncomputable section
open Filter
open scoped Topology
namespace SteklovLean.InverseNearIdentityDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiating the actual right inverse, at a point of its true domain. -/
theorem derivative_right_inverse (e : OpenPartialHomeomorph E E) {y : E}
    (hy : y ∈ e.target) (he : DifferentiableAt ℝ e (e.symm y))
    (hi : DifferentiableAt ℝ e.symm y) :
    (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y) = ContinuousLinearMap.id ℝ E := by
  have h := he.hasFDerivAt.comp y hi.hasFDerivAt
  have heq : (id : E → E) =ᶠ[𝓝 y] e ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact (e.right_inv hz).symm
  exact (h.congr_of_eventuallyEq heq).fderiv.symm.trans fderiv_id

/-- A right inverse of a linear map within one half of the identity has norm
at most two; its error is bounded by twice the original differential error. -/
theorem linear_bounds (L K : E →L[ℝ] E)
    (hLK : L.comp K = ContinuousLinearMap.id ℝ E)
    (hL : ‖L - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ‖K‖ ≤ 2 ∧ ‖K - ContinuousLinearMap.id ℝ E‖ ≤ 2 * ‖L - ContinuousLinearMap.id ℝ E‖ := by
  have hKv (v : E) : ‖K v‖ ≤ 2 * ‖v‖ := by
    have hv : L (K v) = v := congrArg (fun A : E →L[ℝ] E ↦ A v) hLK
    have hd := (L - ContinuousLinearMap.id ℝ E).le_opNorm (K v)
    change ‖L (K v) - K v‖ ≤ _ at hd
    rw [hv, norm_sub_rev] at hd
    have hb := hd.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have ht := norm_add_le (K v - v) v
    rw [sub_add_cancel] at ht
    linarith
  have hK : ‖K‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound K (by norm_num) hKv
  refine ⟨hK, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : L (K v) = v := congrArg (fun A : E →L[ℝ] E ↦ A v) hLK
  have hd := (L - ContinuousLinearMap.id ℝ E).le_opNorm (K v)
  change ‖L (K v) - K v‖ ≤ _ at hd
  rw [hv, norm_sub_rev] at hd
  calc
    ‖(K - ContinuousLinearMap.id ℝ E) v‖ ≤ ‖L - ContinuousLinearMap.id ℝ E‖ * ‖K v‖ := hd
    _ ≤ ‖L - ContinuousLinearMap.id ℝ E‖ * (2 * ‖v‖) :=
      mul_le_mul_of_nonneg_left (hKv v) (norm_nonneg _)
    _ = _ := by ring

/-- The true inverse derivative inherits the quantitative forward error;
no estimate for the inverse is assumed. -/
theorem bounds (e : OpenPartialHomeomorph E E) {y : E}
    (hy : y ∈ e.target) (he : DifferentiableAt ℝ e (e.symm y))
    (hi : DifferentiableAt ℝ e.symm y)
    (hL : ‖fderiv ℝ e (e.symm y) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ‖fderiv ℝ e.symm y‖ ≤ 2 ∧
      ‖fderiv ℝ e.symm y - ContinuousLinearMap.id ℝ E‖ ≤
        2 * ‖fderiv ℝ e (e.symm y) - ContinuousLinearMap.id ℝ E‖ :=
  linear_bounds _ _ (derivative_right_inverse e hy he hi) hL

end SteklovLean.InverseNearIdentityDerivative

/-- info: 'SteklovLean.InverseNearIdentityDerivative.derivative_right_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InverseNearIdentityDerivative.derivative_right_inverse

/-- info: 'SteklovLean.InverseNearIdentityDerivative.linear_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InverseNearIdentityDerivative.linear_bounds

/-- info: 'SteklovLean.InverseNearIdentityDerivative.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InverseNearIdentityDerivative.bounds
