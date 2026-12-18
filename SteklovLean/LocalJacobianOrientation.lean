module

public import SteklovLean.LocalHaarJacobian
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.LocalJacobianOrientation
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (e : OpenPartialHomeomorph E F)

private theorem inverse_comp (he : DifferentiableOn ℝ e e.source)
    (hi : DifferentiableOn ℝ e.symm e.target) {x : E} (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E := by
  have hd := ((hi (e x) (e.map_source hx)).differentiableAt
    (e.open_target.mem_nhds (e.map_source hx))).hasFDerivAt.comp x
    ((he x hx).differentiableAt (e.open_source.mem_nhds hx)).hasFDerivAt
  have hloc : (id : E → E) =ᶠ[𝓝 x] e.symm ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact (e.left_inv hy).symm
  have h := (hd.congr_of_eventuallyEq hloc).fderiv
  rw [fderiv_id] at h
  exact h.symm

/-- The actual derivative of a local differentiable equivalence is itself
a continuous linear equivalence, constructed with the actual inverse derivative. -/
theorem exists_derivative_equiv (he : DifferentiableOn ℝ e e.source)
    (hi : DifferentiableOn ℝ e.symm e.target) {x : E} (hx : x ∈ e.source) :
    ∃ L : E ≃L[ℝ] F, (L : E →L[ℝ] F) = fderiv ℝ e x := by
  have hl := inverse_comp e he hi hx
  have hr := inverse_comp e.symm hi he (e.map_source hx)
  rw [e.left_inv hx] at hr
  exact ⟨ContinuousLinearEquiv.equivOfInverse' _ _ hr hl, rfl⟩

/-- Choosing the actual derivative at the centre as reference normalizes
the signed determinant to one. Continuity then gives positivity on an open
neighbourhood, independently of the original coordinate orientation. -/
theorem exists_positive (he : ContDiffOn ℝ 2 e e.source)
    (hi : ContDiffOn ℝ 2 e.symm e.target) {x : E} (hx : x ∈ e.source) :
    ∃ (L : E ≃L[ℝ] F) (U : Set E), IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
      (L : E →L[ℝ] F) = fderiv ℝ e x ∧ LocalHaarJacobian.jacobian L e x = 1 ∧
      ∀ y ∈ U, 0 < LocalHaarJacobian.jacobian L e y := by
  obtain ⟨L, hL⟩ := exists_derivative_equiv e (he.differentiableOn (by norm_num))
    (hi.differentiableOn (by norm_num)) hx
  have hnorm : LocalHaarJacobian.jacobian L e x = 1 := by
    unfold LocalHaarJacobian.jacobian
    rw [← hL]
    have hid : (L.symm : F →L[ℝ] E).comp (L : E →L[ℝ] F) = ContinuousLinearMap.id ℝ E := by
      ext v
      exact L.symm_apply_apply v
    rw [hid]
    simp
  have hd : ContinuousAt (fderiv ℝ e) x :=
    ((he.contDiffAt (e.open_source.mem_nhds hx)).fderiv_right (by norm_num : (0 : WithTop ℕ∞)+1 ≤ 2)).continuousAt
  have hc : ContinuousAt (LocalHaarJacobian.jacobian L e) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (continuousAt_const.clm_comp hd)
  have hp : ∀ᶠ y in 𝓝 x, 0 < LocalHaarJacobian.jacobian L e y :=
    hc.eventually (Ioi_mem_nhds (by rw [hnorm]; norm_num))
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp (inter_mem hp (e.open_source.mem_nhds hx))
  exact ⟨L, U, hU, hxU, fun y hy ↦ (hUsub hy).2, hL, hnorm,
    fun y hy ↦ (hUsub hy).1⟩

end SteklovLean.LocalJacobianOrientation

/-- info: 'SteklovLean.LocalJacobianOrientation.exists_derivative_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalJacobianOrientation.exists_derivative_equiv

/-- info: 'SteklovLean.LocalJacobianOrientation.exists_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalJacobianOrientation.exists_positive
