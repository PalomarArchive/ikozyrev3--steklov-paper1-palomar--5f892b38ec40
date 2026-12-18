module

public import SteklovLean.InverseNearIdentityDerivative
public import SteklovLean.RegularEndConformalEmbedding

@[expose] public section

/-! # Actual inverse differential estimates on the original regular end

The original height estimates and the exact conjugate differential imply
quadratic decay for the forward map. Differentiating the genuine inverse
then gives the same decay for its error, on its entire actual target.
-/
noncomputable section
open Set
open scoped ContDiff Topology
namespace SteklovLean.RegularEndInverseDerivative
open RegularEndConformalEmbedding HorizontalConjugateError HorizontalConjugateMetric
open HorizontalCoordinateError RegularEndHorizontalClosedForm
open RegularEndSmoothParametrization RegularEndConjugateAsymptotics

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : ImmersionCoordinates.C2Immersion (M := M) I}

/-- The forward differential itself is within one half of the identity,
and its error decays quadratically in the original graph radius. -/
theorem forward_bounds (D : RegularEndCompactCore.ExteriorRegularGraphEnd F)
    {u : WithLp 2 (ℝ × ℝ) → ℝ} {x : WithLp 2 (ℝ × ℝ)}
    (hu : HasFDerivAt u (horizontalConjugateForm D.f x) x)
    (hx : derivativeRadius D < ‖x‖) :
    ‖fderiv ℝ (coordinateMap u) x - ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))‖ ≤
      errorConstant D / ‖x‖ ^ 2 ∧
    ‖fderiv ℝ (coordinateMap u) x - ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))‖ ≤ 1 / 2 := by
  have h1 : 1 < ‖x‖ := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hx)
  have hfar : 2 * D.R < ‖x‖ := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hx)
  have hC : 2 * errorConstant D + 2 < ‖x‖ := (le_max_right _ _).trans_lt hx
  have hd : DifferentiableAt ℝ (coordinateMap u) x := by
    have h := (hasFDerivAt_coordinate_error hu).add (hasFDerivAt_id x)
    simpa only [Pi.add_def, id_eq, sub_add_cancel] using h.differentiableAt
  have hbound : ‖fderiv ℝ (coordinateMap u) x - ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))‖ ≤
      errorConstant D / ‖x‖ ^ 2 := by
    have he := norm_fderiv_coordinate_error hu.differentiableAt
    have hsub := (hd.hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
    change fderiv ℝ (fun y ↦ coordinateMap u y - y) x = _ at hsub
    rw [hsub] at he
    exact he.trans (norm_derivative_error D hu hfar h1.le)
  refine ⟨hbound, hbound.trans ?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans h1))).mpr
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- On the entire actual target, the inverse differential is bounded by two
and its deviation from the identity is O(r^-2) in the original preimage radius. -/
theorem inverse_bounds (D : RegularEndCompactCore.ExteriorRegularGraphEnd F)
    {u : WithLp 2 (ℝ × ℝ) → ℝ}
    (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (heq : ∀ x, e x = coordinateMap u x)
    (hs : e.source ⊆ {x | derivativeRadius D < ‖x‖})
    (hu : ∀ x ∈ e.source, HasFDerivAt u (horizontalConjugateForm D.f x) x)
    (hi : ContDiffOn ℝ 2 e.symm e.target)
    {y : WithLp 2 (ℝ × ℝ)} (hy : y ∈ e.target) :
    ‖fderiv ℝ e.symm y‖ ≤ 2 ∧
      ‖fderiv ℝ e.symm y - ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))‖ ≤
        2 * errorConstant D / ‖e.symm y‖ ^ 2 := by
  have hx := e.map_target hy
  have hforward := forward_bounds D (hu _ hx) (hs hx)
  have he : DifferentiableAt ℝ e (e.symm y) := by
    have h := (hasFDerivAt_coordinate_error (hu _ hx)).add (hasFDerivAt_id (e.symm y))
    simpa only [Pi.add_def, id_eq, sub_add_cancel, ← funext heq] using h.differentiableAt
  have hf : fderiv ℝ e (e.symm y) = fderiv ℝ (coordinateMap u) (e.symm y) := by
    rw [funext heq]
  have hb := InverseNearIdentityDerivative.bounds e hy he
    ((hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by norm_num))
    (by rw [hf]; exact hforward.2)
  refine ⟨hb.1, hb.2.trans ?_⟩
  rw [hf]
  calc
    _ ≤ 2 * (errorConstant D / ‖e.symm y‖ ^ 2) := by gcongr; exact hforward.1
    _ = _ := by ring

end SteklovLean.RegularEndInverseDerivative

/-- info: 'SteklovLean.RegularEndInverseDerivative.forward_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndInverseDerivative.forward_bounds

/-- info: 'SteklovLean.RegularEndInverseDerivative.inverse_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndInverseDerivative.inverse_bounds
