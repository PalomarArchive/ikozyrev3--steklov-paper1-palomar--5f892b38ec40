module

public import SteklovLean.BoundaryLineDifference
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped NNReal
namespace SteklovLean.BoundaryLineLipschitzDifference
open BoundaryLineDifference

/-- A genuine Lipschitz bound controls every signed difference, including
the zero step, without a reciprocal-step factor. -/
theorem abs_le {r : ℝ → ℝ} {L : ℝ≥0} (hr : LipschitzWith L r) (a t : ℝ) :
    |difference r a t| ≤ (L : ℝ) := by
  by_cases ha : a = 0
  · subst a
    simp [difference]
  · have h := hr.dist_le_mul (t + a) t
    rw [difference, abs_div, div_le_iff₀ (abs_pos.mpr ha)]
    simpa only [Real.dist_eq, add_sub_cancel_left] using h

/-- The localized load-difference energy has an integrable majorant
independent of the step. Only the actual load's Lipschitz bound and the
cutoff's L2 membership enter; the boundary line need not have finite measure. -/
theorem integral_sq {r : ℝ → ℝ} {L : ℝ≥0} (hr : LipschitzWith L r)
    (η : ℝ → ℝ) (hη : MemLp η 2 volume) (a : ℝ) :
    Integrable (fun t ↦ (η t * difference r a t)^2) volume ∧
      (∫ t, (η t * difference r a t)^2) ≤ (L : ℝ)^2 * ∫ t, (η t)^2 := by
  have hd : Continuous (difference r a) := by
    unfold difference
    exact ((hr.continuous.comp (continuous_id.add continuous_const)).sub hr.continuous).div_const a
  have htop : MemLp (difference r a) ⊤ volume :=
    memLp_top_of_bound hd.aestronglyMeasurable L
      (Eventually.of_forall (fun t ↦ by simpa only [Real.norm_eq_abs] using abs_le hr a t))
  have hp : MemLp (fun t ↦ η t * difference r a t) 2 volume := hη.fun_mul htop
  refine ⟨hp.integrable_sq, ?_⟩
  have hi := integral_mono hp.integrable_sq (hη.integrable_sq.const_mul ((L : ℝ)^2)) (fun t ↦ ?_)
  · simpa only [integral_const_mul] using hi
  · have hsq : (difference r a t)^2 ≤ (L : ℝ)^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) L.coe_nonneg).mpr (abs_le hr a t)
    simpa only [mul_pow, mul_comm] using mul_le_mul_of_nonneg_left hsq (sq_nonneg (η t))

end SteklovLean.BoundaryLineLipschitzDifference

/-- info: 'SteklovLean.BoundaryLineLipschitzDifference.abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineLipschitzDifference.abs_le

/-- info: 'SteklovLean.BoundaryLineLipschitzDifference.integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineLipschitzDifference.integral_sq
