module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! # Bounded height on finite exterior annuli

A bounded gradient outside a positive radius bounds the height on every
finite radial strip, including points arbitrarily close to the inner radius.
The comparison goes outward along the same ray to one compact sphere.
-/
noncomputable section
open Set Metric
open scoped ContDiff
namespace SteklovLean.ExteriorBoundedGradientHeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A radial segment directed outward stays in the exterior domain, so the
ordinary mean value estimate applies without crossing the excluded disk. -/
theorem norm_sub_le_radial {f : E → ℝ} {R C : ℝ}
    (hf : ContDiffOn ℝ 1 f {x | R < ‖x‖})
    (hbound : ∀ x, R < ‖x‖ → ‖fderiv ℝ f x‖ ≤ C)
    {x : E} (hx : R < ‖x‖) {t : ℝ} (ht : 1 ≤ t) :
    ‖f (t • x) - f x‖ ≤ C * ‖t • x - x‖ := by
  have hseg : segment ℝ x (t • x) ⊆ {z | R < ‖z‖} := by
    intro z hz
    rw [segment_eq_image] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    change R < ‖(1 - s) • x + s • (t • x)‖
    have hcoeff : 1 ≤ 1 - s + s * t := by nlinarith [hs.1]
    have heq : (1 - s) • x + s • (t • x) = (1 - s + s * t) • x := by
      rw [smul_smul, add_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact hx.trans_le (by nlinarith [norm_nonneg x])
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ ((hf z (hseg hz)).contDiffAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (hseg hz))).differentiableAt
        (by norm_num))
    (fun z hz ↦ hbound z (hseg hz)) (convex_segment x (t • x))
    (left_mem_segment ℝ x (t • x)) (right_mem_segment ℝ x (t • x))

/-- Bounded gradient controls the entire finite exterior strip, even though
the strip need not be a compact subset of the exterior domain. -/
theorem exists_height_bound [ProperSpace E] {f : E → ℝ} {R C S : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ 1 f {x | R < ‖x‖})
    (hbound : ∀ x, R < ‖x‖ → ‖fderiv ℝ f x‖ ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, R < ‖x‖ → ‖x‖ ≤ S → |f x| ≤ B := by
  let T := max S (R + 1)
  have hRT : R < T := by dsimp [T]; linarith [le_max_right S (R + 1)]
  have hT : 0 ≤ T := (hR.trans hRT).le
  have hcont : ContinuousOn f (sphere (0 : E) T) :=
    hf.continuousOn.mono (by
      intro x hx
      simp only [mem_sphere, dist_zero_right] at hx
      change R < ‖x‖
      rwa [hx])
  obtain ⟨B₀, hB₀⟩ := (isCompact_sphere (0 : E) T).bddAbove_image hcont.norm
  refine ⟨max B₀ 0 + C * (2 * T), by positivity, ?_⟩
  intro x hx hS
  have hxpos : 0 < ‖x‖ := hR.trans hx
  have hxT : ‖x‖ ≤ T := hS.trans (le_max_left S (R + 1))
  let t := T / ‖x‖
  have ht : 1 ≤ t := (le_div_iff₀ hxpos).mpr (by simpa using hxT)
  have hty : ‖t • x‖ = T := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by dsimp [t]; positivity)]
    exact div_mul_cancel₀ T hxpos.ne'
  have hfy : ‖f (t • x)‖ ≤ max B₀ 0 := by
    apply (hB₀ (mem_image_of_mem (fun x ↦ ‖f x‖) ?_)).trans (le_max_left _ _)
    simpa only [mem_sphere, dist_zero_right] using hty
  have hd : ‖t • x - x‖ ≤ 2 * T := by
    calc
      ‖t • x - x‖ ≤ ‖t • x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ 2 * T := by rw [hty]; linarith
  have hdiff := norm_sub_le_radial hf hbound hx ht
  rw [← Real.norm_eq_abs]
  calc
    ‖f x‖ ≤ ‖f (t • x)‖ + ‖f (t • x) - f x‖ := by
      simpa [norm_sub_rev] using norm_le_norm_add_norm_sub (f (t • x)) (f x)
    _ ≤ max B₀ 0 + C * (2 * T) :=
      add_le_add hfy (hdiff.trans (mul_le_mul_of_nonneg_left hd hC))

end SteklovLean.ExteriorBoundedGradientHeight

/-- info: 'SteklovLean.ExteriorBoundedGradientHeight.norm_sub_le_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorBoundedGradientHeight.norm_sub_le_radial

/-- info: 'SteklovLean.ExteriorBoundedGradientHeight.exists_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorBoundedGradientHeight.exists_height_bound
