module

public import SteklovLean.FlatCapFermiSeamChart

@[expose] public section

/-!
# Nondegeneracy of the cap metric at the attachment circle

The outer boundary circle belongs to the attached closed disk. The existing
open-cap positivity theorem does not cover it, so positivity there is derived
directly from the original Fermi coefficient at the seam.
-/

noncomputable section
set_option autoImplicit false
open Set

namespace SteklovLean.FlatCapClosedMetric

open FlatCapCartesianTensor FlatCapCartesianAnisotropy FlatCapFullWarping
open PolarCoverGeometry

/-- The Cartesian angular scale stays positive up to and including the
actual outer attachment circle, without a roundness assumption. -/
theorem cartesianAnisotropy_pos_on_closed_cap {φ : ℝ × ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hφ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u, θ))
    {x : Plane} (hxR : ‖x‖ ≤ outerRadius c) :
    0 < cartesianAnisotropy φ c x := by
  rcases hxR.lt_or_eq with hlt | heq
  · exact cartesianAnisotropy_pos_on_cap hc hφ hlt
  · by_cases hx0 : x = 0
    · simp [cartesianAnisotropy, hx0]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hcoeff : 0 < radialCoefficient φ c (‖x‖, (polarLift x).2) := by
        rw [heq, radialCoefficient_outer_seam]
        exact hφ 0 ⟨le_rfl, zero_le_one⟩ (polarLift x).2
      simp only [cartesianAnisotropy, hx0, ↓reduceIte,
        polarDescend, ratioCover, polarLift]
      exact div_pos hcoeff hn

/-- The full Cartesian cap metric is positive definite also at the outer
boundary; the centre is included by its Euclidean definition. -/
theorem metricInner_pos_on_closed_cap {φ : ℝ × ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hφ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u, θ))
    {x : Plane} (hxR : ‖x‖ ≤ outerRadius c)
    {v : Plane} (hv : v ≠ 0) :
    0 < metricInner φ c x v v := by
  by_cases hx : x = 0
  · simp only [metricInner_apply, metricValue, hx, ↓reduceIte,
      euclideanDot_self]
    exact radiusSq_pos hv
  · rw [metricInner_apply, metricValue_self_eq φ c hx]
    have hr : 0 < radiusSq x := radiusSq_pos hx
    have hk : 0 < cartesianAnisotropy φ c x :=
      cartesianAnisotropy_pos_on_closed_cap hc hφ hxR
    have hsum : 0 < radialNumerator x v ^ 2 +
        angularNumerator x v ^ 2 := by
      rw [radial_angular_identity]
      exact mul_pos hr (radiusSq_pos hv)
    apply div_pos _ hr
    by_cases hrad : radialNumerator x v = 0
    · have hang : angularNumerator x v ≠ 0 := by
        intro ha
        simp [hrad, ha] at hsum
      have hp : 0 < (cartesianAnisotropy φ c x) ^ 2 *
          angularNumerator x v ^ 2 :=
        mul_pos (sq_pos_of_ne_zero hk.ne') (sq_pos_of_ne_zero hang)
      nlinarith
    · have hp : 0 < radialNumerator x v ^ 2 := sq_pos_of_ne_zero hrad
      have hn : 0 ≤ (cartesianAnisotropy φ c x) ^ 2 *
          angularNumerator x v ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith

end SteklovLean.FlatCapClosedMetric

/-- info: 'SteklovLean.FlatCapClosedMetric.metricInner_pos_on_closed_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapClosedMetric.metricInner_pos_on_closed_cap
