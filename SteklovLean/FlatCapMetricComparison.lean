module

public import SteklovLean.FlatCapClosedMetric

@[expose] public section

/-!
# Exact pointwise comparison for the Cartesian cap metric

The angular anisotropy is the only non-Euclidean eigenvalue of the metric.
The inequalities below keep the actual angular coefficient, so they apply
to the variable outer collar as well as the flat centre.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace SteklovLean.FlatCapMetricComparison

open FlatCapCartesianTensor FlatCapCartesianAnisotropy
open FlatCapFullWarping FlatCapClosedMetric

theorem metricInner_lower_euclidean (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x v : Plane) :
    min 1 ((cartesianAnisotropy φ c x) ^ 2) * radiusSq v ≤
      metricInner φ c x v v := by
  by_cases hx : x = 0
  · simp [metricInner_apply, metricValue, hx, cartesianAnisotropy,
      euclideanDot_self]
  · rw [metricInner_apply, metricValue_self_eq φ c hx]
    have hr : 0 < radiusSq x := radiusSq_pos hx
    have hid := radial_angular_identity x v
    have hrad : 0 ≤ radialNumerator x v ^ 2 := sq_nonneg _
    have hang : 0 ≤ angularNumerator x v ^ 2 := sq_nonneg _
    have hmin1 : min 1 ((cartesianAnisotropy φ c x) ^ 2) ≤ 1 := min_le_left _ _
    have hminK : min 1 ((cartesianAnisotropy φ c x) ^ 2) ≤
        (cartesianAnisotropy φ c x) ^ 2 := min_le_right _ _
    apply (le_div_iff₀ hr).mpr
    nlinarith

theorem metricInner_upper_euclidean (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x v : Plane) :
    metricInner φ c x v v ≤
      max 1 ((cartesianAnisotropy φ c x) ^ 2) * radiusSq v := by
  by_cases hx : x = 0
  · simp [metricInner_apply, metricValue, hx, cartesianAnisotropy,
      euclideanDot_self]
  · rw [metricInner_apply, metricValue_self_eq φ c hx]
    have hr : 0 < radiusSq x := radiusSq_pos hx
    have hid := radial_angular_identity x v
    have hrad : 0 ≤ radialNumerator x v ^ 2 := sq_nonneg _
    have hang : 0 ≤ angularNumerator x v ^ 2 := sq_nonneg _
    have hmax1 : 1 ≤ max 1 ((cartesianAnisotropy φ c x) ^ 2) := le_max_left _ _
    have hmaxK : (cartesianAnisotropy φ c x) ^ 2 ≤
        max 1 ((cartesianAnisotropy φ c x) ^ 2) := le_max_right _ _
    apply (div_le_iff₀ hr).mpr
    nlinarith

/-- Compactness of the genuine closed cap turns the exact pointwise
comparison into one uniform ellipticity pair for all base points and all
Cartesian tangent vectors. -/
theorem exists_uniform_closed_cap_bounds {φ : ℝ × ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hφsmooth : ContDiff ℝ ∞ φ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ))
    (hφpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u, θ)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ x : Plane, ‖x‖ ≤ outerRadius c → ∀ v : Plane,
        m * radiusSq v ≤ metricInner φ c x v v ∧
          metricInner φ c x v v ≤ M * radiusSq v := by
  let K : Set Plane := Metric.closedBall 0 (outerRadius c)
  let k : Plane → ℝ := fun x => (cartesianAnisotropy φ c x) ^ 2
  let lo : Plane → ℝ := fun x => min 1 (k x)
  let hi : Plane → ℝ := fun x => max 1 (k x)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hR : 0 < outerRadius c := by unfold outerRadius; linarith
  have hKn : K.Nonempty := ⟨0, by simp [K, hR.le]⟩
  have hk : Continuous k :=
    (contDiff_cartesianAnisotropy φ c hc hφsmooth hper).continuous.pow 2
  have hlo : Continuous lo := continuous_const.min hk
  have hhi : Continuous hi := continuous_const.max hk
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKn hlo.continuousOn
  obtain ⟨x₁, hx₁, hmax⟩ := hK.exists_isMaxOn hKn hhi.continuousOn
  refine ⟨lo x₀, hi x₁, ?_, ?_, ?_⟩
  · have hpos : 0 < cartesianAnisotropy φ c x₀ :=
      cartesianAnisotropy_pos_on_closed_cap hc hφpos
        (by simpa [K, Metric.mem_closedBall] using hx₀)
    exact lt_min (by norm_num) (sq_pos_of_pos hpos)
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  · intro x hx v
    have hxK : x ∈ K := by simpa [K, Metric.mem_closedBall] using hx
    have hrad : 0 ≤ radiusSq v := by
      rw [← norm_sq_eq_radiusSq]
      exact sq_nonneg _
    have hleft : lo x₀ ≤ lo x := hmin hxK
    have hright : hi x ≤ hi x₁ := hmax hxK
    constructor
    · exact (mul_le_mul_of_nonneg_right hleft hrad).trans
        (metricInner_lower_euclidean φ c x v)
    · exact (metricInner_upper_euclidean φ c x v).trans
        (mul_le_mul_of_nonneg_right hright hrad)

end SteklovLean.FlatCapMetricComparison

/-- info: 'SteklovLean.FlatCapMetricComparison.metricInner_lower_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapMetricComparison.metricInner_lower_euclidean

/-- info: 'SteklovLean.FlatCapMetricComparison.metricInner_upper_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapMetricComparison.metricInner_upper_euclidean

/-- info: 'SteklovLean.FlatCapMetricComparison.exists_uniform_closed_cap_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapMetricComparison.exists_uniform_closed_cap_bounds
