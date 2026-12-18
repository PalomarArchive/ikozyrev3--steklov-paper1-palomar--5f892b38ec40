module

public import SteklovLean.RegularEndPolarFlux

@[expose] public section

/-! # Quantitative errors in the actual polar conormal coefficients
These inequalities use the exact original metric coefficients. The rate
corollaries keep the height derivative estimates as explicit hypotheses.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace SteklovLean.RegularEndFluxCoefficientBounds
open RegularEndGraph RegularEndPolarFlux

private theorem scalar_radial_bound {r a b S : ℝ} (hr : 0 < r)
    (hSr : r ≤ S) (hSsq : S ^ 2 = r ^ 2 * (1 + a ^ 2) + b ^ 2) :
    |(r ^ 2 + b ^ 2) / S - r| ≤ r * a ^ 2 + b ^ 2 / r := by
  have hS : 0 < S := hr.trans_le hSr
  have hlow : r - S ≤ (r ^ 2 + b ^ 2) / S - r := by
    apply (mul_le_mul_iff_right₀ hS).mp
    field_simp
    nlinarith [sq_nonneg (S - r), sq_nonneg b]
  have hdiff : S - r ≤ r * a ^ 2 + b ^ 2 / r := by
    apply (mul_le_mul_iff_right₀ hr).mp
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hSr) hS.le]
  have hupp : (r ^ 2 + b ^ 2) / S ≤ (r ^ 2 + b ^ 2) / r :=
    div_le_div_of_nonneg_left (by positivity) hr hSr
  have hdiv : (r ^ 2 + b ^ 2) / r = r + b ^ 2 / r := by
    field_simp
  exact abs_le.mpr ⟨by linarith, by
    rw [hdiv] at hupp
    nlinarith [mul_nonneg hr.le (sq_nonneg a)]⟩

/-- Direct pointwise bounds for both actual conormal-length coefficients. -/
theorem coefficient_bounds (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) {r : ℝ}
    (hr : 0 < r) (θ : ℝ) :
    |radialCoefficient f' r θ - r| ≤
        r * (f' (polarRadial θ)) ^ 2 + (f' (polarAngular r θ)) ^ 2 / r ∧
      |angularCoefficient f' r θ| ≤ |f' (polarRadial θ) * f' (polarAngular r θ)| / r := by
  have hSr : r ≤ Real.sqrt (polarGraphMetricDet f' r θ) :=
    le_sqrt_graphPullbackMetric_polar_det f' r θ hr.le
  have hS : 0 < Real.sqrt (polarGraphMetricDet f' r θ) := hr.trans_le hSr
  have hSsq : Real.sqrt (polarGraphMetricDet f' r θ) ^ 2 =
      r ^ 2 * (1 + (f' (polarRadial θ)) ^ 2) + (f' (polarAngular r θ)) ^ 2 := by
    rw [Real.sq_sqrt (polarGraphMetricDet_pos f' hr θ).le,
      polarGraphMetricDet, graphPullbackMetric_polar_det]
  refine ⟨scalar_radial_bound hr hSr hSsq, ?_⟩
  rw [angularCoefficient, abs_div, abs_neg, abs_of_pos hS]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hr hSr

/-- The actual radial error is order `r⁻¹` and the mixed coefficient order `r⁻³`
when the stated original radial and angular height derivatives are order `r⁻¹`. -/
theorem coefficient_bounds_of_derivative_bounds (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ)
    {r K₁ K₂ : ℝ} (hr : 1 ≤ r) (hK₁ : 0 ≤ K₁) (_hK₂ : 0 ≤ K₂) (θ : ℝ)
    (h₁ : |f' (polarRadial θ)| ≤ K₁ / r)
    (h₂ : |f' (polarAngular r θ)| ≤ K₂ / r) :
    |radialCoefficient f' r θ - r| ≤ (K₁ ^ 2 + K₂ ^ 2) / r ∧
      |angularCoefficient f' r θ| ≤ K₁ * K₂ / r ^ 3 := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨hA, hB⟩ := coefficient_bounds f' hr₀ θ
  have h₁sq : (f' (polarRadial θ)) ^ 2 ≤ (K₁ / r) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂sq : (f' (polarAngular r θ)) ^ 2 ≤ (K₂ / r) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  refine ⟨hA.trans ?_, hB.trans ?_⟩
  · calc
      _ ≤ r * (K₁ / r) ^ 2 + (K₂ / r) ^ 2 / r := by gcongr
      _ = K₁ ^ 2 / r + K₂ ^ 2 / r ^ 3 := by field_simp
      _ ≤ K₁ ^ 2 / r + K₂ ^ 2 / r := by
        gcongr
        nlinarith [sq_nonneg (r - 1)]
      _ = _ := by ring
  · rw [abs_mul]
    calc
      _ ≤ ((K₁ / r) * (K₂ / r)) / r := by gcongr
      _ = _ := by field_simp

end SteklovLean.RegularEndFluxCoefficientBounds

/-- info: 'SteklovLean.RegularEndFluxCoefficientBounds.coefficient_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxCoefficientBounds.coefficient_bounds

/-- info: 'SteklovLean.RegularEndFluxCoefficientBounds.coefficient_bounds_of_derivative_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxCoefficientBounds.coefficient_bounds_of_derivative_bounds
