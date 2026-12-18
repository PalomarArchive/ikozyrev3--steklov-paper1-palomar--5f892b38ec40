module

public import SteklovLean.PolarIteratedDerivatives

@[expose] public section

/-! # All mixed physical polar derivatives of a vanishing analytic correction

For an actual analytic function with zero first jet, every mixed derivative
of its reciprocal polar reading decays quadratically. Each radial derivative
adds one inverse radius and each angular derivative preserves the order.
-/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace SteklovLean.PolarAnalyticDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open PolarAnalyticOperators PolarReciprocalCoordinate PolarIteratedDerivatives

/-- Literal mixed partial derivative: angular derivatives, then radial ones. -/
def mixed (f : ℂ → E) (k ℓ : ℕ) (r φ : ℝ) : E :=
  iteratedDeriv k (fun s ↦ iteratedDeriv ℓ (fun θ ↦ f (reciprocal s θ)) φ) r

/-- The actual mixed derivative equals the analytic coefficient produced by
the vector-field recursions and the explicit inverse-radius power. -/
theorem mixed_identity {f : ℂ → E} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℝ f (ball 0 R)) (hf0 : f 0 = 0)
    (hd : HasFDerivAt f (0 : ℂ →L[ℝ] E) 0) (k ℓ : ℕ) {r : ℝ}
    (hr : 0 < r) (hrR : r⁻¹ < R) (φ : ℝ) :
    mixed f k ℓ r φ = (r⁻¹) ^ k • radialIter k (angularIter ℓ f) (reciprocal r φ) := by
  have he : (fun s ↦ iteratedDeriv ℓ (fun θ ↦ f (reciprocal s θ)) φ) =ᶠ[𝓝 r]
      (fun s ↦ angularIter ℓ f (reciprocal s φ)) := by
    filter_upwards [Ioi_mem_nhds hr,
      (continuousAt_inv₀ hr.ne').preimage_mem_nhds (Iio_mem_nhds hrR)] with s hs hsR
    exact angular_identity hR hf hf0 hd ℓ hs hsR φ
  rw [mixed, he.iteratedDeriv_eq k]
  have hA := angular_regular hR hf hf0 hd ℓ
  exact radial_identity hR hA.1 hA.2.1 hA.2.2 k hr hrR φ

/-- On a single physical radial tail, every actual mixed derivative has its
required decay, with constants uniform in the full physical angle. -/
theorem exists_mixed_bound {f : ℂ → E} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℝ f (ball 0 R)) (hf0 : f 0 = 0)
    (hd : HasFDerivAt f (0 : ℂ →L[ℝ] E) 0) (k ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → 2 / R < r → ∀ φ : ℝ,
      ‖mixed f k ℓ r φ‖ ≤ C / r ^ (k + 2) := by
  have hA := angular_regular hR hf hf0 hd ℓ
  have hB := radial_regular hR hA.1 hA.2.1 hA.2.2 k
  obtain ⟨C, hC, hc⟩ := AnalyticZeroJetBounds.exists_quadratic_bound hB.1 hB.2.1 hB.2.2.fderiv
    (half_pos hR) (half_lt_self hR)
  refine ⟨C, hC, ?_⟩
  intro r hr hfar φ
  have hsmall : r⁻¹ < R / 2 := (inv_lt_comm₀ hr (half_pos hR)).mpr (by simpa only [inv_div] using hfar)
  have hξ : reciprocal r φ ∈ closedBall 0 (R / 2) := by
    simpa only [mem_closedBall, dist_zero_right, norm_reciprocal hr] using hsmall.le
  rw [mixed_identity hR hf hf0 hd k ℓ hr (hsmall.trans (half_lt_self hR)) φ]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) k)]
  calc
    _ ≤ (r⁻¹) ^ k * (C * ‖reciprocal r φ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hc _ hξ).1 (pow_nonneg (inv_nonneg.mpr hr.le) k)
    _ = C / r ^ (k + 2) := by
      rw [norm_reciprocal hr]
      simp only [div_eq_mul_inv, pow_add, mul_inv, inv_pow]
      ring

end SteklovLean.PolarAnalyticDecay

/-- info: 'SteklovLean.PolarAnalyticDecay.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarAnalyticDecay.mixed

/-- info: 'SteklovLean.PolarAnalyticDecay.mixed_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarAnalyticDecay.mixed_identity

/-- info: 'SteklovLean.PolarAnalyticDecay.exists_mixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarAnalyticDecay.exists_mixed_bound
