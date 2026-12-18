module

public import SteklovLean.CompactWeakSchwartz

@[expose] public section

/-! # Genuine compact weak divergence as a tempered distribution identity

Compact a.e. support extends the real weak identity to smooth tests without
compact support. Real and imaginary parts then identify the sum of the actual
tempered derivatives. No distributional identity is supplied as a premise.
-/

noncomputable section
open MeasureTheory Set Filter Function TemperedDistribution
open scoped ContDiff Topology SchwartzMap LineDeriv ENNReal BigOperators
namespace SteklovLean.CompactWeakDivergence
open CompactWeakSchwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integral_smooth {p : Fin 2 → E → ℝ} {q : E → ℝ} {v : Fin 2 → E}
    {K : Set E} (hK : IsCompact K)
    (hz : ∀ᵐ x, x ∉ K → (∀ i, p i x = 0) ∧ q x = 0)
    (H : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ∑ i, p i x * fderiv ℝ φ x (v i)) = -(∫ x, q x * φ x))
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, ∑ i, p i x * fderiv ℝ φ x (v i)) = -(∫ x, q x * φ x) := by
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
  let χ : ContDiffBump (0 : E) :=
    { rIn := r, rOut := r + 1, rIn_pos := hr, rIn_lt_rOut := by linarith }
  have he (x : E) (hx : x ∈ K) : (fun y ↦ χ y * φ y) =ᶠ[𝓝 x] φ := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (hKr hx)] with y hy
    simp only [Pi.one_apply] at hy
    rw [hy, one_mul]
  have hh := H (fun x ↦ χ x * φ x) (χ.contDiff.mul hφ) χ.hasCompactSupport.mul_right
  have hl : (∫ x, ∑ i, p i x * fderiv ℝ (fun y ↦ χ y * φ y) x (v i)) =
      ∫ x, ∑ i, p i x * fderiv ℝ φ x (v i) := by
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    by_cases hxK : x ∈ K
    · rw [(he x hxK).fderiv_eq]
    · simp only [(hx hxK).1, zero_mul, Finset.sum_const_zero]
  have hright : (∫ x, q x * (χ x * φ x)) = ∫ x, q x * φ x := by
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    by_cases hxK : x ∈ K
    · rw [(he x hxK).eq_of_nhds]
    · simp only [(hx hxK).2, zero_mul]
  rwa [hl, hright] at hh

/-- The real compact weak divergence identity gives the sum of genuine
tempered first derivatives, with the actual L2 source reading. -/
theorem sum_lineDeriv_complexDistribution
    {p : Fin 2 → E → ℝ} {q : E → ℝ} (v : Fin 2 → E) {K : Set E}
    (hp : ∀ i, MemLp (p i) 2 (volume : Measure E)) (hq : MemLp q 2 volume)
    (hK : IsCompact K) (hz : ∀ᵐ x, x ∉ K → (∀ i, p i x = 0) ∧ q x = 0)
    (H : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ∑ i, p i x * fderiv ℝ φ x (v i)) = -(∫ x, q x * φ x)) :
    (∑ i, ∂_{v i} (complexDistribution (hp i))) = complexDistribution hq := by
  ext φ
  have hi (i : Fin 2) : Integrable (fun x ↦ (∂_{v i} φ) x * (p i x : ℂ)) :=
    ((∂_{v i} φ).memLp 2 volume).integrable_mul (hp i).ofReal
  have hiq : Integrable (fun x ↦ φ x * (q x : ℂ)) :=
    (φ.memLp 2 volume).integrable_mul hq.ofReal
  have his : Integrable (fun x ↦ (∂_{v 0} φ) x * (p 0 x : ℂ) +
      (∂_{v 1} φ) x * (p 1 x : ℂ)) := (hi 0).add (hi 1)
  simp only [Fin.sum_univ_two, add_apply, TemperedDistribution.lineDerivOp_apply_apply,
    complexDistribution_apply, neg_apply, neg_mul, integral_neg]
  rw [← neg_add, ← integral_add (hi 0) (hi 1)]
  apply Complex.ext
  · change -(Complex.reCLM (∫ x, (∂_{v 0} φ) x * (p 0 x : ℂ) +
      (∂_{v 1} φ) x * (p 1 x : ℂ))) = Complex.reCLM (∫ x, φ x * (q x : ℂ))
    rw [← Complex.reCLM.integral_comp_comm his, ← Complex.reCLM.integral_comp_comm hiq]
    have hh := integral_smooth hK hz H (φ := fun x ↦ (φ x).re)
      (Complex.reCLM.contDiff.comp φ.smooth')
    have hd (x : E) (i : Fin 2) : fderiv ℝ (fun y ↦ (φ y).re) x (v i) =
        ((∂_{v i} φ) x).re := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact congrArg (fun D : E →L[ℝ] ℝ ↦ D (v i))
        (Complex.reCLM.hasFDerivAt.comp x (φ.hasFDerivAt x)).fderiv
    simpa only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Fin.sum_univ_two, hd, mul_comm,
      neg_neg] using congrArg Neg.neg hh
  · change -(Complex.imCLM (∫ x, (∂_{v 0} φ) x * (p 0 x : ℂ) +
      (∂_{v 1} φ) x * (p 1 x : ℂ))) = Complex.imCLM (∫ x, φ x * (q x : ℂ))
    rw [← Complex.imCLM.integral_comp_comm his, ← Complex.imCLM.integral_comp_comm hiq]
    have hh := integral_smooth hK hz H (φ := fun x ↦ (φ x).im)
      (Complex.imCLM.contDiff.comp φ.smooth')
    have hd (x : E) (i : Fin 2) : fderiv ℝ (fun y ↦ (φ y).im) x (v i) =
        ((∂_{v i} φ) x).im := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact congrArg (fun D : E →L[ℝ] ℝ ↦ D (v i))
        (Complex.imCLM.hasFDerivAt.comp x (φ.hasFDerivAt x)).fderiv
    simpa only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, zero_add, add_zero, Fin.sum_univ_two, hd,
      mul_comm, neg_neg] using congrArg Neg.neg hh

end SteklovLean.CompactWeakDivergence

/-- info: 'SteklovLean.CompactWeakDivergence.sum_lineDeriv_complexDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeakDivergence.sum_lineDeriv_complexDistribution
