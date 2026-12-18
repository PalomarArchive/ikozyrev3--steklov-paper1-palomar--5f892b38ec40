module

public import SteklovLean.BoundaryLineHalfEnergy

@[expose] public section

/-!
# Localization of the real-line half-order energy

A Lipschitz cutoff controls pairs both inside and outside its compact buffer.
The ambient measure is kept explicit: the estimate below is useful on a
finite parameter window and does not discard the mixed pairs.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology

namespace SteklovLean.BoundaryLineHalfEnergyLocalization

open BoundaryLineHalfEnergy

/-- The nonnegative L² energy, defined without a finiteness premise. -/
def squareIntegral (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ

private theorem kernel_swap (f : ℝ → ℝ) (s t : ℝ) : kernel f (s, t) = kernel f (t, s) := by
  simp only [kernel, norm_sub_rev (f s), dist_comm s]

private theorem kernel_mul_le {χ : ℝ → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ)
    {B : ℝ} (f : ℝ → ℝ) (s t : ℝ) (hB : ‖χ s‖ ≤ B) :
    kernel (fun x ↦ χ x * f x) (s, t) ≤
      2 * B ^ 2 * kernel f (s, t) + 2 * (L : ℝ) ^ 2 * ‖f t‖ ^ 2 := by
  have hdiff : ‖χ s - χ t‖ ≤ (L : ℝ) * dist s t := by
    simpa only [dist_eq_norm] using hχ.dist_le_mul s t
  have hn : ‖χ s * f s - χ t * f t‖ ≤
      B * ‖f s - f t‖ + (L : ℝ) * dist s t * ‖f t‖ := by
    calc
      _ = ‖χ s * (f s - f t) + (χ s - χ t) * f t‖ := by congr 1; ring
      _ ≤ ‖χ s * (f s - f t)‖ + ‖(χ s - χ t) * f t‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
  have hsq : ‖χ s * f s - χ t * f t‖ ^ 2 ≤
      2 * B ^ 2 * ‖f s - f t‖ ^ 2 + 2 * (L : ℝ) ^ 2 * dist s t ^ 2 * ‖f t‖ ^ 2 := by
    have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (B * ‖f s - f t‖ - (L : ℝ) * dist s t * ‖f t‖)]
  by_cases hst : s = t
  · subst t
    simp only [kernel, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_div, mul_zero, zero_add]
    positivity
  · have hd : dist s t ≠ 0 := dist_ne_zero.mpr hst
    calc
      _ ≤ (2 * B ^ 2 * ‖f s - f t‖ ^ 2 +
          2 * (L : ℝ) ^ 2 * dist s t ^ 2 * ‖f t‖ ^ 2) / dist s t ^ 2 :=
        div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = _ := by dsimp only [kernel]; field_simp [hd]

/-- A cutoff controls the full kernel, including pairs with one point
outside the buffer. The local energy term uses only K × K. -/
theorem kernel_mul_indicator_le {K : Set ℝ} {χ : ℝ → ℝ} {L : ℝ≥0}
    (hχ : LipschitzWith L χ) {B : ℝ} (hB : ∀ x ∈ K, ‖χ x‖ ≤ B)
    (hzero : ∀ x ∉ K, χ x = 0) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    kernel (fun x ↦ χ x * K.indicator f x) p ≤
      2 * B ^ 2 * (K ×ˢ K).indicator (kernel f) p +
        2 * (L : ℝ) ^ 2 * (‖K.indicator f p.1‖ ^ 2 + ‖K.indicator f p.2‖ ^ 2) := by
  classical
  rcases p with ⟨s, t⟩
  by_cases hs : s ∈ K <;> by_cases ht : t ∈ K
  · have H := kernel_mul_le hχ (K.indicator f) s t (hB s hs)
    have he : kernel (K.indicator f) (s, t) = kernel f (s, t) := by
      simp only [kernel, indicator_of_mem hs, indicator_of_mem ht]
    rw [he] at H
    simp only [indicator_of_mem (show (s, t) ∈ K ×ˢ K from ⟨hs, ht⟩)]
    apply H.trans
    have H' : ‖K.indicator f t‖ ^ 2 ≤ ‖K.indicator f s‖ ^ 2 + ‖K.indicator f t‖ ^ 2 :=
      le_add_of_nonneg_left (sq_nonneg _)
    have h0 : 0 ≤ 2 * (L : ℝ) ^ 2 := by positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left H' h0)
  · have H := kernel_mul_le hχ (B := 0) (K.indicator f) t s (by simp [hzero t ht])
    rw [kernel_swap _ t s] at H
    simpa only [indicator_of_notMem (show (s, t) ∉ K ×ˢ K from fun h ↦ ht h.2),
      indicator_of_notMem ht, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, zero_add, add_zero] using H
  · have H := kernel_mul_le hχ (B := 0) (K.indicator f) s t (by simp [hzero s hs])
    simpa only [indicator_of_notMem (show (s, t) ∉ K ×ˢ K from fun h ↦ hs h.1),
      indicator_of_notMem hs, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, zero_add] using H
  · simp only [kernel, indicator_of_notMem hs, indicator_of_notMem ht, mul_zero, sub_self,
      norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      indicator_of_notMem (show (s, t) ∉ K ×ˢ K from fun h ↦ hs h.1), zero_add, mul_zero, le_refl]

private theorem squareIntegral_indicator {μ : Measure ℝ} {K : Set ℝ}
    (hK : MeasurableSet K) (f : ℝ → ℝ) :
    squareIntegral μ (K.indicator f) = squareIntegral (μ.restrict K) f := by
  classical
  unfold squareIntegral
  have he : (fun x ↦ ENNReal.ofReal (‖K.indicator f x‖ ^ 2)) =
      K.indicator (fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2)) := by
    funext x
    by_cases hx : x ∈ K <;> simp [hx]
  rw [he, lintegral_indicator hK]

/-- Localization on an ambient measure controls all pairs. When that measure
is finite, the error is a finite constant times the L² energy on K. -/
theorem energy_mul_indicator_le {μ : Measure ℝ} [SFinite μ] {K : Set ℝ}
    (hK : MeasurableSet K) {χ : ℝ → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ)
    {B : ℝ} (hB : ∀ x ∈ K, ‖χ x‖ ≤ B) (hzero : ∀ x ∉ K, χ x = 0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    energy μ (fun x ↦ χ x * K.indicator f x) ≤
      ENNReal.ofReal (2 * B ^ 2) * energy (μ.restrict K) f +
        ENNReal.ofReal (2 * (L : ℝ) ^ 2) *
          (squareIntegral (μ.restrict K) f * μ univ + μ univ * squareIntegral (μ.restrict K) f) := by
  classical
  let q : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖K.indicator f x‖ ^ 2)
  let k : ℝ × ℝ → ℝ≥0∞ := (K ×ˢ K).indicator (fun p ↦ ENNReal.ofReal (kernel f p))
  have hq : Measurable q := ENNReal.measurable_ofReal.comp ((hf.indicator hK).norm.pow_const 2)
  have hk : Measurable k := (ENNReal.measurable_ofReal.comp (measurable_kernel hf)).indicator
    (hK.prod hK)
  have hki : (∫⁻ p, k p ∂μ.prod μ) = energy (μ.restrict K) f := by
    dsimp only [k, energy]
    rw [lintegral_indicator (hK.prod hK), ← Measure.prod_restrict]
  have hfst : (∫⁻ p : ℝ × ℝ, q p.1 ∂μ.prod μ) = squareIntegral (μ.restrict K) f * μ univ := by
    rw [← squareIntegral_indicator (μ := μ) hK f]
    simpa only [mul_one, lintegral_one, squareIntegral, q] using
      (lintegral_prod_mul (μ := μ) (ν := μ) hq.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable)
  have hsnd : (∫⁻ p : ℝ × ℝ, q p.2 ∂μ.prod μ) = μ univ * squareIntegral (μ.restrict K) f := by
    rw [← squareIntegral_indicator (μ := μ) hK f]
    simpa only [one_mul, lintegral_one, squareIntegral, q] using
      (lintegral_prod_mul (μ := μ) (ν := μ) (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hq.aemeasurable)
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (2 * B ^ 2) * k p +
        ENNReal.ofReal (2 * (L : ℝ) ^ 2) * (q p.1 + q p.2) ∂μ.prod μ := by
      apply lintegral_mono
      intro p
      have H := ENNReal.ofReal_le_ofReal (kernel_mul_indicator_le hχ hB hzero f p)
      have hk0 : 0 ≤ (K ×ˢ K).indicator (kernel f) p := by
        by_cases hp : p ∈ K ×ˢ K
        · simp only [indicator_of_mem hp]; exact kernel_nonneg f p
        · simp only [indicator_of_notMem hp, le_refl]
      have he : ENNReal.ofReal ((K ×ˢ K).indicator (kernel f) p) = k p := by
        by_cases hp : p ∈ K ×ˢ K <;> simp [k, hp]
      rwa [ENNReal.ofReal_add (mul_nonneg (by positivity) hk0) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B ^ 2),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (L : ℝ) ^ 2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), he] at H
    _ = _ := by
      have hck : Measurable (fun p ↦ ENNReal.ofReal (2 * B ^ 2) * k p) := measurable_const.mul hk
      have hqf : Measurable (fun p : ℝ × ℝ ↦ q p.1) := hq.comp measurable_fst
      have hqs : Measurable (fun p : ℝ × ℝ ↦ q p.1 + q p.2) :=
        hqf.add (hq.comp measurable_snd)
      rw [lintegral_add_left hck, lintegral_const_mul _ hk,
        lintegral_const_mul _ hqs, lintegral_add_left hqf, hki, hfst, hsnd]

end SteklovLean.BoundaryLineHalfEnergyLocalization

section AxiomCheck

/-- info: 'SteklovLean.BoundaryLineHalfEnergyLocalization.squareIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineHalfEnergyLocalization.squareIntegral

/-- info: 'SteklovLean.BoundaryLineHalfEnergyLocalization.kernel_mul_indicator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineHalfEnergyLocalization.kernel_mul_indicator_le

/-- info: 'SteklovLean.BoundaryLineHalfEnergyLocalization.energy_mul_indicator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineHalfEnergyLocalization.energy_mul_indicator_le

end AxiomCheck
