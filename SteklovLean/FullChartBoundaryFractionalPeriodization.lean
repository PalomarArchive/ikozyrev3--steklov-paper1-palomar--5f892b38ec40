module

public import SteklovLean.BoundaryRealHalfEnergyRecognition
public import SteklovLean.FullChartBoundaryHalfEnergyPullback

@[expose] public section

/-!
# Periodized fractional energy of the actual boundary pullback

Compact geometry chooses a genuine periodization scale with a support margin.
The full normalized circle energy, including both arcs and its L² term, is
then controlled by the source energies on the actual image of the overlap.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace SteklovLean.FullChartBoundaryFractionalPeriodization

open FullChartBoundaryTransition FullChartBoundaryHalfEnergyPullback
open BoundaryLineHalfEnergy BoundaryLineHalfEnergyLocalization
open BoundaryLinePeriodization BoundaryHalfEnergyPeriodization BoundaryRealL2

private theorem squareIntegral_cutoff_le {μ : Measure ℝ} {K : Set ℝ} (hK : MeasurableSet K)
    {χ : ℝ → ℝ} {A : ℝ} (hA : ∀ x ∈ K, ‖χ x‖ ≤ A)
    (hzero : ∀ x ∉ K, χ x = 0) (f : ℝ → ℝ) :
    squareIntegral μ (fun x ↦ χ x * f x) ≤
      ENNReal.ofReal (A ^ 2) * squareIntegral (μ.restrict K) f := by
  classical
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (A ^ 2) * K.indicator (fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2)) x ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hA x hx) 2)) bot_le
      · simp only [hzero x hx, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0),
          ENNReal.ofReal_zero, indicator_of_notMem hx, mul_zero, le_refl]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hK]
      rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ overlap e z c d)

include hz hK hKU in
private theorem measurable_localized_pullback {χ : ℝ → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ)
    (hzero : ∀ x ∉ K, χ x = 0) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ χ x * f (transition e z w c d x)) := by
  classical
  let φ : ℝ → ℝ := K.piecewise (transition e z w c d) 0
  have hm : Measurable φ :=
    (show ContinuousOn (transition e z w c d) K from fun t ht ↦
      (contDiffAt_transition e z w c d hz (hKU ht)).continuousAt.continuousWithinAt).measurable_piecewise
      continuous_zero.continuousOn hK.measurableSet
  have he : (fun x ↦ χ x * f (transition e z w c d x)) = (fun x ↦ χ x * f (φ x)) := by
    funext x
    by_cases hx : x ∈ K
    · simp only [φ, piecewise_eq_of_mem K _ _ hx]
    · simp only [hzero x hx, zero_mul]
  rw [he]
  exact hχ.continuous.measurable.mul (hf.comp hm)

include hz hw hK hKU in
/-- Every prescribed positive scale with the geometric support margin
supports the full periodized fractional estimate, uniformly in the input. -/
theorem exists_periodized_energy_bounds_of_scale {scale : ℝ} (hscale : 0 < scale)
    (hmid : ∀ x ∈ K, |x| < scale * Real.pi / 2) :
      ∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ →
        ∀ {A : ℝ}, (∀ x ∈ K, ‖χ x‖ ≤ A) → (∀ x ∉ K, χ x = 0) →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → ℝ, Measurable f →
      circleEnergy (fun θ ↦ χ (parameter scale θ) * f (transition e z w c d (parameter scale θ))) +
          (∫⁻ θ, ENNReal.ofReal (‖χ (parameter scale θ) *
            f (transition e z w c d (parameter scale θ))‖ ^ 2) ∂CircleMeasure) ≤
        ENNReal.ofReal C * (energy (volume.restrict (transition e z w c d '' K)) f +
          squareIntegral (volume.restrict (transition e z w c d '' K)) f) := by
  classical
  let I : Set ℝ := Icc (-scale * Real.pi) (scale * Real.pi)
  have hKI : K ⊆ I := by
    intro x hx
    have H := abs_lt.mp (hmid x hx)
    change -scale * Real.pi ≤ x ∧ x ≤ scale * Real.pi
    constructor <;> nlinarith [mul_pos hscale Real.pi_pos]
  intro χ L hχ A hA hzero
  obtain ⟨D, _, hD⟩ := exists_localized_energy_bound e z w c d hz hw hK hKU isCompact_Icc hKI hχ hA hzero
  obtain ⟨B, _, hB⟩ := exists_squareIntegral_comp_bound e z w c d hz hw hK hKU
  let ν : Measure ℝ := volume.restrict (transition e z w c d '' K)
  let β : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi * scale)⁻¹)
  let α : ℝ≥0∞ := ENNReal.ofReal (scale ^ 2) * (β * β)
  let γ : ℝ≥0∞ := ENNReal.ofReal (2 / (Real.pi / 2) ^ 2)
  let Q : ℝ≥0∞ := ENNReal.ofReal (A ^ 2) * ENNReal.ofReal B
  let X : ℝ≥0∞ := α * ENNReal.ofReal D
  let Y : ℝ≥0∞ := (γ * (β + β) + β) * Q
  have hβ : β < (∞ : ℝ≥0∞) := ENNReal.ofReal_lt_top
  have hα : α < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hβ hβ)
  have hγ : γ < (∞ : ℝ≥0∞) := ENNReal.ofReal_lt_top
  have hQ : Q < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hX : X < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top hα ENNReal.ofReal_lt_top
  have hY : Y < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hγ (ENNReal.add_lt_top.mpr ⟨hβ, hβ⟩), hβ⟩) hQ
  have hXY : X + Y < (∞ : ℝ≥0∞) := ENNReal.add_lt_top.mpr ⟨hX, hY⟩
  refine ⟨(X + Y).toReal, ENNReal.toReal_nonneg, fun f hf ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hXY.ne]
  let u : ℝ → ℝ := fun x ↦ χ x * f (transition e z w c d x)
  have hu : Measurable u := measurable_localized_pullback e z w c d hz hK hKU hχ hzero hf
  have hu0 : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), t ∉ Icc (Real.pi / 2) (2 * Real.pi - Real.pi / 2) →
      u (scale * (t - Real.pi)) = 0 := by
    intro t _ ht
    have hnot : scale * (t - Real.pi) ∉ K := by
      intro hx
      have H := abs_lt.mp (hmid _ hx)
      apply ht
      constructor <;> apply (mul_le_mul_iff_left₀ hscale).mp <;> nlinarith [H.1, H.2]
    simp only [u, hzero _ hnot, zero_mul]
  have hperiod := circleEnergy_periodize_le hscale (by positivity : 0 < Real.pi / 2) hu hu0
  have hsquare : squareIntegral (volume.restrict I) u ≤ Q * squareIntegral ν f := by
    have H := squareIntegral_cutoff_le (μ := volume.restrict I) hK.measurableSet hA hzero
      (f ∘ transition e z w c d)
    rw [Measure.restrict_restrict_of_subset hKI] at H
    calc
      _ ≤ _ := H
      _ ≤ ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal B * squareIntegral ν f) := by gcongr; exact hB f hf
      _ = _ := by rw [← mul_assoc]
  have hl2 : (∫⁻ θ, ENNReal.ofReal (‖u (parameter scale θ)‖ ^ 2) ∂CircleMeasure) ≤
      β * squareIntegral (volume.restrict I) u :=
    lintegral_parameter_le_window hscale (ENNReal.measurable_ofReal.comp (hu.norm.pow_const 2))
  change circleEnergy (u ∘ parameter scale) +
    (∫⁻ θ, ENNReal.ofReal (‖u (parameter scale θ)‖ ^ 2) ∂CircleMeasure) ≤
      (X + Y) * (energy ν f + squareIntegral ν f)
  calc
    _ ≤ α * energy (volume.restrict I) u +
        γ * (β * squareIntegral (volume.restrict I) u + β * squareIntegral (volume.restrict I) u) +
        β * squareIntegral (volume.restrict I) u := add_le_add hperiod hl2
    _ ≤ α * (ENNReal.ofReal D * (energy ν f + squareIntegral ν f)) +
        γ * (β * (Q * squareIntegral ν f) + β * (Q * squareIntegral ν f)) +
        β * (Q * squareIntegral ν f) := by
      gcongr
      · exact hD f hf
    _ = X * (energy ν f + squareIntegral ν f) + Y * squareIntegral ν f := by
      dsimp only [X, Y]
      ring
    _ ≤ X * (energy ν f + squareIntegral ν f) + Y * (energy ν f + squareIntegral ν f) := by
      gcongr
      exact le_add_left le_rfl
    _ = _ := by rw [add_mul]

include hz hw hK hKU in
/-- One target scale above any prescribed lower bound, with a strict support
margin, works for every Lipschitz cutoff in the compact overlap. Each cutoff
has a finite energy bound chosen before all input fields. -/
theorem exists_scale_periodized_energy_bounds_above (lower : ℝ) :
    ∃ scale : ℝ, 0 < scale ∧ lower < scale ∧ (∀ x ∈ K, |x| < scale * Real.pi / 2) ∧
      ∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ →
        ∀ {A : ℝ}, (∀ x ∈ K, ‖χ x‖ ≤ A) → (∀ x ∉ K, χ x = 0) →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → ℝ, Measurable f →
      circleEnergy (fun θ ↦ χ (parameter scale θ) * f (transition e z w c d (parameter scale θ))) +
          (∫⁻ θ, ENNReal.ofReal (‖χ (parameter scale θ) *
            f (transition e z w c d (parameter scale θ))‖ ^ 2) ∂CircleMeasure) ≤
        ENNReal.ofReal C * (energy (volume.restrict (transition e z w c d '' K)) f +
          squareIntegral (volume.restrict (transition e z w c d '' K)) f) := by
  classical
  obtain ⟨R₀, hR₀, hb₀⟩ := hK.isBounded.exists_pos_norm_le
  let R : ℝ := R₀ + |lower| * Real.pi
  have hR : 0 < R := add_pos_of_pos_of_nonneg hR₀ (mul_nonneg (abs_nonneg _) Real.pi_pos.le)
  have hbound (x : ℝ) (hx : x ∈ K) : ‖x‖ ≤ R := by
    exact (hb₀ x hx).trans (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) Real.pi_pos.le))
  let scale : ℝ := 2 * (R + 1) / Real.pi
  have hscale : 0 < scale := div_pos (by linarith) Real.pi_pos
  have hsp : scale * Real.pi = 2 * (R + 1) := div_mul_cancel₀ _ Real.pi_ne_zero
  have hlower : lower < scale := by
    rw [show scale = 2 * (R + 1) / Real.pi from rfl, lt_div_iff₀ Real.pi_pos]
    have hmul := mul_le_mul_of_nonneg_right (le_abs_self lower) Real.pi_pos.le
    dsimp only [R]
    nlinarith [mul_nonneg (abs_nonneg lower) Real.pi_pos.le]
  have hmid : ∀ x ∈ K, |x| < scale * Real.pi / 2 := by
    intro x hx
    have H := hbound x hx
    rw [Real.norm_eq_abs] at H
    rw [hsp]
    linarith
  exact ⟨scale, hscale, hlower, hmid,
    exists_periodized_energy_bounds_of_scale e z w c d hz hw hK hKU hscale hmid⟩

include hz hw hK hKU in
/-- The original common-scale statement follows by choosing lower bound zero. -/
theorem exists_scale_periodized_energy_bounds :
    ∃ scale : ℝ, 0 < scale ∧ (∀ x ∈ K, |x| < scale * Real.pi / 2) ∧
      ∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ →
        ∀ {A : ℝ}, (∀ x ∈ K, ‖χ x‖ ≤ A) → (∀ x ∉ K, χ x = 0) →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → ℝ, Measurable f →
      circleEnergy (fun θ ↦ χ (parameter scale θ) * f (transition e z w c d (parameter scale θ))) +
          (∫⁻ θ, ENNReal.ofReal (‖χ (parameter scale θ) *
            f (transition e z w c d (parameter scale θ))‖ ^ 2) ∂CircleMeasure) ≤
        ENNReal.ofReal C * (energy (volume.restrict (transition e z w c d '' K)) f +
          squareIntegral (volume.restrict (transition e z w c d '' K)) f) := by
  obtain ⟨s, hs, _, hmid, H⟩ := exists_scale_periodized_energy_bounds_above e z w c d hz hw hK hKU 0
  exact ⟨s, hs, hmid, H⟩

include hz hw hK hKU in
/-- The single-cutoff interface to the common geometric target scale. -/
theorem exists_periodized_energy_bound {χ : ℝ → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ)
    {A : ℝ} (hA : ∀ x ∈ K, ‖χ x‖ ≤ A) (hzero : ∀ x ∉ K, χ x = 0) :
    ∃ scale C : ℝ, 0 < scale ∧ 0 ≤ C ∧ ∀ f : ℝ → ℝ, Measurable f →
      circleEnergy (fun θ ↦ χ (parameter scale θ) * f (transition e z w c d (parameter scale θ))) +
          (∫⁻ θ, ENNReal.ofReal (‖χ (parameter scale θ) *
            f (transition e z w c d (parameter scale θ))‖ ^ 2) ∂CircleMeasure) ≤
        ENNReal.ofReal C * (energy (volume.restrict (transition e z w c d '' K)) f +
          squareIntegral (volume.restrict (transition e z w c d '' K)) f) := by
  obtain ⟨scale, hs, _, hscale⟩ := exists_scale_periodized_energy_bounds e z w c d hz hw hK hKU
  obtain ⟨C, hC, hbound⟩ := hscale hχ hA hzero
  exact ⟨scale, C, hs, hC, hbound⟩

include hz hw hK hKU in
/-- The actual localized physical pullback has genuine Fourier H¹/²
regularity and a uniform squared-norm estimate. The scale and constant
are chosen before all inputs; only source energies on the true image
are assumed finite. No Fourier regularity of the output is a premise. -/
theorem exists_periodized_sobolev_bound {χ : ℝ → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ)
    {A : ℝ} (hA : ∀ x ∈ K, ‖χ x‖ ≤ A) (hzero : ∀ x ∉ K, χ x = 0) :
    ∃ scale C : ℝ, 0 < scale ∧ 0 ≤ C ∧ ∀ f : ℝ → ℝ, Measurable f →
      energy (volume.restrict (transition e z w c d '' K)) f < (∞ : ℝ≥0∞) →
      squareIntegral (volume.restrict (transition e z w c d '' K)) f < (∞ : ℝ≥0∞) →
      (Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ‖fourierCoeff (fun θ ↦ ((χ (parameter scale θ) *
          f (transition e z w c d (parameter scale θ)) : ℝ) : ℂ)) n‖ ^ 2) ∧
      ENNReal.ofReal (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ‖fourierCoeff (fun θ ↦ ((χ (parameter scale θ) *
          f (transition e z w c d (parameter scale θ)) : ℝ) : ℂ)) n‖ ^ 2) ≤
        ENNReal.ofReal C * (energy (volume.restrict (transition e z w c d '' K)) f +
          squareIntegral (volume.restrict (transition e z w c d '' K)) f) := by
  obtain ⟨scale, C, hscale, hC, hbound⟩ := exists_periodized_energy_bound e z w c d hz hw hK hKU hχ hA hzero
  obtain ⟨D, hD, hrev⟩ := BoundaryRealHalfEnergyRecognition.exists_sobolev_energy_bound
  refine ⟨scale, D * C, hscale, mul_nonneg hD.le hC, fun f hf hE hS ↦ ?_⟩
  let g : AddCircle (2 * Real.pi) → ℝ := fun θ ↦
    χ (parameter scale θ) * f (transition e z w c d (parameter scale θ))
  have hg : Measurable g := (measurable_localized_pullback e z w c d hz hK hKU hχ hzero hf).comp
    (parameter_measurable scale)
  have ht : circleEnergy g + (∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂CircleMeasure) < (∞ : ℝ≥0∞) :=
    (hbound f hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hE, hS⟩))
  have hgE : circleEnergy g < (∞ : ℝ≥0∞) := (le_add_right le_rfl).trans_lt ht
  have hgS : (∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂CircleMeasure) < (∞ : ℝ≥0∞) :=
    (le_add_left le_rfl).trans_lt ht
  refine ⟨BoundaryRealHalfEnergyRecognition.summable_half_of_energy_lt_top hg hgE hgS, ?_⟩
  apply (hrev g hg hgE hgS).trans
  rw [ENNReal.ofReal_mul hD.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound f hf) bot_le

end SteklovLean.FullChartBoundaryFractionalPeriodization

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryFractionalPeriodization.exists_scale_periodized_energy_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFractionalPeriodization.exists_scale_periodized_energy_bounds

/-- info: 'SteklovLean.FullChartBoundaryFractionalPeriodization.exists_periodized_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFractionalPeriodization.exists_periodized_energy_bound

/-- info: 'SteklovLean.FullChartBoundaryFractionalPeriodization.exists_periodized_sobolev_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFractionalPeriodization.exists_periodized_sobolev_bound

/-- info: 'SteklovLean.FullChartBoundaryFractionalPeriodization.exists_scale_periodized_energy_bounds_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFractionalPeriodization.exists_scale_periodized_energy_bounds_above

/-- info: 'SteklovLean.FullChartBoundaryFractionalPeriodization.exists_periodized_energy_bounds_of_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFractionalPeriodization.exists_periodized_energy_bounds_of_scale

end AxiomCheck
