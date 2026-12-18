module

public import SteklovLean.BoundaryInverseHalfEnergy
public import SteklovLean.BoundaryH12Energy
public import SteklovLean.FullChartBoundaryFractionalPeriodization

@[expose] public section

/-!
# Physical pullback bounds from the installed H¹/² source

Both scales are selected from compact chart geometry before the B12 input.
The source is the existing real i12 synthesis, and the output is its literal
localized composition with the actual boundary transition and parameters.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace SteklovLean.FullChartH12PullbackBounds

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale BoundaryRealL2
open BoundaryLinePeriodization BoundaryInverseParameter BoundaryHalfEnergyPeriodization
open BoundaryLineHalfEnergy BoundaryLineHalfEnergyLocalization
open FullChartBoundaryTransition FullChartBoundaryTransitionBounds FullChartBoundaryHalfEnergyPullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ overlap e z c d)

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- Literal reading of the original B12 field through the physical transition. -/
def pullbackField (χ : ℝ → ℝ) (sourceScale targetScale : ℝ) (f : B12 Unit)
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  χ (parameter targetScale θ) * (BoundaryH12Energy.field f : AddCircle (2 * Real.pi) → ℝ)
    (angleParameter sourceScale (transition e z w c d (parameter targetScale θ)))

include hz hw hK hKU in
/-- The localized physical reading respects arbitrary almost-everywhere
representatives of the original circle field. -/
theorem localized_pullback_ae_congr {sourceScale targetScale : ℝ}
    (hs : 0 < sourceScale) (ht : 0 < targetScale)
    (hwindow : transition e z w c d '' K ⊆ Icc (-sourceScale * Real.pi) (sourceScale * Real.pi))
    {χ : ℝ → ℝ} (hzero : ∀ x ∉ K, χ x = 0)
    {g h : AddCircle (2 * Real.pi) → ℝ} (he : g =ᵐ[CircleMeasure] h) :
    (fun θ ↦ χ (parameter targetScale θ) * g (angleParameter sourceScale
      (transition e z w c d (parameter targetScale θ)))) =ᵐ[CircleMeasure]
    (fun θ ↦ χ (parameter targetScale θ) * h (angleParameter sourceScale
      (transition e z w c d (parameter targetScale θ)))) := by
  have hline : (g ∘ angleParameter sourceScale) =ᵐ[volume.restrict (transition e z w c d '' K)]
      (h ∘ angleParameter sourceScale) := QuasiMeasurePreserving.ae_eq_comp (angleParameter_quasiMeasurePreserving hs hwindow) he
  obtain ⟨B, _, hB⟩ := exists_map_bound_on_image e z w c d hz hw hK hKU
  have hm : AEMeasurable (transition e z w c d) (volume.restrict K) :=
    (show ContinuousOn (transition e z w c d) K from fun t ht ↦
      (contDiffAt_transition e z w c d hz (hKU ht)).continuousAt.continuousWithinAt).aemeasurable
      hK.measurableSet
  have hmap : Measure.map (transition e z w c d) (volume.restrict K) ≪
      volume.restrict (transition e z w c d '' K) := Measure.absolutelyContinuous_of_le_smul hB
  have hemap : ∀ᵐ s ∂Measure.map (transition e z w c d) (volume.restrict K),
      g (angleParameter sourceScale s) = h (angleParameter sourceScale s) := hmap.ae_eq hline
  have hKae : ∀ᵐ t ∂volume.restrict K, g (angleParameter sourceScale (transition e z w c d t)) =
      h (angleParameter sourceScale (transition e z w c d t)) := ae_of_ae_map hm hemap
  have hreal : (fun t ↦ χ t * g (angleParameter sourceScale (transition e z w c d t))) =ᵐ[volume]
      (fun t ↦ χ t * h (angleParameter sourceScale (transition e z w c d t))) := by
    filter_upwards [(ae_restrict_iff' hK.measurableSet).mp hKae] with t hte
    by_cases hmem : t ∈ K
    · exact congrArg (fun v : ℝ ↦ χ t * v) (hte hmem)
    · simp only [hzero t hmem, zero_mul]
  have H := (parameter_quasiMeasurePreserving ht).ae_eq_comp hreal
  simpa only [Filter.EventuallyEq, comp_apply] using H

include hz hK hKU in
theorem measurable_pullbackField {χ : ℝ → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ)
    (hzero : ∀ x ∉ K, χ x = 0) (sourceScale targetScale : ℝ) (f : B12 Unit) :
    Measurable (pullbackField e z w c d χ sourceScale targetScale f) := by
  classical
  let q : ℝ → ℝ := (BoundaryH12Energy.field f : AddCircle (2 * Real.pi) → ℝ) ∘ angleParameter sourceScale
  have hq : Measurable q := (Lp.stronglyMeasurable (BoundaryH12Energy.field f)).measurable.comp
    (angleParameter_measurable sourceScale)
  let φ : ℝ → ℝ := K.piecewise (transition e z w c d) 0
  have hm : Measurable φ :=
    (show ContinuousOn (transition e z w c d) K from fun t ht ↦
      (contDiffAt_transition e z w c d hz (hKU ht)).continuousAt.continuousWithinAt).measurable_piecewise
      continuous_zero.continuousOn hK.measurableSet
  have heq : pullbackField e z w c d χ sourceScale targetScale f =
      (fun x ↦ χ x * q (φ x)) ∘ parameter targetScale := by
    funext θ
    by_cases hx : parameter targetScale θ ∈ K
    · simp only [pullbackField, q, φ, comp_apply, piecewise_eq_of_mem K _ _ hx]
    · simp only [pullbackField, comp_apply, hzero _ hx, zero_mul]
  rw [heq]
  exact (hχ.continuous.measurable.mul (hq.comp hm)).comp (parameter_measurable targetScale)

include hz hw hK hKU in
/-- Prescribed scales satisfying the actual source window and target
support margin give the output L² membership and full H¹/² estimate. -/
theorem exists_bounds_of_scales {sourceScale targetScale : ℝ}
    (hs : 0 < sourceScale) (ht : 0 < targetScale)
    (hwindow : transition e z w c d '' K ⊆ Icc (-sourceScale * Real.pi) (sourceScale * Real.pi))
    (hmid : ∀ x ∈ K, |x| < targetScale * Real.pi / 2) :
      ∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ →
        ∀ {A : ℝ}, (∀ x ∈ K, ‖χ x‖ ≤ A) → (∀ x ∉ K, χ x = 0) →
          ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : B12 Unit,
        MemLp (pullbackField e z w c d χ sourceScale targetScale f) 2 CircleMeasure ∧
        (Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
          ‖fourierCoeff (fun θ ↦ (pullbackField e z w c d χ sourceScale targetScale f θ : ℂ)) n‖ ^ 2) ∧
        (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
          ‖fourierCoeff (fun θ ↦ (pullbackField e z w c d χ sourceScale targetScale f θ : ℂ)) n‖ ^ 2) ≤
            C * ‖f‖ ^ 2 := by
  obtain ⟨Cs, hCs, hsource⟩ := BoundaryInverseHalfEnergy.exists_energy_bound hs hwindow
  obtain ⟨Cf, hCf, hfield⟩ := BoundaryH12Energy.exists_energy_bound
  intro χ L hχ A hA hzero
  obtain ⟨Ct, hCt, htarget⟩ :=
    FullChartBoundaryFractionalPeriodization.exists_periodized_energy_bounds_of_scale
      e z w c d hz hw hK hKU ht hmid hχ hA hzero
  obtain ⟨D, hD, hrev⟩ := BoundaryRealHalfEnergyRecognition.exists_sobolev_energy_bound
  let C := D * (Ct * (Cs * Cf))
  have hC : 0 ≤ C := mul_nonneg hD.le (mul_nonneg hCt (mul_nonneg hCs hCf.le))
  refine ⟨C, hC, fun f ↦ ?_⟩
  let q : ℝ → ℝ := (BoundaryH12Energy.field f : AddCircle (2 * Real.pi) → ℝ) ∘ angleParameter sourceScale
  have hq : Measurable q := (Lp.stronglyMeasurable (BoundaryH12Energy.field f)).measurable.comp
    (angleParameter_measurable sourceScale)
  let u := pullbackField e z w c d χ sourceScale targetScale f
  have hu : Measurable u := measurable_pullbackField e z w c d hz hK hKU hχ hzero sourceScale targetScale f
  have hsrc : energy (volume.restrict (transition e z w c d '' K)) q +
      squareIntegral (volume.restrict (transition e z w c d '' K)) q ≤
        ENNReal.ofReal (Cs * Cf) * ENNReal.ofReal (‖f‖ ^ 2) := by
    apply (hsource (BoundaryH12Energy.field f) (Lp.stronglyMeasurable _).measurable).trans
    rw [ENNReal.ofReal_mul hCs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hfield f) bot_le
  have hout : circleEnergy u + (∫⁻ θ, ENNReal.ofReal (‖u θ‖ ^ 2) ∂CircleMeasure) ≤
      ENNReal.ofReal (Ct * (Cs * Cf)) * ENNReal.ofReal (‖f‖ ^ 2) := by
    apply (htarget q hq).trans
    rw [ENNReal.ofReal_mul hCt, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsrc bot_le
  have hfinite := hout.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hEu : circleEnergy u < (∞ : ℝ≥0∞) := (le_add_right le_rfl).trans_lt hfinite
  have hSu : (∫⁻ θ, ENNReal.ofReal (‖u θ‖ ^ 2) ∂CircleMeasure) < (∞ : ℝ≥0∞) :=
    (le_add_left le_rfl).trans_lt hfinite
  refine ⟨BoundaryRealHalfEnergyRecognition.memLp_of_squareIntegral_lt_top hu hSu,
    BoundaryRealHalfEnergyRecognition.summable_half_of_energy_lt_top hu hEu hSu, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg _))).mp
  rw [ENNReal.ofReal_mul hC]
  apply (hrev u hu hEu hSu).trans
  change _ ≤ ENNReal.ofReal (D * (Ct * (Cs * Cf))) * ENNReal.ofReal (‖f‖ ^ 2)
  rw [ENNReal.ofReal_mul hD.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left hout bot_le

include hz hw hK hKU in
/-- Compact geometry chooses a target scale for the prescribed-scale estimate. -/
theorem exists_scale_bounds_above (lower : ℝ) {sourceScale : ℝ} (hs : 0 < sourceScale)
    (hwindow : transition e z w c d '' K ⊆ Icc (-sourceScale * Real.pi) (sourceScale * Real.pi)) :
    ∃ targetScale : ℝ, 0 < targetScale ∧ lower < targetScale ∧ (∀ x ∈ K, |x| < targetScale * Real.pi / 2) ∧
      ∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ →
        ∀ {A : ℝ}, (∀ x ∈ K, ‖χ x‖ ≤ A) → (∀ x ∉ K, χ x = 0) →
          ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : B12 Unit,
        MemLp (pullbackField e z w c d χ sourceScale targetScale f) 2 CircleMeasure ∧
        (Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
          ‖fourierCoeff (fun θ ↦ (pullbackField e z w c d χ sourceScale targetScale f θ : ℂ)) n‖ ^ 2) ∧
        (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
          ‖fourierCoeff (fun θ ↦ (pullbackField e z w c d χ sourceScale targetScale f θ : ℂ)) n‖ ^ 2) ≤
            C * ‖f‖ ^ 2 := by
  obtain ⟨targetScale, ht, hlower, hmid, _⟩ :=
    FullChartBoundaryFractionalPeriodization.exists_scale_periodized_energy_bounds_above
      e z w c d hz hw hK hKU lower
  exact ⟨targetScale, ht, hlower, hmid,
    exists_bounds_of_scales e z w c d hz hw hK hKU hs ht hwindow hmid⟩

include hz hw hK hKU in
/-- The original common-scale statement follows by choosing lower bound zero. -/
theorem exists_scale_bounds {sourceScale : ℝ} (hs : 0 < sourceScale)
    (hwindow : transition e z w c d '' K ⊆ Icc (-sourceScale * Real.pi) (sourceScale * Real.pi)) :
    ∃ targetScale : ℝ, 0 < targetScale ∧ (∀ x ∈ K, |x| < targetScale * Real.pi / 2) ∧
      ∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ →
        ∀ {A : ℝ}, (∀ x ∈ K, ‖χ x‖ ≤ A) → (∀ x ∉ K, χ x = 0) →
          ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : B12 Unit,
        MemLp (pullbackField e z w c d χ sourceScale targetScale f) 2 CircleMeasure ∧
        (Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
          ‖fourierCoeff (fun θ ↦ (pullbackField e z w c d χ sourceScale targetScale f θ : ℂ)) n‖ ^ 2) ∧
        (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
          ‖fourierCoeff (fun θ ↦ (pullbackField e z w c d χ sourceScale targetScale f θ : ℂ)) n‖ ^ 2) ≤
            C * ‖f‖ ^ 2 := by
  obtain ⟨s, hs, _, hmid, H⟩ := exists_scale_bounds_above e z w c d hz hw hK hKU 0 hs hwindow
  exact ⟨s, hs, hmid, H⟩

include hz hw hK hKU in
/-- The original single-cutoff bound, using the shared geometric scale. -/
theorem exists_bounds {sourceScale : ℝ} (hs : 0 < sourceScale)
    (hwindow : transition e z w c d '' K ⊆ Icc (-sourceScale * Real.pi) (sourceScale * Real.pi))
    {χ : ℝ → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ)
    {A : ℝ} (hA : ∀ x ∈ K, ‖χ x‖ ≤ A) (hzero : ∀ x ∉ K, χ x = 0) :
    ∃ targetScale C : ℝ, 0 < targetScale ∧ 0 ≤ C ∧
      ∀ f : B12 Unit,
        MemLp (pullbackField e z w c d χ sourceScale targetScale f) 2 CircleMeasure ∧
        (Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
          ‖fourierCoeff (fun θ ↦ (pullbackField e z w c d χ sourceScale targetScale f θ : ℂ)) n‖ ^ 2) ∧
        (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
          ‖fourierCoeff (fun θ ↦ (pullbackField e z w c d χ sourceScale targetScale f θ : ℂ)) n‖ ^ 2) ≤
            C * ‖f‖ ^ 2 := by
  obtain ⟨targetScale, ht, _, hscale⟩ := exists_scale_bounds e z w c d hz hw hK hKU hs hwindow
  obtain ⟨C, hC, hbound⟩ := hscale hχ hA hzero
  exact ⟨targetScale, C, ht, hC, hbound⟩

end SteklovLean.FullChartH12PullbackBounds

section AxiomCheck

/-- info: 'SteklovLean.FullChartH12PullbackBounds.exists_scale_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackBounds.exists_scale_bounds

/-- info: 'SteklovLean.FullChartH12PullbackBounds.pullbackField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackBounds.pullbackField

/-- info: 'SteklovLean.FullChartH12PullbackBounds.localized_pullback_ae_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackBounds.localized_pullback_ae_congr

/-- info: 'SteklovLean.FullChartH12PullbackBounds.measurable_pullbackField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackBounds.measurable_pullbackField

/-- info: 'SteklovLean.FullChartH12PullbackBounds.exists_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackBounds.exists_bounds

/-- info: 'SteklovLean.FullChartH12PullbackBounds.exists_scale_bounds_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackBounds.exists_scale_bounds_above

/-- info: 'SteklovLean.FullChartH12PullbackBounds.exists_bounds_of_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackBounds.exists_bounds_of_scales

end AxiomCheck
