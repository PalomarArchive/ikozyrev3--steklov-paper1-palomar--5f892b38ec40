module

public import SteklovLean.FullChartH12PullbackBounds
public import SteklovLean.BoundaryH12OperatorFromField

@[expose] public section

/-!
# Bounded H¹/² pullback by the actual physical boundary chart change

All analytic bounds are derived from the chart geometry and the installed
B12 norm. The resulting operator has the literal localized physical L²
reading and works for every source scale containing the compact image.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace SteklovLean.FullChartH12PullbackOperator

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale BoundaryRealL2
open BoundaryLinePeriodization BoundaryInverseParameter
open FullChartBoundaryTransition FullChartBoundaryTransitionBounds FullChartH12PullbackBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ overlap e z c d)

include hz hw hK hKU in
/-- Every prescribed admissible pair of scales supports the actual bounded
H¹/² pullback family, with the literal field reading for every input. -/
theorem exists_bounded_pullbacks_of_scales {sourceScale targetScale : ℝ}
    (hs : 0 < sourceScale) (ht : 0 < targetScale)
    (hwindow : transition e z w c d '' K ⊆ Icc (-sourceScale * Real.pi) (sourceScale * Real.pi))
    (hmid : ∀ x ∈ K, |x| < targetScale * Real.pi / 2) :
      ∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ → (∀ x ∉ K, χ x = 0) →
        ∃ T : B12 Unit →L[ℝ] B12 Unit, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : B12 Unit,
        ‖T f‖ ^ 2 ≤ C * ‖f‖ ^ 2 ∧
        (i12 (T f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          pullbackField e z w c d χ sourceScale targetScale f := by
  intro χ L hχ hzero
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨C, hC, hb⟩ := exists_bounds_of_scales
    e z w c d hz hw hK hKU hs ht hwindow hmid hχ hA hzero
  have hadd (f g : B12 Unit) :
      pullbackField e z w c d χ sourceScale targetScale (f + g) =ᵐ[CircleMeasure]
        fun θ ↦ pullbackField e z w c d χ sourceScale targetScale f θ +
          pullbackField e z w c d χ sourceScale targetScale g θ := by
    have he : (BoundaryH12Energy.field (f + g) : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ (BoundaryH12Energy.field f : AddCircle (2 * Real.pi) → ℝ) θ +
          (BoundaryH12Energy.field g : AddCircle (2 * Real.pi) → ℝ) θ := by
      rw [map_add]
      exact Lp.coeFn_add _ _
    have H := localized_pullback_ae_congr e z w c d hz hw hK hKU hs ht hwindow hzero he
    simpa only [Filter.EventuallyEq, pullbackField, mul_add] using H
  have hsmul (r : ℝ) (f : B12 Unit) :
      pullbackField e z w c d χ sourceScale targetScale (r • f) =ᵐ[CircleMeasure]
        fun θ ↦ r • pullbackField e z w c d χ sourceScale targetScale f θ := by
    have he : (BoundaryH12Energy.field (r • f) : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ r • (BoundaryH12Energy.field f : AddCircle (2 * Real.pi) → ℝ) θ := by
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    have H := localized_pullback_ae_congr e z w c d hz hw hK hKU hs ht hwindow hzero he
    simpa only [Filter.EventuallyEq, pullbackField, smul_eq_mul, mul_left_comm] using H
  obtain ⟨T, hT⟩ := BoundaryH12OperatorFromField.exists_operator
    (pullbackField e z w c d χ sourceScale targetScale)
    (fun f ↦ (hb f).1) (fun f ↦ (hb f).2.1) hadd hsmul hC (fun f ↦ (hb f).2.2)
  exact ⟨T, C, hC, hT⟩

include hz hw hK hKU in
/-- Geometry supplies a target scale for the prescribed-scale operator family. -/
theorem exists_scale_bounded_pullbacks_above (lower : ℝ) {sourceScale : ℝ} (hs : 0 < sourceScale)
    (hwindow : transition e z w c d '' K ⊆ Icc (-sourceScale * Real.pi) (sourceScale * Real.pi)) :
    ∃ targetScale : ℝ, 0 < targetScale ∧ lower < targetScale ∧ (∀ x ∈ K, |x| < targetScale * Real.pi / 2) ∧
      ∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ → (∀ x ∉ K, χ x = 0) →
        ∃ T : B12 Unit →L[ℝ] B12 Unit, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : B12 Unit,
        ‖T f‖ ^ 2 ≤ C * ‖f‖ ^ 2 ∧
        (i12 (T f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          pullbackField e z w c d χ sourceScale targetScale f := by
  obtain ⟨targetScale, ht, hlower, hmid, _⟩ := exists_scale_bounds_above
    e z w c d hz hw hK hKU lower hs hwindow
  exact ⟨targetScale, ht, hlower, hmid,
    exists_bounded_pullbacks_of_scales e z w c d hz hw hK hKU hs ht hwindow hmid⟩

include hz hw hK hKU in
/-- The original common-scale statement follows by choosing lower bound zero. -/
theorem exists_scale_bounded_pullbacks {sourceScale : ℝ} (hs : 0 < sourceScale)
    (hwindow : transition e z w c d '' K ⊆ Icc (-sourceScale * Real.pi) (sourceScale * Real.pi)) :
    ∃ targetScale : ℝ, 0 < targetScale ∧ (∀ x ∈ K, |x| < targetScale * Real.pi / 2) ∧
      ∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ → (∀ x ∉ K, χ x = 0) →
        ∃ T : B12 Unit →L[ℝ] B12 Unit, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : B12 Unit,
        ‖T f‖ ^ 2 ≤ C * ‖f‖ ^ 2 ∧
        (i12 (T f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          pullbackField e z w c d χ sourceScale targetScale f := by
  obtain ⟨s, hs, _, hmid, H⟩ := exists_scale_bounded_pullbacks_above e z w c d hz hw hK hKU 0 hs hwindow
  exact ⟨s, hs, hmid, H⟩

include hz hw hK hKU in
/-- The original single-cutoff operator, using the common geometric scale. -/
theorem exists_bounded_pullback_of_sourceScale {sourceScale : ℝ} (hs : 0 < sourceScale)
    (hwindow : transition e z w c d '' K ⊆ Icc (-sourceScale * Real.pi) (sourceScale * Real.pi))
    {χ : ℝ → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ)
    (hzero : ∀ x ∉ K, χ x = 0) :
    ∃ targetScale : ℝ, ∃ T : B12 Unit →L[ℝ] B12 Unit, ∃ C : ℝ,
      0 < targetScale ∧ 0 ≤ C ∧ ∀ f : B12 Unit,
        ‖T f‖ ^ 2 ≤ C * ‖f‖ ^ 2 ∧
        (i12 (T f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          pullbackField e z w c d χ sourceScale targetScale f := by
  obtain ⟨targetScale, ht, _, hscale⟩ := exists_scale_bounded_pullbacks e z w c d hz hw hK hKU hs hwindow
  obtain ⟨T, C, hC, hT⟩ := hscale hχ hzero
  exact ⟨targetScale, T, C, ht, hC, hT⟩

include hz hw hK hKU in
/-- Compact physical chart geometry supplies both scales and the bounded
H¹/² operator with its exact localized L² synthesis. The source image is
strictly inside its fundamental window, permitting the exact inverse reading. -/
theorem exists_bounded_pullback {χ : ℝ → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ)
    (hzero : ∀ x ∉ K, χ x = 0) :
    ∃ sourceScale targetScale : ℝ, ∃ T : B12 Unit →L[ℝ] B12 Unit, ∃ C : ℝ,
      0 < sourceScale ∧ 0 < targetScale ∧ 0 ≤ C ∧
      transition e z w c d '' K ⊆ Ioo (-sourceScale * Real.pi) (sourceScale * Real.pi) ∧
      ∀ f : B12 Unit, ‖T f‖ ^ 2 ≤ C * ‖f‖ ^ 2 ∧
        (i12 (T f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          pullbackField e z w c d χ sourceScale targetScale f := by
  obtain ⟨sourceScale, hs, hwindow⟩ := exists_scale_for_compact (isCompact_transition_image e z w c d hz hK hKU)
  obtain ⟨targetScale, T, C, ht, hC, hT⟩ := exists_bounded_pullback_of_sourceScale e z w c d hz hw hK hKU hs
    (hwindow.trans Ioo_subset_Icc_self) hχ hzero
  exact ⟨sourceScale, targetScale, T, C, hs, ht, hC, hwindow, hT⟩

include hz hw hK hKU in
/-- An actual line reading of the input synthesis is transported through
the physical chart change. No global measurability of the raw representative
is needed; the almost-everywhere circle reading is the input contract. -/
theorem line_reading_of_synthesis {sourceScale targetScale : ℝ}
    (hs : 0 < sourceScale) (ht : 0 < targetScale)
    (hwindow : transition e z w c d '' K ⊆ Ioc (-sourceScale * Real.pi) (sourceScale * Real.pi))
    {χ : ℝ → ℝ} (hzero : ∀ x ∉ K, χ x = 0) (f : B12 Unit) (v : ℝ → ℝ)
    (hread : (i12 f () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      fun θ ↦ v (parameter sourceScale θ)) :
    pullbackField e z w c d χ sourceScale targetScale f =ᵐ[CircleMeasure]
      fun θ ↦ χ (parameter targetScale θ) * v (transition e z w c d (parameter targetScale θ)) := by
  have hsource : (BoundaryH12Energy.field f : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      fun θ ↦ v (parameter sourceScale θ) := by
    change (i12 f () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] _
    exact hread
  have H := localized_pullback_ae_congr e z w c d hz hw hK hKU hs ht
    (hwindow.trans Ioc_subset_Icc_self) hzero hsource
  have HR : pullbackField e z w c d χ sourceScale targetScale f =ᵐ[CircleMeasure]
      fun θ ↦ χ (parameter targetScale θ) * v
        (parameter sourceScale (angleParameter sourceScale (transition e z w c d (parameter targetScale θ)))) := by
    simpa only [Filter.EventuallyEq, pullbackField] using H
  apply HR.trans
  filter_upwards [] with θ
  by_cases hx : parameter targetScale θ ∈ K
  · rw [parameter_angleParameter hs (hwindow (mem_image_of_mem _ hx))]
  · simp only [hzero _ hx, zero_mul]

include hz hw hK hKU in
/-- The existing line L² periodization supplies the required actual
synthesis reading for the physical pullback. -/
theorem line_reading {sourceScale targetScale : ℝ} (hs : 0 < sourceScale) (ht : 0 < targetScale)
    (hwindow : transition e z w c d '' K ⊆ Ioc (-sourceScale * Real.pi) (sourceScale * Real.pi))
    {χ : ℝ → ℝ} (hzero : ∀ x ∉ K, χ x = 0) (f : B12 Unit) (v : LineL2)
    (hread : i12 f () = BoundaryLinePeriodization.periodize hs v) :
    pullbackField e z w c d χ sourceScale targetScale f =ᵐ[CircleMeasure]
      fun θ ↦ χ (parameter targetScale θ) * (v : ℝ → ℝ) (transition e z w c d (parameter targetScale θ)) := by
  apply line_reading_of_synthesis e z w c d hz hw hK hKU hs ht hwindow hzero f v
  rw [hread]
  exact periodize_coe_ae hs v .rfl

end SteklovLean.FullChartH12PullbackOperator

section AxiomCheck

/-- info: 'SteklovLean.FullChartH12PullbackOperator.exists_scale_bounded_pullbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackOperator.exists_scale_bounded_pullbacks

/-- info: 'SteklovLean.FullChartH12PullbackOperator.exists_bounded_pullback_of_sourceScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackOperator.exists_bounded_pullback_of_sourceScale

/-- info: 'SteklovLean.FullChartH12PullbackOperator.exists_bounded_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackOperator.exists_bounded_pullback

/-- info: 'SteklovLean.FullChartH12PullbackOperator.line_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackOperator.line_reading

/-- info: 'SteklovLean.FullChartH12PullbackOperator.exists_scale_bounded_pullbacks_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackOperator.exists_scale_bounded_pullbacks_above

/-- info: 'SteklovLean.FullChartH12PullbackOperator.line_reading_of_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackOperator.line_reading_of_synthesis

/-- info: 'SteklovLean.FullChartH12PullbackOperator.exists_bounded_pullbacks_of_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH12PullbackOperator.exists_bounded_pullbacks_of_scales

end AxiomCheck
