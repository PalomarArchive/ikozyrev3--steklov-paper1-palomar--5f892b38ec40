module

public import SteklovLean.FullChartH32PullbackOperator
public import SteklovLean.FiniteCircleSobolevTraceSynthesis

@[expose] public section

/-!
# Smooth compact multipliers in a prescribed physical boundary window

The genuine physical pullback for the same chart and scale is literal
multiplication on the circle. The previously proved fractional estimates
therefore supply compatible bounded multipliers on the original B12/B32.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace SteklovLean.FullChartBoundarySobolevMultiplier

open FullChartBoundaryParameter FullChartBoundaryTransition FullChartH12PullbackBounds
open BoundaryLinePeriodization BoundaryInverseParameter BoundaryRealL2
open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale FiniteCircleSobolevSynthesis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z : E) (c : M)
  {K : Set ℝ} (hKU : K ⊆ parameterDomain e z c)
  {scale : ℝ} (hs : 0 < scale) {χ : ℝ → ℝ} (hzero : ∀ t ∉ K, χ t = 0)

include hKU hs hzero in
omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The diagonal physical pullback is genuine pointwise circle multiplication. -/
theorem pullbackField_self (f : B12 Unit) (θ : AddCircle (2 * Real.pi)) :
    pullbackField e z z c c χ scale scale f θ =
      χ (parameter scale θ) * (i12 f () : AddCircle (2 * Real.pi) → ℝ) θ := by
  unfold pullbackField
  by_cases ht : parameter scale θ ∈ K
  · have he : transition e z z c c (parameter scale θ) = parameter scale θ :=
      boundaryCoordinate_physicalPoint e z c (hKU ht)
    rw [he, angleParameter_parameter hs]
    rfl
  · simp only [hzero _ ht, zero_mul]

include hKU in
/-- A smooth compact physical cutoff gives bounded compatible multipliers
at the same prescribed scale, with exact original circle readings. -/
theorem exists_multipliers
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hK : IsCompact K) (hs : 0 < scale)
    (hmid : ∀ t ∈ K, |t| < scale * Real.pi / 2)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) :
    ∃ (T12 : B12 Unit →L[ℝ] B12 Unit) (T32 : B32 Unit →L[ℝ] B32 Unit),
      (∀ f : B12 Unit,
        (i12 (T12 f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          fun θ ↦ χ (parameter scale θ) * (i12 f () : AddCircle (2 * Real.pi) → ℝ) θ) ∧
      (∀ f : B32 Unit,
        (i12 (j32 (T32 f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          fun θ ↦ χ (parameter scale θ) * (i12 (j32 f) () : AddCircle (2 * Real.pi) → ℝ) θ) ∧
      ∀ f : B32 Unit, T12 (j32 f) = j32 (T32 f) := by
  have hU : K ⊆ overlap e z c c := fun t ht ↦
    ⟨hKU ht, physicalPoint_mem_source e z c (hKU ht)⟩
  have hw : transition e z z c c '' K ⊆ Ioo (-scale * Real.pi) (scale * Real.pi) := by
    rintro _ ⟨t, ht, rfl⟩
    have he : transition e z z c c t = t := boundaryCoordinate_physicalPoint e z c (hKU ht)
    rw [he]
    have hm := abs_lt.mp (hmid t ht)
    have hp := mul_pos hs Real.pi_pos
    constructor <;> linarith [hm.1, hm.2]
  have hcompact : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport χ) hχK
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcompact hχ (by simp)
  have hzχ (t : ℝ) (ht : t ∉ K) : χ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun H ↦ ht (hχK H))
  obtain ⟨h12, h32⟩ := FullChartH32PullbackOperator.exists_bounded_fractional_pullbacks_of_scales
    e z z c c hz hz hK hU hs hs hw hmid
  obtain ⟨T12, _, _, H12⟩ := h12 hL hzχ
  obtain ⟨T32, H32⟩ := h32 hχ hχK
  have read12 (f : B12 Unit) :
      (i12 (T12 f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ χ (parameter scale θ) * (i12 f () : AddCircle (2 * Real.pi) → ℝ) θ := by
    filter_upwards [(H12 f).2] with θ hθ
    exact hθ.trans (pullbackField_self e z c hKU hs hzχ f θ)
  have read32 (f : B32 Unit) :
      (i12 (j32 (T32 f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ χ (parameter scale θ) * (i12 (j32 f) () : AddCircle (2 * Real.pi) → ℝ) θ := by
    filter_upwards [(H32 f).1] with θ hθ
    exact hθ.trans (pullbackField_self e z c hKU hs hzχ (j32 f) θ)
  refine ⟨T12, T32, read12, read32, fun f ↦ ?_⟩
  apply circleSynthesis_injective (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [circleSynthesis_half, circleSynthesis_half]
  exact Lp.ext ((read12 (j32 f)).trans (read32 f).symm)

end SteklovLean.FullChartBoundarySobolevMultiplier

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundarySobolevMultiplier.pullbackField_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundarySobolevMultiplier.pullbackField_self

/-- info: 'SteklovLean.FullChartBoundarySobolevMultiplier.exists_multipliers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundarySobolevMultiplier.exists_multipliers

end AxiomCheck
