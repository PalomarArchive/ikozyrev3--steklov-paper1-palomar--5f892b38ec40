module

public import SteklovLean.FullChartH32PullbackOperator

@[expose] public section

/-!
# One actual fractional scale for a finite family of physical chart changes

A compact finite union contains every target support and its true source
image. Together with finitely many prescribed lower bounds it determines one
scale for all transitions, before every cutoff and Sobolev input. Both bounded
fractional pullback families therefore use the very same source/target circle.
The finite family need not yet cover the entire physical boundary.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace SteklovLean.FullChartFiniteFractionalScale

open FullChartBoundaryTransition FullChartBoundaryTransitionBounds
open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale BoundaryRealL2
open FullChartH12PullbackBounds BoundaryTangentialDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {ι : Type*} [Finite ι] (z w : ι → E) (c d : ι → M)
  (hz : ∀ i, z i ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : ∀ i, w i ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (K : ι → Set ℝ) (hK : ∀ i, IsCompact (K i))
  (hKU : ∀ i, K i ⊆ overlap e (z i) (c i) (d i))

include hz hK hKU in
/-- Finite compact geometry chooses one scale above every prescribed lower
bound and containing every target support and actual source image. -/
theorem exists_common_scale (lower : ι → ℝ) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ i,
      lower i < scale ∧ (∀ x ∈ K i, |x| < scale * Real.pi / 2) ∧
      transition e (z i) (w i) (c i) (d i) '' K i ⊆ Ioo (-scale * Real.pi) (scale * Real.pi) := by
  let J : Set ℝ := ⋃ i, K i ∪ transition e (z i) (w i) (c i) (d i) '' K i
  have hJ : IsCompact J := isCompact_iUnion fun i ↦ (hK i).union
    (isCompact_transition_image e (z i) (w i) (c i) (d i) (hz i) (hK i) (hKU i))
  obtain ⟨R, hR, hb⟩ := hJ.isBounded.exists_pos_norm_le
  obtain ⟨Q, hQ, hq⟩ := (Set.finite_range lower).isCompact.isBounded.exists_pos_norm_le
  let scale := 2 * (R + 1) / Real.pi + Q + 1
  have hterm : 0 < 2 * (R + 1) / Real.pi := div_pos (by positivity) Real.pi_pos
  have hscale : 0 < scale := by dsimp only [scale]; positivity
  have hlarge : 2 * R < scale * Real.pi := by
    dsimp only [scale]
    rw [add_mul, add_mul, div_mul_cancel₀ _ Real.pi_ne_zero]
    nlinarith [Real.pi_pos]
  refine ⟨scale, hscale, fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · have H := hq (lower i) (mem_range_self i)
    rw [Real.norm_eq_abs] at H
    have hQi : lower i ≤ Q := (le_abs_self _).trans H
    dsimp only [scale]
    linarith
  · intro x hx
    have H := hb x (mem_iUnion.mpr ⟨i, Or.inl hx⟩)
    rw [Real.norm_eq_abs] at H
    linarith
  · intro x hx
    have H := hb x (mem_iUnion.mpr ⟨i, Or.inr hx⟩)
    rw [Real.norm_eq_abs, abs_le] at H
    constructor <;> nlinarith [H.1, H.2]

include hz hw hK hKU in
/-- On one circle shared by the entire finite family, geometry constructs
both bounded H¹/² and H³/² pullbacks for all admissible cutoffs and inputs.
Every field reading is the literal physical transition on that common scale. -/
theorem exists_common_fractional_pullbacks (lower : ι → ℝ) :
    ∃ scale : ℝ, 0 < scale ∧
      (∀ i, lower i < scale ∧ (∀ x ∈ K i, |x| < scale * Real.pi / 2) ∧
        transition e (z i) (w i) (c i) (d i) '' K i ⊆ Ioo (-scale * Real.pi) (scale * Real.pi)) ∧
      ∀ i,
        (∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ → (∀ x ∉ K i, χ x = 0) →
          ∃ T : B12 Unit →L[ℝ] B12 Unit, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : B12 Unit,
            ‖T f‖ ^ 2 ≤ C * ‖f‖ ^ 2 ∧
            (i12 (T f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
              pullbackField e (z i) (w i) (c i) (d i) χ scale scale f) ∧
        ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ K i →
          ∃ T : B32 Unit →L[ℝ] B32 Unit, ∀ f : B32 Unit,
            ((i12 (j32 (T f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
              pullbackField e (z i) (w i) (c i) (d i) χ scale scale (j32 f)) ∧
            ((i12 (angularDerivative (T f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
              fun θ ↦ scale *
                (pullbackField e (z i) (w i) (c i) (d i) (deriv χ) scale scale (j32 f) θ +
                  pullbackField e (z i) (w i) (c i) (d i)
                    (fun t ↦ χ t * deriv (transition e (z i) (w i) (c i) (d i)) t)
                    scale scale (tangentialDerivative scale f) θ)) := by
  obtain ⟨scale, hs, hscale⟩ := exists_common_scale e z w c d hz K hK hKU lower
  exact ⟨scale, hs, hscale, fun i ↦
    FullChartH32PullbackOperator.exists_bounded_fractional_pullbacks_of_scales
      e (z i) (w i) (c i) (d i) (hz i) (hw i) (hK i) (hKU i) hs hs
      (hscale i).2.2 (hscale i).2.1⟩

end SteklovLean.FullChartFiniteFractionalScale

section AxiomCheck

/-- info: 'SteklovLean.FullChartFiniteFractionalScale.exists_common_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteFractionalScale.exists_common_scale

/-- info: 'SteklovLean.FullChartFiniteFractionalScale.exists_common_fractional_pullbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteFractionalScale.exists_common_fractional_pullbacks

end AxiomCheck
