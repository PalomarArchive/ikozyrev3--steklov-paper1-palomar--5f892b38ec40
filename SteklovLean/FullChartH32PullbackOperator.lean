module

public import SteklovLean.FullChartH12PullbackOperator
public import SteklovLean.FullChartBoundaryWeakChain
public import SteklovLean.BoundaryWeakPeriodization
public import SteklovLean.BoundaryH32DerivativeGraph

@[expose] public section

/-!
# Bounded H³/² pullback by the actual physical boundary chart change

The value and its two weak derivative terms have H¹/² bounds on a common
target circle. The proved physical weak chain rule and exact periodization
put them in the actual angular derivative graph, reconstructing a bounded
operator on the original B32 carrier.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace SteklovLean.FullChartH32PullbackOperator

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale BoundaryRealL2
open BoundaryLinePeriodization BoundaryInverseParameter BoundaryTangentialDerivative
open FullChartBoundaryTransition FullChartBoundaryTransitionBounds FullChartH12PullbackBounds
open FullChartBoundaryWeakChain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

include hz in
private theorem cutoff_deriv_contDiff {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχU : tsupport χ ⊆ overlap e z c d) :
    ContDiff ℝ 1 (fun t ↦ χ t * deriv (transition e z w c d) t) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ overlap e z c d
  · exact hχ.contDiffAt.mul (contDiffAt_deriv_transition e z w c d hz ht)
  · have hzero : χ =ᶠ[𝓝 t] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun H ↦ ht (hχU H))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hzero] with x hx
    simp only [hx, Pi.zero_apply, zero_mul]

variable {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ overlap e z c d)

include hz hw hK hKU in
/-- The H¹/² and H³/² pullback families coexist on any prescribed pair
with the actual source window and target support margin. The weak derivative
formula retains both cutoff/chain terms and both physical scale factors. -/
theorem exists_bounded_fractional_pullbacks_of_scales {sourceScale targetScale : ℝ}
    (hs : 0 < sourceScale) (ht : 0 < targetScale)
    (hwindow : transition e z w c d '' K ⊆ Ioo (-sourceScale * Real.pi) (sourceScale * Real.pi))
    (hmid : ∀ x ∈ K, |x| < targetScale * Real.pi / 2) :
      (∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ → (∀ x ∉ K, χ x = 0) →
        ∃ T : B12 Unit →L[ℝ] B12 Unit, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : B12 Unit,
          ‖T f‖ ^ 2 ≤ C * ‖f‖ ^ 2 ∧
          (i12 (T f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
            pullbackField e z w c d χ sourceScale targetScale f) ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
        ∃ T : B32 Unit →L[ℝ] B32 Unit, ∀ f : B32 Unit,
        ((i12 (j32 (T f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          pullbackField e z w c d χ sourceScale targetScale (j32 f)) ∧
        ((i12 (angularDerivative (T f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          fun θ ↦ targetScale *
            (pullbackField e z w c d (deriv χ) sourceScale targetScale (j32 f) θ +
              pullbackField e z w c d (fun t ↦ χ t * deriv (transition e z w c d) t)
                sourceScale targetScale (tangentialDerivative sourceScale f) θ)) := by
  have hscale {χ : ℝ → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ) (hzero : ∀ x ∉ K, χ x = 0) :=
    FullChartH12PullbackOperator.exists_bounded_pullbacks_of_scales
      e z w c d hz hw hK hKU hs ht (hwindow.trans Ioo_subset_Icc_self) hmid hχ hzero
  refine ⟨hscale, ?_⟩
  intro χ hχ hχK
  have hχc : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport χ) hχK
  have hdχ : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  let a : ℝ → ℝ := fun t ↦ χ t * deriv (transition e z w c d) t
  have hac : HasCompactSupport a := hχc.mul_right
  have ha : ContDiff ℝ 1 a := cutoff_deriv_contDiff e z w c d hz
    (hχ.of_le (by simp)) (hχK.trans hKU)
  obtain ⟨L₀, hL₀⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχc hχ (by simp)
  obtain ⟨L₁, hL₁⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχc.deriv hdχ (by simp)
  obtain ⟨L₂, hL₂⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hac ha (by decide)
  have hzero (t : ℝ) (ht : t ∉ K) : χ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun H ↦ ht (hχK H))
  have hd0 (t : ℝ) (ht : t ∉ K) : deriv χ t = 0 :=
    deriv_of_notMem_tsupport (fun H ↦ ht (hχK H))
  have ha0 (t : ℝ) (ht : t ∉ K) : a t = 0 := by simp only [a, hzero t ht, zero_mul]
  obtain ⟨T₀, _, _, hT₀⟩ := hscale hL₀ hzero
  obtain ⟨T₁, _, _, hT₁⟩ := hscale hL₁ hd0
  obtain ⟨T₂, _, _, hT₂⟩ := hscale hL₂ ha0
  let A : B32 Unit →L[ℝ] B12 Unit := T₀.comp j32
  let D : B32 Unit →L[ℝ] B12 Unit :=
    targetScale • (T₁.comp j32 + T₂.comp (tangentialDerivative sourceScale))
  have hAread (f : B32 Unit) :
      (i12 (A f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        pullbackField e z w c d χ sourceScale targetScale (j32 f) := (hT₀ (j32 f)).2
  have hDread (f : B32 Unit) :
      (i12 (D f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ targetScale *
          (pullbackField e z w c d (deriv χ) sourceScale targetScale (j32 f) θ +
            pullbackField e z w c d a sourceScale targetScale (tangentialDerivative sourceScale f) θ) := by
    have he : i12 (D f) () = targetScale •
        (i12 (T₁ (j32 f)) () + i12 (T₂ (tangentialDerivative sourceScale f)) ()) := by
      change i12 (targetScale • (T₁ (j32 f) + T₂ (tangentialDerivative sourceScale f))) () = _
      rw [map_smul, map_add]
      rfl
    rw [he]
    filter_upwards [Lp.coeFn_smul targetScale
      (i12 (T₁ (j32 f)) () + i12 (T₂ (tangentialDerivative sourceScale f)) ()),
      Lp.coeFn_add (i12 (T₁ (j32 f)) ()) (i12 (T₂ (tangentialDerivative sourceScale f)) ()),
      (hT₁ (j32 f)).2, (hT₂ (tangentialDerivative sourceScale f)).2] with θ hsθ haθ h₁ h₂
    change _ = targetScale * _ at hsθ
    rw [hsθ, haθ, Pi.add_apply, h₁, h₂]
  have hweak (f : B32 Unit) (k : Unit) :
      BoundaryWeakAngularDerivative.HasWeakAngularDeriv
        (complexify (i12 (A f) k)) (complexify (i12 (D f) k)) := by
    cases k
    let u : ℝ → ℝ := fun t ↦ χ t * valueLine e z w c d sourceScale f t
    let v : ℝ → ℝ := fun t ↦ deriv χ t * valueLine e z w c d sourceScale f t +
      χ t * deriv (transition e z w c d) t * tangentLine e z w c d sourceScale f t
    have hχU : tsupport χ ⊆ overlap e z c d ∩ (transition e z w c d) ⁻¹'
        Ioo (-sourceScale * Real.pi) (sourceScale * Real.pi) :=
      fun t htχ ↦ ⟨hKU (hχK htχ), hwindow (mem_image_of_mem _ (hχK htχ))⟩
    obtain ⟨hu, hv, huv, hsupp⟩ := b32_localized_weak_global e z w c d hz hw f hs hχ hχc hχU
    have huS : tsupport u ⊆ tsupport χ := fun _ H ↦ hsupp (Or.inl H)
    have hvS : tsupport v ⊆ tsupport χ := fun _ H ↦ hsupp (Or.inr H)
    have hKI : K ⊆ Ioc (-targetScale * Real.pi) (targetScale * Real.pi) := by
      intro t htK
      have H := abs_lt.mp (hmid t htK)
      have hp : 0 < targetScale * Real.pi := mul_pos ht Real.pi_pos
      constructor <;> linarith [H.1, H.2]
    apply BoundaryWeakPeriodization.weakAngular_of_weakLine hu hv huv
      (hχc.of_isClosed_subset (isClosed_tsupport u) huS)
      (hχc.of_isClosed_subset (isClosed_tsupport v) hvS) ht
      (fun t htI ↦ image_eq_zero_of_notMem_tsupport (f := u) (fun H ↦ htI (hKI (hχK (huS H)))))
      (fun t htI ↦ image_eq_zero_of_notMem_tsupport (f := v) (fun H ↦ htI (hKI (hχK (hvS H)))))
    · exact hAread f
    · exact hDread f
  obtain ⟨T, hTA, hTD, _⟩ := BoundaryH32DerivativeGraph.exists_bounded_lift_of_weak A D hweak
  refine ⟨T, fun f ↦ ?_⟩
  have heA : j32 (T f) = A f := congrArg (fun Q : B32 Unit →L[ℝ] B12 Unit ↦ Q f) hTA
  have heD : angularDerivative (T f) = D f := congrArg (fun Q : B32 Unit →L[ℝ] B12 Unit ↦ Q f) hTD
  rw [heA, heD]
  exact ⟨hAread f, hDread f⟩

include hz hw hK hKU in
/-- Geometry supplies a target scale for the joint prescribed-scale families. -/
theorem exists_scale_bounded_fractional_pullbacks_above (lower : ℝ) {sourceScale : ℝ} (hs : 0 < sourceScale)
    (hwindow : transition e z w c d '' K ⊆ Ioo (-sourceScale * Real.pi) (sourceScale * Real.pi)) :
    ∃ targetScale : ℝ, 0 < targetScale ∧ lower < targetScale ∧ (∀ x ∈ K, |x| < targetScale * Real.pi / 2) ∧
      (∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ → (∀ x ∉ K, χ x = 0) →
        ∃ T : B12 Unit →L[ℝ] B12 Unit, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : B12 Unit,
          ‖T f‖ ^ 2 ≤ C * ‖f‖ ^ 2 ∧
          (i12 (T f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
            pullbackField e z w c d χ sourceScale targetScale f) ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
        ∃ T : B32 Unit →L[ℝ] B32 Unit, ∀ f : B32 Unit,
        ((i12 (j32 (T f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          pullbackField e z w c d χ sourceScale targetScale (j32 f)) ∧
        ((i12 (angularDerivative (T f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          fun θ ↦ targetScale *
            (pullbackField e z w c d (deriv χ) sourceScale targetScale (j32 f) θ +
              pullbackField e z w c d (fun t ↦ χ t * deriv (transition e z w c d) t)
                sourceScale targetScale (tangentialDerivative sourceScale f) θ)) := by
  obtain ⟨targetScale, ht, hlower, hmid, _⟩ :=
    FullChartH12PullbackOperator.exists_scale_bounded_pullbacks_above e z w c d hz hw hK hKU lower hs
      (hwindow.trans Ioo_subset_Icc_self)
  obtain ⟨h12, h32⟩ := exists_bounded_fractional_pullbacks_of_scales
    e z w c d hz hw hK hKU hs ht hwindow hmid
  exact ⟨targetScale, ht, hlower, hmid, h12, h32⟩

include hz hw hK hKU in
/-- The H³/² family is obtained from the joint H¹/² and H³/² scale construction. -/
theorem exists_scale_bounded_pullbacks_above (lower : ℝ) {sourceScale : ℝ} (hs : 0 < sourceScale)
    (hwindow : transition e z w c d '' K ⊆ Ioo (-sourceScale * Real.pi) (sourceScale * Real.pi)) :
    ∃ targetScale : ℝ, 0 < targetScale ∧ lower < targetScale ∧ (∀ x ∈ K, |x| < targetScale * Real.pi / 2) ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
        ∃ T : B32 Unit →L[ℝ] B32 Unit, ∀ f : B32 Unit,
        ((i12 (j32 (T f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          pullbackField e z w c d χ sourceScale targetScale (j32 f)) ∧
        ((i12 (angularDerivative (T f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          fun θ ↦ targetScale *
            (pullbackField e z w c d (deriv χ) sourceScale targetScale (j32 f) θ +
              pullbackField e z w c d (fun t ↦ χ t * deriv (transition e z w c d) t)
                sourceScale targetScale (tangentialDerivative sourceScale f) θ)) := by
  obtain ⟨s, ht, hlower, hmid, _, h32⟩ :=
    exists_scale_bounded_fractional_pullbacks_above e z w c d hz hw hK hKU lower hs hwindow
  exact ⟨s, ht, hlower, hmid, h32⟩

include hz hw hK hKU in
/-- The original common-scale statement follows by choosing lower bound zero. -/
theorem exists_scale_bounded_pullbacks {sourceScale : ℝ} (hs : 0 < sourceScale)
    (hwindow : transition e z w c d '' K ⊆ Ioo (-sourceScale * Real.pi) (sourceScale * Real.pi)) :
    ∃ targetScale : ℝ, 0 < targetScale ∧ (∀ x ∈ K, |x| < targetScale * Real.pi / 2) ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
        ∃ T : B32 Unit →L[ℝ] B32 Unit, ∀ f : B32 Unit,
        ((i12 (j32 (T f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          pullbackField e z w c d χ sourceScale targetScale (j32 f)) ∧
        ((i12 (angularDerivative (T f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          fun θ ↦ targetScale *
            (pullbackField e z w c d (deriv χ) sourceScale targetScale (j32 f) θ +
              pullbackField e z w c d (fun t ↦ χ t * deriv (transition e z w c d) t)
                sourceScale targetScale (tangentialDerivative sourceScale f) θ)) := by
  obtain ⟨s, hs, _, hmid, H⟩ := exists_scale_bounded_pullbacks_above e z w c d hz hw hK hKU 0 hs hwindow
  exact ⟨s, hs, hmid, H⟩

include hz hw hK hKU in
/-- Compact chart geometry chooses both scales and gives a bounded
operator on the original B32 space whose actual L² value is the localized
physical pullback. The norm bound is a conclusion of the construction. -/
theorem exists_bounded_pullback {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) :
    ∃ sourceScale targetScale : ℝ, ∃ T : B32 Unit →L[ℝ] B32 Unit, ∃ C : ℝ,
      0 < sourceScale ∧ 0 < targetScale ∧ 0 ≤ C ∧
      transition e z w c d '' K ⊆ Ioo (-sourceScale * Real.pi) (sourceScale * Real.pi) ∧
      ∀ f : B32 Unit, ‖T f‖ ≤ C * ‖f‖ ∧
        (i12 (j32 (T f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          pullbackField e z w c d χ sourceScale targetScale (j32 f) := by
  obtain ⟨sourceScale, hs, hwindow⟩ :=
    exists_scale_for_compact (isCompact_transition_image e z w c d hz hK hKU)
  obtain ⟨targetScale, ht, _, hscale⟩ := exists_scale_bounded_pullbacks e z w c d hz hw hK hKU hs hwindow
  obtain ⟨T, hT⟩ := hscale hχ hχK
  exact ⟨sourceScale, targetScale, T, ‖T‖, hs, ht, T.opNorm_nonneg, hwindow,
    fun f ↦ ⟨T.le_opNorm f, (hT f).1⟩⟩

end SteklovLean.FullChartH32PullbackOperator

section AxiomCheck

/-- info: 'SteklovLean.FullChartH32PullbackOperator.exists_scale_bounded_pullbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PullbackOperator.exists_scale_bounded_pullbacks

/-- info: 'SteklovLean.FullChartH32PullbackOperator.exists_bounded_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PullbackOperator.exists_bounded_pullback

/-- info: 'SteklovLean.FullChartH32PullbackOperator.exists_scale_bounded_pullbacks_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PullbackOperator.exists_scale_bounded_pullbacks_above

/-- info: 'SteklovLean.FullChartH32PullbackOperator.exists_scale_bounded_fractional_pullbacks_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PullbackOperator.exists_scale_bounded_fractional_pullbacks_above

/-- info: 'SteklovLean.FullChartH32PullbackOperator.exists_bounded_fractional_pullbacks_of_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PullbackOperator.exists_bounded_fractional_pullbacks_of_scales

end AxiomCheck
