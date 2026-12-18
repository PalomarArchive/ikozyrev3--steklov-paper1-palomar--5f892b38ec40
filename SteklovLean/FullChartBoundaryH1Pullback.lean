module

public import SteklovLean.BoundaryH1WeakGraph
public import SteklovLean.FullChartBoundaryWeakChain
public import SteklovLean.BoundaryWeakPeriodization

@[expose] public section

/-!
# Full H¹ regularity under an actual localized boundary chart change

The actual weak chain rule, smooth localization and honest periodization give
an H¹ output at the prescribed source and target scales. The weak derivative
retains both cutoff/chain terms and both scale factors. No ready Sobolev
pullback or bound is assumed; global norm comparison will use complete spaces.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartBoundaryH1Pullback

open BoundaryRealL2 BoundaryCircle FiniteCircleSobolevSynthesis
open BoundaryWeakAngularDerivative BoundaryInverseParameter BoundaryLinePeriodization
open FullChartBoundaryTransition FullChartBoundaryWeakChain WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

include hz hw in
/-- Localizing any genuine real weak circle pair after the physical chart
change gives two global L² line fields with the actual weak derivative. -/
theorem localized_weak_pair {F G : CircleL2}
    (hFG : HasWeakAngularDeriv (complexify F) (complexify G))
    {sourceScale : ℝ} (hs : 0 < sourceScale) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ overlap e z c d ∩ (transition e z w c d) ⁻¹'
      Ioo (-sourceScale * Real.pi) (sourceScale * Real.pi)) :
    let u : ℝ → ℝ := fun t ↦ χ t * F (angleParameter sourceScale (transition e z w c d t))
    let v : ℝ → ℝ := fun t ↦ deriv χ t * F (angleParameter sourceScale (transition e z w c d t)) +
      χ t * deriv (transition e z w c d) t * (sourceScale⁻¹ * G (angleParameter sourceScale (transition e z w c d t)))
    MemLp u 2 volume ∧ MemLp v 2 volume ∧ HasWeakLineDerivAt volume u v 1 ∧
      tsupport u ∪ tsupport v ⊆ tsupport χ := by
  dsimp only
  let U := overlap e z c d ∩ (transition e z w c d) ⁻¹'
    Ioo (-sourceScale * Real.pi) (sourceScale * Real.pi)
  let u : ℝ → ℝ := fun t ↦ χ t * F (angleParameter sourceScale (transition e z w c d t))
  let v : ℝ → ℝ := fun t ↦ deriv χ t * F (angleParameter sourceScale (transition e z w c d t)) +
    χ t * deriv (transition e z w c d) t * (sourceScale⁻¹ * G (angleParameter sourceScale (transition e z w c d t)))
  have H : HasWeakLineDerivAtOnLocallyL2 volume u v 1 U := by
    have H := (weakLine_comp_locallyL2 e z w c d hz hw
      (BoundaryWeakParameter.weakLine_locallyL2_of_weakAngular hFG hs)).mul_smooth_locallyL2 hχ
    apply H.congr_on (fun _ _ ↦ rfl)
    intro t _
    dsimp only [v, Function.comp_apply]
    rw [fderiv_apply_one_eq_deriv]
    ring
  have hzero (t : ℝ) (ht : t ∉ tsupport χ) : u t = 0 ∧ v t = 0 := by
    simp only [u, v, image_eq_zero_of_notMem_tsupport ht, deriv_of_notMem_tsupport ht,
      zero_mul, add_zero, and_self]
  have huS : tsupport u ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro t ht
    by_contra hc
    exact ht ((hzero t hc).1)
  have hvS : tsupport v ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro t ht
    by_contra hc
    exact ht ((hzero t hc).2)
  have hmem (q : ℝ → ℝ) (hqS : tsupport q ⊆ tsupport χ)
      (hq : MemLp q 2 (volume.restrict (tsupport χ))) : MemLp q 2 volume := by
    have hi := (memLp_indicator_iff_restrict (isClosed_tsupport χ).measurableSet.nullMeasurableSet).mpr hq
    apply hi.ae_eq
    filter_upwards [] with t
    by_cases ht : t ∈ tsupport χ
    · exact indicator_of_mem ht q
    · rw [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport (fun H ↦ ht (hqS H))]
  have hU : IsOpen U := (transitionHomeomorph e z w c d hz hw).isOpen_inter_preimage isOpen_Ioo
  have hglob := WeakDerivChangeOfVariables.HasWeakLineDerivAtOn.toGlobal_of_compact_supp hU
    (huS.trans hχU) (hvS.trans hχU)
    (hχc.of_isClosed_subset ((isClosed_tsupport u).union (isClosed_tsupport v))
      (union_subset huS hvS)) H.1
  exact ⟨hmem u huS (H.2 _ hχc hχU).1, hmem v hvS (H.2 _ hχc hχU).2,
    hglob, union_subset huS hvS⟩

include hz hw in
/-- The full H¹ field has a genuine H¹ localized pullback at both prescribed
scales, with exact value and weak derivative readings. -/
theorem exists_pullback {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ overlap e z c d)
    {sourceScale targetScale : ℝ} (hs : 0 < sourceScale) (ht : 0 < targetScale)
    (hwindow : transition e z w c d '' K ⊆ Ioo (-sourceScale * Real.pi) (sourceScale * Real.pi))
    (hKI : K ⊆ Ioc (-targetScale * Real.pi) (targetScale * Real.pi))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (f : ConjugateSymmetricFiniteHs Unit 1) :
    ∃ g : ConjugateSymmetricFiniteHs Unit 1,
      ((circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) g : AddCircle (2 * Real.pi) → ℝ)
        =ᵐ[CircleMeasure] fun θ ↦ χ (parameter targetScale θ) *
          circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f
            (angleParameter sourceScale (transition e z w c d (parameter targetScale θ)))) ∧
      ((BoundaryH1WeakGraph.derivative g : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ targetScale *
          (deriv χ (parameter targetScale θ) * circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f
            (angleParameter sourceScale (transition e z w c d (parameter targetScale θ))) +
          χ (parameter targetScale θ) * deriv (transition e z w c d) (parameter targetScale θ) *
            (sourceScale⁻¹ * BoundaryH1WeakGraph.derivative f
              (angleParameter sourceScale (transition e z w c d (parameter targetScale θ)))))) := by
  let F := circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f
  let G := BoundaryH1WeakGraph.derivative f
  let u : ℝ → ℝ := fun t ↦ χ t * F (angleParameter sourceScale (transition e z w c d t))
  let v : ℝ → ℝ := fun t ↦ deriv χ t * F (angleParameter sourceScale (transition e z w c d t)) +
    χ t * deriv (transition e z w c d) t * (sourceScale⁻¹ * G (angleParameter sourceScale (transition e z w c d t)))
  have hχc := hK.of_isClosed_subset (isClosed_tsupport χ) hχK
  have hχU : tsupport χ ⊆ overlap e z c d ∩ (transition e z w c d) ⁻¹'
      Ioo (-sourceScale * Real.pi) (sourceScale * Real.pi) :=
    fun t htχ ↦ ⟨hKU (hχK htχ), hwindow (mem_image_of_mem _ (hχK htχ))⟩
  obtain ⟨hu, hv, huv, hsupp⟩ := localized_weak_pair e z w c d hz hw
    (BoundaryH1WeakGraph.derivative_weak f) hs hχ hχc hχU
  have huS : tsupport u ⊆ tsupport χ := fun _ H ↦ hsupp (Or.inl H)
  have hvS : tsupport v ⊆ tsupport χ := fun _ H ↦ hsupp (Or.inr H)
  let A := periodize ht (hu.toLp u)
  let D := targetScale • periodize ht (hv.toLp v)
  have hA : (A : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] u ∘ parameter targetScale :=
    periodize_coe_ae ht _ hu.coeFn_toLp
  have hD : (D : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      fun θ ↦ targetScale * v (parameter targetScale θ) := by
    filter_upwards [Lp.coeFn_smul targetScale (periodize ht (hv.toLp v)),
      periodize_coe_ae ht (hv.toLp v) hv.coeFn_toLp] with θ hsθ hvθ
    exact hsθ.trans (congrArg (fun a : ℝ ↦ targetScale * a) hvθ)
  have hweak := BoundaryWeakPeriodization.weakAngular_of_weakLine hu hv huv
    (hχc.of_isClosed_subset (isClosed_tsupport u) huS)
    (hχc.of_isClosed_subset (isClosed_tsupport v) hvS) ht
    (fun t htI ↦ image_eq_zero_of_notMem_tsupport (f := u) (fun H ↦ htI (hKI (hχK (huS H)))))
    (fun t htI ↦ image_eq_zero_of_notMem_tsupport (f := v) (fun H ↦ htI (hKI (hχK (hvS H))))) hA hD
  obtain ⟨g, hg, _⟩ := BoundaryH1WeakGraph.exists_unique_of_weak A D hweak
  refine ⟨g, ?_, ?_⟩
  · rw [hg.1]
    exact hA
  · rw [hg.2]
    exact hD

end SteklovLean.FullChartBoundaryH1Pullback

/-- info: 'SteklovLean.FullChartBoundaryH1Pullback.localized_weak_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryH1Pullback.localized_weak_pair

/-- info: 'SteklovLean.FullChartBoundaryH1Pullback.exists_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryH1Pullback.exists_pullback
