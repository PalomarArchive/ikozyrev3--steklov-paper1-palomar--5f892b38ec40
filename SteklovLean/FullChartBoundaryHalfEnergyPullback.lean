module

public import SteklovLean.BoundaryLineHalfEnergyLocalization
public import SteklovLean.FullChartBoundaryTransitionL2

@[expose] public section

/-!
# Local half-order energy under the physical boundary transition

The constants come from compact chart geometry before the boundary function
is given. Both variables of the target energy remain in the actual image of
the compact overlap. This is a local double-energy estimate; it does not yet
assert boundedness of a globally periodized fractional Sobolev operator.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace SteklovLean.FullChartBoundaryHalfEnergyPullback

open FullChartBoundaryTransition FullChartBoundaryTransitionBounds
open FullChartBoundaryTransitionL2 BoundaryLineHalfEnergy
open BoundaryLineHalfEnergyLocalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ overlap e z c d)

include hz hw hK hKU in
/-- The compact pushforward bound retains its exact target image. -/
theorem exists_map_bound_on_image :
    ∃ B : ℝ, 0 < B ∧ Measure.map (transition e z w c d) (volume.restrict K) ≤
      ENNReal.ofReal B • volume.restrict (transition e z w c d '' K) := by
  obtain ⟨B, hB, hbound⟩ := exists_map_bound e z w c d hz hw hK hKU
  have hm : AEMeasurable (transition e z w c d) (volume.restrict K) :=
    (show ContinuousOn (transition e z w c d) K from fun t ht ↦
      (contDiffAt_transition e z w c d hz (hKU ht)).continuousAt.continuousWithinAt).aemeasurable
      hK.measurableSet
  have hI := (isCompact_transition_image e z w c d hz hK hKU).measurableSet
  have hmem : ∀ᵐ s ∂Measure.map (transition e z w c d) (volume.restrict K),
      s ∈ transition e z w c d '' K := by
    apply (ae_map_iff hm hI).mpr
    filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    exact mem_image_of_mem _ ht
  refine ⟨B, hB, ?_⟩
  calc
    _ = (Measure.map (transition e z w c d) (volume.restrict K)).restrict
        (transition e z w c d '' K) := (Measure.restrict_eq_self_of_ae_mem hmem).symm
    _ ≤ (ENNReal.ofReal B • (volume : Measure ℝ)).restrict
        (transition e z w c d '' K) := Measure.restrict_mono subset_rfl hbound
    _ = _ := Measure.restrict_smul _ _ _

include hz hw hK hKU in
/-- Actual nonlinear chart pullback controls the local H¹/² double energy.
There is no assumed fractional norm estimate or regularity of the input. -/
theorem exists_energy_comp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ, Measurable f →
      energy (volume.restrict K) (f ∘ transition e z w c d) ≤
        ENNReal.ofReal C * energy (volume.restrict (transition e z w c d '' K)) f := by
  classical
  obtain ⟨L, _, hLpos, _, hL, _, _⟩ := exists_bilipschitz_on_compact e z w c d hz hw hK hKU
  obtain ⟨B, hBpos, hB⟩ := exists_map_bound_on_image e z w c d hz hw hK hKU
  let φ : ℝ → ℝ := K.piecewise (transition e z w c d) 0
  have hm : Measurable φ :=
    (show ContinuousOn (transition e z w c d) K from fun t ht ↦
      (contDiffAt_transition e z w c d hz (hKU ht)).continuousAt.continuousWithinAt).measurable_piecewise
      continuous_zero.continuousOn hK.measurableSet
  have he : φ =ᵐ[volume.restrict K] transition e z w c d := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    exact piecewise_eq_of_mem K _ _ ht
  have hφ : LipschitzOnWith L φ K := by
    intro s hs t ht
    simpa only [φ, piecewise_eq_of_mem K _ _ hs, piecewise_eq_of_mem K _ _ ht] using hL hs ht
  have hmap : Measure.map φ (volume.restrict K) ≤
      ENNReal.ofReal B • volume.restrict (transition e z w c d '' K) := by
    rw [Measure.map_congr he]
    exact hB
  refine ⟨(L : ℝ) ^ 2 * B ^ 2, mul_pos (sq_pos_of_pos (by exact_mod_cast hLpos))
    (sq_pos_of_pos hBpos), fun f hf ↦ ?_⟩
  have H := energy_comp_le hK.measurableSet hm hφ hmap hf
  rw [energy_congr_ae (he.fun_comp f)] at H
  have hC : ENNReal.ofReal ((L : ℝ) ^ 2 * B ^ 2) =
      ENNReal.ofReal ((L : ℝ) ^ 2) * (ENNReal.ofReal B * ENNReal.ofReal B) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hBpos.le]
    ring
  rwa [hC]

include hz hw hK hKU in
/-- The matching L² energy estimate also uses only the true image of K. -/
theorem exists_squareIntegral_comp_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ f : ℝ → ℝ, Measurable f →
      squareIntegral (volume.restrict K) (f ∘ transition e z w c d) ≤
        ENNReal.ofReal B * squareIntegral (volume.restrict (transition e z w c d '' K)) f := by
  obtain ⟨B, hBpos, hB⟩ := exists_map_bound_on_image e z w c d hz hw hK hKU
  have hm : AEMeasurable (transition e z w c d) (volume.restrict K) :=
    (show ContinuousOn (transition e z w c d) K from fun t ht ↦
      (contDiffAt_transition e z w c d hz (hKU ht)).continuousAt.continuousWithinAt).aemeasurable
      hK.measurableSet
  refine ⟨B, hBpos, fun f hf ↦ ?_⟩
  have hq : Measurable (fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hf.norm.pow_const 2)
  calc
    _ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)
        ∂Measure.map (transition e z w c d) (volume.restrict K) :=
      (lintegral_map' hq.aemeasurable hm).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)
        ∂(ENNReal.ofReal B • volume.restrict (transition e z w c d '' K)) := by gcongr
    _ = _ := by simp only [lintegral_smul_measure, smul_eq_mul, squareIntegral]

include hz hw hK hKU in
/-- A cutoff supported in the compact overlap gives an estimate on any
compact ambient parameter window containing it. Mixed pairs are included;
the right side involves only the actual image of the overlap buffer. -/
theorem exists_localized_energy_bound {I : Set ℝ} (hI : IsCompact I) (hKI : K ⊆ I)
    {χ : ℝ → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ)
    {A : ℝ} (hA : ∀ x ∈ K, ‖χ x‖ ≤ A) (hzero : ∀ x ∉ K, χ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → ℝ, Measurable f →
      energy (volume.restrict I) (fun x ↦ χ x * f (transition e z w c d x)) ≤
        ENNReal.ofReal C * (energy (volume.restrict (transition e z w c d '' K)) f +
          squareIntegral (volume.restrict (transition e z w c d '' K)) f) := by
  classical
  obtain ⟨D, _, hD⟩ := exists_energy_comp_bound e z w c d hz hw hK hKU
  obtain ⟨B, _, hB⟩ := exists_squareIntegral_comp_bound e z w c d hz hw hK hKU
  let μ : Measure ℝ := volume.restrict I
  let ν : Measure ℝ := volume.restrict (transition e z w c d '' K)
  let a : ℝ≥0∞ := ENNReal.ofReal (2 * A ^ 2) * ENNReal.ofReal D
  let b : ℝ≥0∞ := ENNReal.ofReal (2 * (L : ℝ) ^ 2) *
    (ENNReal.ofReal B * μ univ + μ univ * ENNReal.ofReal B)
  have hμ : μ univ < (∞ : ℝ≥0∞) := by
    simpa only [μ, Measure.restrict_apply_univ] using hI.measure_lt_top
  have ha : a < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hb : b < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ,
      ENNReal.mul_lt_top hμ ENNReal.ofReal_lt_top⟩)
  let φ : ℝ → ℝ := K.piecewise (transition e z w c d) 0
  have hm : Measurable φ :=
    (show ContinuousOn (transition e z w c d) K from fun t ht ↦
      (contDiffAt_transition e z w c d hz (hKU ht)).continuousAt.continuousWithinAt).measurable_piecewise
      continuous_zero.continuousOn hK.measurableSet
  have he : φ =ᵐ[volume.restrict K] transition e z w c d := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    exact piecewise_eq_of_mem K _ _ ht
  have hrestrict : μ.restrict K = volume.restrict K := Measure.restrict_restrict_of_subset hKI
  have hab : a + b < (∞ : ℝ≥0∞) := ENNReal.add_lt_top.mpr ⟨ha, hb⟩
  refine ⟨(a + b).toReal, ENNReal.toReal_nonneg, fun f hf ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hab.ne]
  have heq : (fun x ↦ χ x * K.indicator (f ∘ φ) x) =
      (fun x ↦ χ x * f (transition e z w c d x)) := by
    funext x
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx, comp_apply, φ, piecewise_eq_of_mem K _ _ hx]
    · simp only [indicator_of_notMem hx, hzero x hx, zero_mul]
  have H := energy_mul_indicator_le (μ := μ) hK.measurableSet hχ hA hzero (hf.comp hm)
  rw [heq, hrestrict, energy_congr_ae (he.fun_comp f)] at H
  have hsq : squareIntegral (volume.restrict K) (f ∘ φ) =
      squareIntegral (volume.restrict K) (f ∘ transition e z w c d) :=
    lintegral_congr_ae ((he.fun_comp f).fun_comp (fun y ↦ ENNReal.ofReal (‖y‖ ^ 2)))
  rw [hsq] at H
  calc
    _ ≤ _ := H
    _ ≤ ENNReal.ofReal (2 * A ^ 2) * (ENNReal.ofReal D * energy ν f) +
        ENNReal.ofReal (2 * (L : ℝ) ^ 2) *
          (ENNReal.ofReal B * squareIntegral ν f * μ univ +
            μ univ * (ENNReal.ofReal B * squareIntegral ν f)) := by
      gcongr
      · exact hD f hf
      · exact hB f hf
      · exact hB f hf
    _ = a * energy ν f + b * squareIntegral ν f := by dsimp only [a, b]; ring
    _ ≤ (a + b) * (energy ν f + squareIntegral ν f) := by
      calc
        _ ≤ (a + b) * energy ν f + (a + b) * squareIntegral ν f := by
          have hleft : a ≤ a + b := le_add_right le_rfl
          have hright : b ≤ a + b := le_add_left le_rfl
          gcongr
        _ = _ := by rw [mul_add]

include hz hw hK hKU in
/-- Finite source L² and half-order energy give finite localized target
energy without presupposing target fractional regularity. -/
theorem localized_energy_lt_top {I : Set ℝ} (hI : IsCompact I) (hKI : K ⊆ I)
    {χ : ℝ → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ)
    {A : ℝ} (hA : ∀ x ∈ K, ‖χ x‖ ≤ A) (hzero : ∀ x ∉ K, χ x = 0)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hE : energy (volume.restrict (transition e z w c d '' K)) f < (∞ : ℝ≥0∞))
    (hS : squareIntegral (volume.restrict (transition e z w c d '' K)) f < (∞ : ℝ≥0∞)) :
    energy (volume.restrict I) (fun x ↦ χ x * f (transition e z w c d x)) < (∞ : ℝ≥0∞) := by
  obtain ⟨C, _, hC⟩ := exists_localized_energy_bound e z w c d hz hw hK hKU hI hKI hχ hA hzero
  exact (hC f hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hE, hS⟩))

end SteklovLean.FullChartBoundaryHalfEnergyPullback

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryHalfEnergyPullback.exists_map_bound_on_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryHalfEnergyPullback.exists_map_bound_on_image

/-- info: 'SteklovLean.FullChartBoundaryHalfEnergyPullback.exists_energy_comp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryHalfEnergyPullback.exists_energy_comp_bound

/-- info: 'SteklovLean.FullChartBoundaryHalfEnergyPullback.exists_squareIntegral_comp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryHalfEnergyPullback.exists_squareIntegral_comp_bound

/-- info: 'SteklovLean.FullChartBoundaryHalfEnergyPullback.exists_localized_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryHalfEnergyPullback.exists_localized_energy_bound

/-- info: 'SteklovLean.FullChartBoundaryHalfEnergyPullback.localized_energy_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryHalfEnergyPullback.localized_energy_lt_top

end AxiomCheck
