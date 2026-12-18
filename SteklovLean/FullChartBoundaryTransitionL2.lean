module

public import SteklovLean.FullChartBoundaryTransitionMeasure
public import SteklovLean.FullChartBoundaryTransitionBounds

@[expose] public section

/-!
# Bounded L² pullback by the actual physical boundary chart transition

The Jacobian lower bound on the genuine compact overlap controls the mapped
line measure. A measurable representative of the transition yields the actual
bounded linear pullback of L² classes. The final geometric constructor assumes
no measure comparison, norm bound, or representative compatibility.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryTransitionL2

open FullChartBoundaryTransition FullChartBoundaryTransitionMeasure FullChartBoundaryTransitionBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ overlap e z c d)

include hz hw hK hKU in
/-- The true Jacobian identity on the compact parameter buffer. -/
theorem map_jacobian :
    Measure.map (transition e z w c d)
      ((volume.restrict K).withDensity fun t ↦ ENNReal.ofReal |deriv (transition e z w c d) t|) =
      volume.restrict (transition e z w c d '' K) := by
  simpa only [ContinuousLinearMap.det_toSpanSingleton] using
    map_withDensity_abs_det_fderiv_eq_addHaar volume hK.measurableSet.nullMeasurableSet
      (fun t ht ↦ ((contDiffAt_transition e z w c d hz (hKU ht)).differentiableAt
        (by simp)).hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt)
      ((transitionHomeomorph e z w c d hz hw).injOn.mono hKU)

include hz hw hK hKU in
/-- A lower bound for the genuine absolute Jacobian controls the compact
pullback measure; the later constructor derives this bound from geometry. -/
theorem map_le_of_jacobian_lower {a : ℝ} (ha : 0 < a)
    (hlower : ∀ t ∈ K, a ≤ |deriv (transition e z w c d) t|) :
    Measure.map (transition e z w c d) (volume.restrict K) ≤
      ENNReal.ofReal a⁻¹ • (volume : Measure ℝ) := by
  let J := fun t ↦ ENNReal.ofReal |deriv (transition e z w c d) t|
  have hm : AEMeasurable (transition e z w c d) (volume.restrict K) :=
    (show ContinuousOn (transition e z w c d) K from fun t ht ↦
      (contDiffAt_transition e z w c d hz (hKU ht)).continuousAt.continuousWithinAt).aemeasurable
      hK.measurableSet
  have hmJ : AEMeasurable (transition e z w c d) ((volume.restrict K).withDensity J) :=
    hm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hμ : ENNReal.ofReal a • volume.restrict K ≤ (volume.restrict K).withDensity J := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    exact ENNReal.ofReal_le_ofReal (hlower t ht)
  apply Measure.le_iff.mpr
  intro A hA
  have H := hμ ((transition e z w c d) ⁻¹' A)
  rw [Measure.smul_apply, smul_eq_mul] at H
  rw [← Measure.map_apply_of_aemeasurable hmJ hA] at H
  change ENNReal.ofReal a * (volume.restrict K) ((transition e z w c d) ⁻¹' A) ≤
    (Measure.map (transition e z w c d) ((volume.restrict K).withDensity J)) A at H
  rw [show Measure.map (transition e z w c d) ((volume.restrict K).withDensity J) =
      volume.restrict (transition e z w c d '' K) from map_jacobian e z w c d hz hw hK hKU] at H
  have H' := H.trans (Measure.restrict_apply_le _ _)
  rw [Measure.map_apply_of_aemeasurable hm hA, Measure.smul_apply, smul_eq_mul]
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  calc
    _ = (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a *
        (volume.restrict K) ((transition e z w c d) ⁻¹' A)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal a)⁻¹ * volume A := by gcongr
    _ = _ := by rw [ENNReal.ofReal_inv_of_pos ha]

include hz hw hK hKU in
/-- The finite measure comparison is derived from the compact physical
chart geometry before an L² input is given. -/
theorem exists_map_bound :
    ∃ B : ℝ, 0 < B ∧ Measure.map (transition e z w c d) (volume.restrict K) ≤
      ENNReal.ofReal B • (volume : Measure ℝ) := by
  obtain ⟨a, _, ha, _, H⟩ := exists_jacobian_bounds e z w c d hz hw hK hKU
  exact ⟨a⁻¹, inv_pos.mpr ha, map_le_of_jacobian_lower e z w c d hz hw hK hKU ha
    (fun t ht ↦ (H t ht).1)⟩


include hz hw hK hKU in
/-- The actual distinct-chart composition is a bounded linear map of real
L² classes on every compact physical overlap. All auxiliary measure bounds
are derived from geometry, and its representative is the literal pullback. -/
theorem exists_bounded_pullback :
    ∃ T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict K),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Lp ℝ 2 (volume : Measure ℝ),
        ‖T f‖ ≤ B * ‖f‖ ∧
        (T f : ℝ → ℝ) =ᵐ[volume.restrict K] fun t ↦ (f : ℝ → ℝ) (transition e z w c d t) := by
  classical
  let φ : ℝ → ℝ := K.piecewise (transition e z w c d) 0
  have hm : Measurable φ :=
    (show ContinuousOn (transition e z w c d) K from fun t ht ↦
      (contDiffAt_transition e z w c d hz (hKU ht)).continuousAt.continuousWithinAt).measurable_piecewise
      continuous_zero.continuousOn hK.measurableSet
  have he : φ =ᵐ[volume.restrict K] transition e z w c d := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    exact piecewise_eq_of_mem K _ _ ht
  obtain ⟨B, _, hB⟩ := exists_map_bound e z w c d hz hw hK hKU
  have hφ : Measure.map φ (volume.restrict K) ≤ ENNReal.ofReal B • (volume : Measure ℝ) := by
    rw [Measure.map_congr he]
    exact hB
  let P : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (Measure.map φ (volume.restrict K)) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hφ
  have hMP : MeasurePreserving φ (volume.restrict K) (Measure.map φ (volume.restrict K)) :=
    ⟨hm, rfl⟩
  let T := (Lp.compMeasurePreservingₗᵢ ℝ φ hMP).toContinuousLinearMap.comp P
  refine ⟨T, ‖T‖, norm_nonneg _, fun f ↦ ⟨T.le_opNorm f, ?_⟩⟩
  have hP := hMP.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hφ f)
  have hT := Lp.coeFn_compMeasurePreserving (P f) hMP
  change (Lp.compMeasurePreserving φ hMP (P f) : ℝ → ℝ) =ᵐ[volume.restrict K] _
  filter_upwards [hT, hP, he] with t hT hP he
  exact hT.trans (hP.trans (congrArg (fun t ↦ (f : ℝ → ℝ) t) he))

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The actual almost-everywhere pullback determines this operator uniquely. -/
theorem pullback_unique
    (T P : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict K))
    (hT : ∀ f, (T f : ℝ → ℝ) =ᵐ[volume.restrict K]
      fun t ↦ (f : ℝ → ℝ) (transition e z w c d t))
    (hP : ∀ f, (P f : ℝ → ℝ) =ᵐ[volume.restrict K]
      fun t ↦ (f : ℝ → ℝ) (transition e z w c d t)) : T = P := by
  apply ContinuousLinearMap.ext
  intro f
  exact Lp.ext ((hT f).trans (hP f).symm)

end SteklovLean.FullChartBoundaryTransitionL2

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryTransitionL2.map_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionL2.map_jacobian

/-- info: 'SteklovLean.FullChartBoundaryTransitionL2.map_le_of_jacobian_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionL2.map_le_of_jacobian_lower

/-- info: 'SteklovLean.FullChartBoundaryTransitionL2.exists_map_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionL2.exists_map_bound

/-- info: 'SteklovLean.FullChartBoundaryTransitionL2.exists_bounded_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionL2.exists_bounded_pullback

/-- info: 'SteklovLean.FullChartBoundaryTransitionL2.pullback_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionL2.pullback_unique

end AxiomCheck
