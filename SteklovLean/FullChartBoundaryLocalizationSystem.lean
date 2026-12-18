module

public import SteklovLean.FullChartBoundaryPartition
public import SteklovLean.FullChartBoundaryLineLocalization
public import SteklovLean.FullChartGlobalBoundaryMeasure

@[expose] public section

/-!
# The smooth localization system on the prescribed physical boundary cover

The physical partition produces globally smooth compact line weights in the
original chart parameters. Their supports stay in the original boundary cores.
Returning these actual line weights to the boundary reconstructs one pointwise.
-/

noncomputable section

open Manifold Set Function Filter
open scoped Manifold Topology ContDiff NNReal

namespace SteklovLean.FullChartBoundaryLocalizationSystem

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryTransition FullChartBoundaryParameter FullChartBoundaryLineLocalization FullChartGlobalBoundaryMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)

/-- The real-line localization from the physical smooth partition, in its original chart. -/
def weight (i : Fin r) : ℝ → ℝ :=
  lineWeight e (P i).modelPoint (C.centres (P i).chartIndex) (Q.weights i)

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
private theorem support_subset_source (i : Fin r) :
    tsupport (Q.weights i) ⊆ (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source := by
  intro p hp
  simpa only [extChartAt_source] using (P i).core_subset_source (Q.support_subset_core i hp)

/-- The line weight is globally smooth, including across the chart-domain endpoints. -/
theorem smooth_weight (i : Fin r) : ContDiff ℝ ∞ (weight e C P Q i) :=
  contDiff_lineWeight e _ _ _ (P i).modelPoint_mem_frontier (Q.compact_support i)
    (support_subset_source e C P Q i) (Q.weights i).contMDiff

/-- Each true line localization has compact support. -/
theorem compact_weight (i : Fin r) : HasCompactSupport (weight e C P Q i) :=
  compact_lineWeight e _ _ _ (P i).modelPoint_mem_frontier (Q.compact_support i)
    (support_subset_source e C P Q i)

/-- The support stays in the coordinate image of the prescribed physical boundary core. -/
theorem support_weight (i : Fin r) : tsupport (weight e C P Q i) ⊆
    boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) '' coreBoundary e C (P i) := by
  apply (tsupport_lineWeight_subset e _ _ _ (P i).modelPoint_mem_frontier (Q.compact_support i)
    (support_subset_source e C P Q i)).trans
  exact image_mono (fun _ hp ↦ ⟨Q.support_subset_core i hp.1, hp.2⟩)

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The genuine line weights remain between zero and one. -/
theorem bounds_weight (i : Fin r) (t : ℝ) : weight e C P Q i t ∈ Icc (0 : ℝ) 1 :=
  lineWeight_bounds e _ _ _ (Q.bounds i) t

/-- Reading the line weight back through its actual source recovers the physical partition weight. -/
theorem physical_reading_weight (i : Fin r) {p : M}
    (hp : p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source.indicator
      (weight e C P Q i ∘ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)) p =
        Q.weights i p :=
  physical_reading e _ _ _ (P i).modelPoint_mem_frontier (support_subset_source e C P Q i) hp

/-- The actual source-extended line readings reconstruct one on the physical boundary. -/
theorem sum_physical_readings {p : M}
    (hp : p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    (∑ i, (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source.indicator
      (weight e C P Q i ∘ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)) p) = 1 := by
  simp only [physical_reading_weight e C P Q _ hp]
  exact Q.sum_eq_one hp

/-- Smooth compact physical geometry controls both the line weight and its derivative globally. -/
theorem exists_lipschitz_weight (i : Fin r) :
    ∃ L : ℝ≥0, LipschitzWith L (weight e C P Q i) ∧
      LipschitzWith L (deriv (weight e C P Q i)) :=
  exists_lipschitz_weight_deriv e _ _ _ (P i).modelPoint_mem_frontier (Q.compact_support i)
    (support_subset_source e C P Q i) (Q.weights i).contMDiff

/-- The first two ordinary derivatives of every genuine line weight admit
global finite nonnegative bounds. -/
theorem exists_deriv_bounds_weight (i : Fin r) :
    ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
      (∀ t, |deriv (weight e C P Q i) t| ≤ D₁) ∧
      (∀ t, |deriv (deriv (weight e C P Q i)) t| ≤ D₂) := by
  let w := weight e C P Q i
  have hw : ContDiff ℝ ∞ w := smooth_weight e C P Q i
  have hdw : ContDiff ℝ ∞ (deriv w) := by
    simpa only [fderiv_eq_smul_deriv, one_smul] using
      (hw.fderiv_right (by simp)).clm_apply
        (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ (1 : ℝ))
  have hddw : ContDiff ℝ ∞ (deriv (deriv w)) := by
    simpa only [fderiv_eq_smul_deriv, one_smul] using
      (hdw.fderiv_right (by simp)).clm_apply
        (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ (1 : ℝ))
  have hcw : HasCompactSupport w := compact_weight e C P Q i
  obtain ⟨C₁, hC₁⟩ := hcw.deriv.isCompact.exists_bound_of_continuousOn
    hdw.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := hcw.deriv.deriv.isCompact.exists_bound_of_continuousOn
    hddw.continuous.continuousOn
  refine ⟨max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ tsupport (deriv w)
    · simpa only [Real.norm_eq_abs] using (hC₁ t ht).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
      exact le_max_right _ _
  · intro t
    by_cases ht : t ∈ tsupport (deriv (deriv w))
    · simpa only [Real.norm_eq_abs] using (hC₂ t ht).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
      exact le_max_right _ _

end SteklovLean.FullChartBoundaryLocalizationSystem

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryLocalizationSystem.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizationSystem.weight

/-- info: 'SteklovLean.FullChartBoundaryLocalizationSystem.smooth_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizationSystem.smooth_weight

/-- info: 'SteklovLean.FullChartBoundaryLocalizationSystem.compact_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizationSystem.compact_weight

/-- info: 'SteklovLean.FullChartBoundaryLocalizationSystem.support_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizationSystem.support_weight

/-- info: 'SteklovLean.FullChartBoundaryLocalizationSystem.bounds_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizationSystem.bounds_weight

/-- info: 'SteklovLean.FullChartBoundaryLocalizationSystem.physical_reading_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizationSystem.physical_reading_weight

/-- info: 'SteklovLean.FullChartBoundaryLocalizationSystem.sum_physical_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizationSystem.sum_physical_readings

/-- info: 'SteklovLean.FullChartBoundaryLocalizationSystem.exists_lipschitz_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizationSystem.exists_lipschitz_weight

/-- info: 'SteklovLean.FullChartBoundaryLocalizationSystem.exists_deriv_bounds_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizationSystem.exists_deriv_bounds_weight

end AxiomCheck
