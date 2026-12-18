module

public import SteklovLean.FullChartPhysicalBoundaryMeasure
public import Mathlib.Analysis.Calculus.Deriv.Support

@[expose] public section

/-!
# Smooth physical localizations in the true boundary line parameter

A compactly supported smooth physical weight inside a chart source gives
a globally smooth, compactly supported real-line weight after zero extension.
Its actual support is controlled by the coordinate image of the physical
boundary support. Direct readings and chart transitions are literal identities.
-/

noncomputable section

open Manifold Set Function Filter
open scoped Manifold Topology ContDiff NNReal

namespace SteklovLean.FullChartBoundaryLineLocalization

open FullChartBoundaryParameter FullChartBoundaryTransition FullChartPhysicalBoundaryMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] (c : M) (f : M → ℝ)

/-- Read a physical weight in the valid chart parameter and extend it by zero. -/
def lineWeight : ℝ → ℝ := (parameterDomain e z c).indicator (f ∘ physicalPoint e z c)

/-- On every valid parameter the zero extension retains the original physical value. -/
theorem lineWeight_apply {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    lineWeight e z c f t = f (physicalPoint e z c t) := indicator_of_mem ht _

/-- Bounds on the physical weight survive the genuine zero extension. -/
theorem lineWeight_bounds (hf : ∀ p, f p ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    lineWeight e z c f t ∈ Icc (0 : ℝ) 1 := by
  by_cases ht : t ∈ parameterDomain e z c
  · rw [lineWeight_apply e z c f ht]
    exact hf _
  · simp only [lineWeight, indicator_of_notMem ht, mem_Icc, le_refl, zero_le_one, and_self]

variable [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ (chartAt (EuclideanHalfSpace 2) c).source)

include hfc hfs in
private theorem compact_parameter_image : IsCompact (boundaryCoordinate e z c '' (tsupport f ∩ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :=
  isCompact_coordinate_image e z c
    (hfc.inter_right (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞) (by simp)))
    (fun _ hp ↦ hfs hp.1)

include hz hfs in
private theorem parameter_image_subset_domain : (boundaryCoordinate e z c '' (tsupport f ∩ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) ⊆ parameterDomain e z c := by
  rintro _ ⟨p, hp, rfl⟩
  exact boundaryCoordinate_mem_domain e z c hz (hfs hp.1) hp.2

include hz hfc hfs in
/-- The true topological support stays inside the compact physical boundary support image. -/
theorem tsupport_lineWeight_subset : tsupport (lineWeight e z c f) ⊆ (boundaryCoordinate e z c '' (tsupport f ∩ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) := by
  apply closure_minimal _ (compact_parameter_image e z c f hfc hfs).isClosed
  intro t ht
  have htD : t ∈ parameterDomain e z c := by
    by_contra hn
    exact ht (indicator_of_notMem hn _)
  refine ⟨physicalPoint e z c t, ⟨?_, physicalPoint_isBoundaryPoint e z c hz htD⟩,
    boundaryCoordinate_physicalPoint e z c htD⟩
  apply subset_tsupport
  simpa only [mem_support, lineWeight_apply e z c f htD] using ht

include hz hfc hfs in
/-- The zero-extended physical weight has compact support on the real line. -/
theorem compact_lineWeight : HasCompactSupport (lineWeight e z c f) :=
  (compact_parameter_image e z c f hfc hfs).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_lineWeight_subset e z c f hz hfc hfs)

include hz hfc hfs in
/-- Smoothness holds across the ends of the chart domain because the actual
compact support lies strictly inside that open parameter domain. -/
theorem contDiff_lineWeight
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ) ∞ f) :
    ContDiff ℝ ∞ (lineWeight e z c f) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ parameterDomain e z c
  · have H := (hf.contMDiffAt.comp t (contMDiffAt_physicalPoint_smooth e z c hz ht)).contDiffAt
    apply H.congr_of_eventuallyEq
    filter_upwards [(isOpen_parameterDomain e z c hz).mem_nhds ht] with u hu
    exact lineWeight_apply e z c f hu
  · have hn : t ∉ tsupport (lineWeight e z c f) := fun h ↦ ht
      (parameter_image_subset_domain e z c f hz hfs (tsupport_lineWeight_subset e z c f hz hfc hfs h))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hn)

include hz hfs in
/-- Returning the line weight to the physical boundary, with the actual
chart-source zero extension, recovers the physical weight pointwise. -/
theorem physical_reading {p : M} (hp : p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    (chartAt (EuclideanHalfSpace 2) c).source.indicator
      (lineWeight e z c f ∘ boundaryCoordinate e z c) p = f p := by
  by_cases hs : p ∈ (chartAt (EuclideanHalfSpace 2) c).source
  · rw [indicator_of_mem hs, comp_apply,
      lineWeight_apply e z c f (boundaryCoordinate_mem_domain e z c hz hs hp),
      physicalPoint_boundaryCoordinate e z c hz hs hp]
  · rw [indicator_of_notMem hs]
    exact (notMem_support.mp (fun h ↦ hs (hfs (subset_tsupport f h)))).symm

include hz in
/-- Two actual chart parameters read the same physical weight on their overlap. -/
theorem lineWeight_change_chart (w : E) (d : M)
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    lineWeight e z c f t =
      lineWeight e w d f (transition e z w c d t) := by
  rw [lineWeight_apply e z c f ht.1,
    lineWeight_apply e w d f (transition_mem_overlap e z w c d hz hw ht).1,
    physicalPoint_transition e z w c d hz hw ht]

include hz hfc hfs in
/-- Both the real localization and its first derivative have global
Lipschitz bounds, derived from smooth compact support. -/
theorem exists_lipschitz_weight_deriv
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ) ∞ f) :
    ∃ L : ℝ≥0, LipschitzWith L (lineWeight e z c f) ∧ LipschitzWith L (deriv (lineWeight e z c f)) := by
  have hC := compact_lineWeight e z c f hz hfc hfs
  have hD := contDiff_lineWeight e z c f hz hfc hfs hf
  obtain ⟨L0, h0⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hC hD (by decide)
  obtain ⟨L1, h1⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hC.deriv
    (contDiff_infty_iff_deriv.mp hD).2 (by decide)
  exact ⟨max L0 L1, h0.weaken (le_max_left _ _), h1.weaken (le_max_right _ _)⟩

end SteklovLean.FullChartBoundaryLineLocalization

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryLineLocalization.lineWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLineLocalization.lineWeight

/-- info: 'SteklovLean.FullChartBoundaryLineLocalization.lineWeight_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLineLocalization.lineWeight_apply

/-- info: 'SteklovLean.FullChartBoundaryLineLocalization.lineWeight_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLineLocalization.lineWeight_bounds

/-- info: 'SteklovLean.FullChartBoundaryLineLocalization.tsupport_lineWeight_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLineLocalization.tsupport_lineWeight_subset

/-- info: 'SteklovLean.FullChartBoundaryLineLocalization.compact_lineWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLineLocalization.compact_lineWeight

/-- info: 'SteklovLean.FullChartBoundaryLineLocalization.contDiff_lineWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLineLocalization.contDiff_lineWeight

/-- info: 'SteklovLean.FullChartBoundaryLineLocalization.physical_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLineLocalization.physical_reading

/-- info: 'SteklovLean.FullChartBoundaryLineLocalization.lineWeight_change_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLineLocalization.lineWeight_change_chart

/-- info: 'SteklovLean.FullChartBoundaryLineLocalization.exists_lipschitz_weight_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLineLocalization.exists_lipschitz_weight_deriv

end AxiomCheck
