module

public import SteklovLean.FullChartBoundaryPlateau
public import SteklovLean.FullChartBoundaryLocalizationSystem
public import SteklovLean.FullChartFiniteBoundaryOverlap

@[expose] public section

/-!
# Genuine smooth weights for comparing two physical boundary descriptions

A target partition weight times a source plateau is supported on the actual
compact chart overlap. Its line reading is globally smooth and compact.
The inserted plateau leaves the original source partition weight unchanged.
-/

noncomputable section

open Manifold Set Function Filter
open scoped Manifold Topology ContDiff

namespace SteklovLean.FullChartBoundaryOverlapWeights

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartFiniteBoundaryOverlap FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryLineLocalization FullChartBoundaryLocalizationSystem

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r r' : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (P' : Fin r' → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q' : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P')
  (R : Plateau Q')

/-- Read the actual product of a target weight and a source plateau. -/
def coefficient (i : Fin r) (j : Fin r') : ℝ → ℝ :=
  lineWeight e (P i).modelPoint (C.centres (P i).chartIndex)
    (fun p ↦ Q.weights i p * R.cutoff j p)

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
private theorem product_source (i : Fin r) (j : Fin r') :
    tsupport (fun p ↦ Q.weights i p * R.cutoff j p) ⊆
      (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source := by
  intro p hp
  simpa only [extChartAt_source] using
    (P i).core_subset_source (Q.support_subset_core i (tsupport_mul_subset_left hp))

/-- Each real overlap coefficient is globally smooth, including its zero extension. -/
theorem smooth_coefficient (i : Fin r) (j : Fin r') :
    ContDiff ℝ ∞ (coefficient e C P Q P' Q' R i j) :=
  contDiff_lineWeight e _ _ _ (P i).modelPoint_mem_frontier (Q.compact_support i).mul_right
    (product_source e C P Q P' Q' R i j) ((Q.weights i).contMDiff.mul (R.cutoff j).contMDiff)

/-- Its topological support is in the actual compact physical overlap. -/
theorem support_coefficient (i : Fin r) (j : Fin r') :
    tsupport (coefficient e C P Q P' Q' R i j) ⊆ parameters e C (P i) (P' j) := by
  apply (tsupport_lineWeight_subset e _ _ _ (P i).modelPoint_mem_frontier
    (Q.compact_support i).mul_right (product_source e C P Q P' Q' R i j)).trans
  apply image_mono
  intro p hp
  exact ⟨⟨Q.support_subset_core i (tsupport_mul_subset_left hp.1),
    (P' j).region_subset_core (R.support_region j (tsupport_mul_subset_right hp.1))⟩, hp.2⟩

/-- Compactness follows from the original physical support. -/
theorem compact_coefficient (i : Fin r) (j : Fin r') :
    HasCompactSupport (coefficient e C P Q P' Q' R i j) :=
  compact_lineWeight e _ _ _ (P i).modelPoint_mem_frontier (Q.compact_support i).mul_right
    (product_source e C P Q P' Q' R i j)

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The coefficient reads the true target localization times the source plateau,
with zero target localization outside its valid parameter domain. -/
theorem coefficient_reading (i : Fin r) (j : Fin r') (t : ℝ) :
    coefficient e C P Q P' Q' R i j t = weight e C P Q i t *
      R.cutoff j (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t) := by
  by_cases ht : t ∈ parameterDomain e (P i).modelPoint (C.centres (P i).chartIndex)
  · simp only [coefficient, weight, lineWeight_apply e _ _ _ ht]
  · simp only [coefficient, weight, lineWeight, indicator_of_notMem ht, zero_mul]

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- Inserting the plateau does not change the original partition decomposition. -/
theorem coefficient_mul_source_weight (i : Fin r) (j : Fin r') (t : ℝ) :
    coefficient e C P Q P' Q' R i j t *
      Q'.weights j (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t) =
    weight e C P Q i t *
      Q'.weights j (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t) := by
  rw [coefficient_reading, mul_assoc, R.mul_weight]

end SteklovLean.FullChartBoundaryOverlapWeights

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryOverlapWeights.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryOverlapWeights.coefficient

/-- info: 'SteklovLean.FullChartBoundaryOverlapWeights.smooth_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryOverlapWeights.smooth_coefficient

/-- info: 'SteklovLean.FullChartBoundaryOverlapWeights.support_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryOverlapWeights.support_coefficient

/-- info: 'SteklovLean.FullChartBoundaryOverlapWeights.compact_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryOverlapWeights.compact_coefficient

/-- info: 'SteklovLean.FullChartBoundaryOverlapWeights.coefficient_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryOverlapWeights.coefficient_reading

/-- info: 'SteklovLean.FullChartBoundaryOverlapWeights.coefficient_mul_source_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryOverlapWeights.coefficient_mul_source_weight

end AxiomCheck
