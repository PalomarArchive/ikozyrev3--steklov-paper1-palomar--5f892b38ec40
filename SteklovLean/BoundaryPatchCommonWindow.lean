module

public import SteklovLean.FullChartBoundaryLocalizationSystem

@[expose] public section

/-! # A common parameter window for the prescribed physical patches
The old compactness proof is independent of the metric and its measure.
-/
noncomputable section
set_option autoImplicit false
open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.BoundaryPatchCommonWindow
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryParameter
open FullChartBoundaryTransition
open FullChartGlobalBoundaryMeasure
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Compactness constructs a common genuine parameter window above any
prescribed lower bound, for the already selected finite physical patches. -/
theorem exists_common_window (lower : ℝ) :
    ∃ scale : ℝ, 0 < scale ∧ lower < scale ∧ ∀ i,
      boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
        coreBoundary e C (P i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi) := by
  let K (i : Fin r) := boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
    coreBoundary e C (P i)
  have hK (i : Fin r) : IsCompact (K i) :=
    FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image e _ _
      (isCompact_coreBoundary e C (P i)) (coreBoundary_subset_source e C (P i))
  obtain ⟨B, hB, hb⟩ := (isCompact_iUnion hK).isBounded.exists_pos_norm_le
  let scale := (B + 1) / Real.pi + |lower| + 1
  have ht : 0 < (B + 1) / Real.pi := div_pos (by positivity) Real.pi_pos
  have hs : 0 < scale := by dsimp only [scale]; positivity
  have hlarge : B < scale * Real.pi := by
    dsimp only [scale]
    rw [add_mul, add_mul, div_mul_cancel₀ _ Real.pi_ne_zero]
    nlinarith [abs_nonneg lower, Real.pi_pos]
  refine ⟨scale, hs, ?_, ?_⟩
  · dsimp only [scale]
    linarith [le_abs_self lower]
  · intro i t htK
    have H := hb t (mem_iUnion.mpr ⟨i, htK⟩)
    rw [Real.norm_eq_abs, abs_le] at H
    constructor <;> linarith [H.1, H.2]

end SteklovLean.BoundaryPatchCommonWindow

/-- info: 'SteklovLean.BoundaryPatchCommonWindow.exists_common_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPatchCommonWindow.exists_common_window
