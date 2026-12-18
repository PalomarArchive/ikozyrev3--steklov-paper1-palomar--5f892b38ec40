module

public import SteklovLean.RiemannianBoundaryL2Reconstruction

@[expose] public section

/-!
# Patchwise return maps for intrinsic boundary measure

For every fixed finite boundary localization, circle `L²` data can be
returned to the genuine intrinsic boundary measure on each patch.  The
statement retains the exact representative on arbitrary circle data, rather
than only the composite with a localization map.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianBoundaryReturningFamily

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition
open RiemannianGlobalBoundaryMeasure RiemannianBoundaryCircleToPiece
open FullChartGlobalBoundaryMeasure BoundaryLinePeriodization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : Bundle.ContMDiffRiemannianMetric
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  {scale : ℝ} (hs : 0 < scale)
  (hwindow : ∀ i, boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
    coreBoundary e C (P i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi))

local notation "ν" => boundaryMeasure e C g hboundary
local notation "X" => BoundaryL2 e C g hboundary
local notation "Y" => BoundaryRealL2.CircleL2

include hs hwindow in
/-- A bounded return map for every patch, with its exact physical
representative for every circle datum. -/
theorem exists_returning_family :
    ∃ R : Fin r → Y →L[ℝ] X,
      ∀ i (v : Y) (q : ℝ → ℝ),
        (v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
          q ∘ parameter scale →
        (R i v : M → ℝ) =ᵐ[ν]
          (coreBoundary e C (P i)).indicator
            (q ∘ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)) := by
  classical
  have hex (i : Fin r) : ∃ R : Y →L[ℝ] X,
      ∀ (v : Y) (q : ℝ → ℝ),
        (v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
          q ∘ parameter scale →
        (R v : M → ℝ) =ᵐ[ν]
          (coreBoundary e C (P i)).indicator
            (q ∘ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)) := by
    let S := coreBoundary e C (P i)
    have hS := isCompact_coreBoundary e C (P i)
    have hSc := coreBoundary_subset_source e C (P i)
    have hSb : S ⊆ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := fun _ hp ↦ hp.2
    obtain ⟨R, _B, _hB, _hbound, hR⟩ := exists_circleToPiece e C g hboundary
      (P i).modelPoint (C.centres (P i).chartIndex) (P i).modelPoint_mem_frontier
      hS hSc hSb hs (hwindow i)
    let Z := FiniteL2Gluing.extend ν hS.measurableSet (Subset.refl S)
    refine ⟨Z.comp R, ?_⟩
    intro v q hv
    have hlocal := hR v q hv
    filter_upwards [FiniteL2Gluing.extend_coe_ae ν hS.measurableSet
        (Subset.refl S) (R v), ae_imp_of_ae_restrict hlocal] with p hp hread
    change (Z (R v) : M → ℝ) p = _
    rw [hp]
    by_cases hpS : p ∈ S
    · rw [indicator_of_mem hpS, indicator_of_mem hpS, hread hpS]
    · rw [indicator_of_notMem hpS, indicator_of_notMem hpS]
  choose R hR using hex
  exact ⟨R, hR⟩

end SteklovLean.RiemannianBoundaryReturningFamily

/-- info: 'SteklovLean.RiemannianBoundaryReturningFamily.exists_returning_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryReturningFamily.exists_returning_family
