module

public import SteklovLean.FullChartPhysicalSobolevOverlap

@[expose] public section

/-!
# Exact reconstruction of physical localizations by overlap pullbacks

The bounded local change matrices act on the original localized physical
fields. Actual inverse coordinates and almost-everywhere transport show that
the finite sum reconstructs the target localization of that same physical field.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartPhysicalSobolevOverlap

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartFiniteBoundaryOverlap FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryOverlapWeights FullChartPhysicalSobolevSpace FullChartGlobalBoundaryMeasure
open FullChartBoundaryLocalizationSystem FullChartBoundaryLineLocalization FullChartH12PullbackBounds
open ImmersionCoordinates BoundaryLinePeriodization BoundaryInverseParameter BoundaryRealL2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)}
  {r r' : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P}
  {P' : Fin r' → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q' : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P'} {scale scale' : ℝ}
  (A : Localization e C F hboundary P Q scale)
  (B : Localization e C F hboundary P' Q' scale') (R : Plateau Q')


include A in
/-- Each pulled-back source localization is exactly its original physical
partition summand in the target parameter. Arbitrary L² classes are allowed. -/
theorem circlePullback_localize
    (v : FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary) (i : Fin r) (j : Fin r') :
    circlePullback (P := P) (Q := Q) (P' := P') (scale := scale) (scale' := scale') R i j (B.localize v j)
      =ᵐ[CircleMeasure] fun θ ↦ weight e C P Q i (parameter scale θ) *
        Q'.weights j (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) (parameter scale θ)) *
        (v : M → ℝ) (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) (parameter scale θ)) := by
  have hzero (t : ℝ) (ht : t ∉ parameters e C (P i) (P' j)) :
      coefficient e C P Q P' Q' R i j t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun H ↦ ht (support_coefficient e C P Q P' Q' R i j H))
  have hU := parameters_subset_overlap e C (P i) (P' j)
  have hw := (overlap_windows A B i j).2
  have hread := localized_pullback_ae_congr e (P i).modelPoint (P' j).modelPoint
    (C.centres (P i).chartIndex) (C.centres (P' j).chartIndex)
    (P i).modelPoint_mem_frontier (P' j).modelPoint_mem_frontier
    (isCompact_parameters e C (P i) (P' j)) hU B.positive_scale A.positive_scale
    (hw.trans Ioo_subset_Icc_self) hzero (B.reading j v (v : M → ℝ) .rfl)
  apply hread.trans
  filter_upwards [] with θ
  by_cases ht : parameter scale θ ∈ parameters e C (P i) (P' j)
  · have hθ := parameter_angleParameter B.positive_scale
      (Ioo_subset_Ioc_self (hw (mem_image_of_mem _ ht)))
    have hphys := physicalPoint_transition e (P i).modelPoint (P' j).modelPoint
      (C.centres (P i).chartIndex) (C.centres (P' j).chartIndex)
      (P i).modelPoint_mem_frontier (P' j).modelPoint_mem_frontier (hU ht)
    have hweight : weight e C P' Q' j
        (transition e (P i).modelPoint (P' j).modelPoint (C.centres (P i).chartIndex)
          (C.centres (P' j).chartIndex) (parameter scale θ)) =
        Q'.weights j (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) (parameter scale θ)) := by
      change lineWeight e _ _ _ _ = _
      rw [lineWeight_apply e _ _ _
        (transition_mem_overlap e (P i).modelPoint (P' j).modelPoint
          (C.centres (P i).chartIndex) (C.centres (P' j).chartIndex)
          (P i).modelPoint_mem_frontier (P' j).modelPoint_mem_frontier (hU ht)).1, hphys]
    rw [hθ, hweight, hphys, ← mul_assoc, coefficient_mul_source_weight]
  · have hz := hzero _ ht
    have hr := coefficient_mul_source_weight e C P Q P' Q' R i j (parameter scale θ)
    rw [hz, zero_mul] at hr
    rw [hz, zero_mul, ← hr, zero_mul]

/-- Summing the genuine localized overlap pullbacks recovers the target
localization of every physical boundary L² class. -/
theorem sum_circlePullback_localize
    (v : FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary) (i : Fin r) :
    (fun θ ↦ ∑ j, circlePullback (P := P) (Q := Q) (P' := P') (scale := scale) (scale' := scale')
      R i j (B.localize v j) θ) =ᵐ[CircleMeasure] (A.localize v i : AddCircle (2 * Real.pi) → ℝ) := by
  apply Filter.EventuallyEq.trans _ (A.reading i v (v : M → ℝ) .rfl).symm
  filter_upwards [ae_all_iff.mpr (fun j ↦ circlePullback_localize A B R v i j)] with θ hθ
  simp_rw [hθ]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  by_cases ht : parameter scale θ ∈ parameterDomain e (P i).modelPoint (C.centres (P i).chartIndex)
  · rw [Q'.sum_eq_one (physicalPoint_isBoundaryPoint e _ _ (P i).modelPoint_mem_frontier ht), mul_one]
  · have hz : weight e C P Q i (parameter scale θ) = 0 := by
      simp only [weight, lineWeight, indicator_of_notMem ht]
    simp only [hz, zero_mul]

end SteklovLean.FullChartPhysicalSobolevOverlap

section AxiomCheck

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.circlePullback_localize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.circlePullback_localize

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.sum_circlePullback_localize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.sum_circlePullback_localize

end AxiomCheck
