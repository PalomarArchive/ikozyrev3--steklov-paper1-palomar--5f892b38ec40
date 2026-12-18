module

public import SteklovLean.BoundaryMeasurePlateauSobolevMultiplier
public import SteklovLean.BoundaryMeasurePhysicalSobolevTransferReading

@[expose] public section

/-!
# Cross-chart reading of one returned plateau piece

A circle field is multiplied by the genuine source plateau and returned to
the physical boundary.  Localizing that physical field in any target chart
is exactly the previously constructed overlap pullback.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.BoundaryMeasurePlateauReturnReading

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition FullChartBoundaryOverlapWeights
open FullChartBoundaryLocalizationSystem FullChartGlobalBoundaryMeasure
open FullChartBoundaryLineLocalization
open BoundaryMeasureSobolevSpace BoundaryMeasurePhysicalSobolevOverlap
open FullChartPoissonFiniteTrace
open ImmersionCoordinates BoundaryLinePeriodization BoundaryInverseParameter BoundaryRealL2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M]
  {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {ν : Measure M}
  {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
  (A : Localization e C ν P Q scale) (R : Plateau Q)

local notation "X" => Lp ℝ 2 ν

include A R in
/-- Exact target localization of an arbitrary source-circle field after
plateau multiplication and physical return. -/
theorem localize_return_plateau
    (j k : Fin r) (T : CircleL2 →L[ℝ] X)
    (hT : ∀ (w : CircleL2) (q : ℝ → ℝ),
      (w : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] q ∘ parameter scale →
      (T w : M → ℝ) =ᵐ[ν]
        (coreBoundary e C (P j)).indicator
          (q ∘ boundaryCoordinate e (P j).modelPoint (C.centres (P j).chartIndex)))
    (f : CircleL2) :
    (A.localize (T (plateauCircleMultiplier e C P Q R scale j f)) k :
      AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      circlePullback (P := P) (Q := Q) (P' := P) (Q' := Q)
        (scale := scale) (scale' := scale) R k j f := by
  let qline : ℝ → ℝ := fun t ↦
    lineWeight e (P j).modelPoint (C.centres (P j).chartIndex) (R.cutoff j) t *
      (f : AddCircle (2 * Real.pi) → ℝ) (angleParameter scale t)
  have hcircle :
      (plateauCircleMultiplier e C P Q R scale j f : AddCircle (2 * Real.pi) → ℝ)
        =ᵐ[CircleMeasure] qline ∘ parameter scale := by
    filter_upwards [plateauCircleMultiplier_coe_ae e C P Q R scale j f] with θ hθ
    rw [hθ]
    dsimp only [plateauCircleFunction, qline, Function.comp_apply]
    rw [angleParameter_parameter A.positive_scale]
  let qphys : M → ℝ := (coreBoundary e C (P j)).indicator
    (qline ∘ boundaryCoordinate e (P j).modelPoint (C.centres (P j).chartIndex))
  have hreturned : (T (plateauCircleMultiplier e C P Q R scale j f) : M → ℝ)
      =ᵐ[ν] qphys := hT _ qline hcircle
  have hread := A.reading k (T (plateauCircleMultiplier e C P Q R scale j f)) qphys hreturned
  filter_upwards [hread] with θ hθ
  rw [hθ]
  let t := parameter scale θ
  let p := physicalPoint e (P k).modelPoint (C.centres (P k).chartIndex) t
  by_cases ht : t ∈ parameterDomain e (P k).modelPoint (C.centres (P k).chartIndex)
  · have hpb : p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M :=
      physicalPoint_isBoundaryPoint e _ _ (P k).modelPoint_mem_frontier ht
    have htrans : transition e (P k).modelPoint (P j).modelPoint
        (C.centres (P k).chartIndex) (C.centres (P j).chartIndex) t =
        boundaryCoordinate e (P j).modelPoint (C.centres (P j).chartIndex) p := rfl
    change weight e C P Q k t * qphys p =
      coefficient e C P Q P Q R k j t *
        (f : AddCircle (2 * Real.pi) → ℝ) (angleParameter scale
          (transition e (P k).modelPoint (P j).modelPoint
            (C.centres (P k).chartIndex) (C.centres (P j).chartIndex) t))
    rw [coefficient_reading]
    by_cases hp : p ∈ coreBoundary e C (P j)
    · rw [show qphys p = qline (boundaryCoordinate e (P j).modelPoint
          (C.centres (P j).chartIndex) p) by simp only [qphys, indicator_of_mem hp,
            Function.comp_apply]]
      have hjd : boundaryCoordinate e (P j).modelPoint (C.centres (P j).chartIndex) p ∈
          parameterDomain e (P j).modelPoint (C.centres (P j).chartIndex) :=
        boundaryCoordinate_mem_domain e _ _ (P j).modelPoint_mem_frontier
          (coreBoundary_subset_source e C (P j) hp) hp.2
      dsimp only [circlePullback, qline, p, t, Function.comp_apply]
      rw [htrans]
      rw [lineWeight_apply e _ _ _ hjd,
        physicalPoint_boundaryCoordinate e _ _ (P j).modelPoint_mem_frontier
          (coreBoundary_subset_source e C (P j) hp) hp.2]
      ring
    · have hc : R.cutoff j p = 0 := by
        apply notMem_support.mp
        intro hs
        apply hp
        exact ⟨(P j).region_subset_core (R.support_region j (subset_tsupport _ hs)), hpb⟩
      rw [show qphys p = 0 by simp only [qphys, indicator_of_notMem hp], hc]
      simp only [mul_zero, zero_mul]
  · have hw : weight e C P Q k t = 0 := by
      simp [weight, lineWeight, ht]
    change weight e C P Q k t * qphys p =
      coefficient e C P Q P Q R k j t *
        (f : AddCircle (2 * Real.pi) → ℝ) (angleParameter scale
          (transition e (P k).modelPoint (P j).modelPoint
            (C.centres (P k).chartIndex) (C.centres (P j).chartIndex) t))
    rw [coefficient_reading, hw]
    simp only [zero_mul]

end SteklovLean.BoundaryMeasurePlateauReturnReading

section AxiomCheck

/-- info: 'SteklovLean.BoundaryMeasurePlateauReturnReading.localize_return_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasurePlateauReturnReading.localize_return_plateau

end AxiomCheck
