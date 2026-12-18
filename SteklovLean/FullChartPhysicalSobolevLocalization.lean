module

public import SteklovLean.FullChartPhysicalSobolevSpace
public import SteklovLean.FullChartBoundarySobolevMultiplier

@[expose] public section

/-!
# Fractional physical localizations and readings on the original boundary cores

A physical reading known only almost everywhere on a compact boundary core
suffices for the genuine weighted circle localization. The same prescribed
geometric description constructs compatible bounded B12/B32 multipliers.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartPhysicalSobolevSpace.Localization

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition FullChartGlobalBoundaryMeasure
open FullChartBoundaryLocalizationSystem FullChartBoundaryPieceL2 FullChartBoundaryLengthMeasure
open FullChartPhysicalBoundaryMeasure ImmersionCoordinates BoundaryLinePeriodization
open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale BoundaryRealL2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)}
  {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
  (A : Localization e C F hboundary P Q scale)

local notation "ν" => boundaryMeasure e C F hboundary

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
private theorem core_source (i : Fin r) :
    coreBoundary e C (P i) ⊆ (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source := by
  intro p hp
  simpa only [extChartAt_source] using (P i).core_subset_source hp.1

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private theorem core_parameter_domain (i : Fin r) :
    boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) '' coreBoundary e C (P i) ⊆
      parameterDomain e (P i).modelPoint (C.centres (P i).chartIndex) := by
  rintro _ ⟨p, hp, rfl⟩
  exact boundaryCoordinate_mem_domain e _ _ (P i).modelPoint_mem_frontier (core_source i hp) hp.2

/-- An original physical core reading determines its actual weighted circle localization.
No measurability or pointwise representative assumption on the line reading is added. -/
theorem localize_reading_on_core (i : Fin r)
    (v : FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary) (q : ℝ → ℝ)
    (hv : (v : M → ℝ) =ᵐ[(ν).restrict (coreBoundary e C (P i))]
      q ∘ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)) :
    (A.localize v i : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      fun θ ↦ weight e C P Q i (parameter scale θ) * q (parameter scale θ) := by
  let K := boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) '' coreBoundary e C (P i)
  have hK : IsCompact K := isCompact_coordinate_image e _ _
    (isCompact_coreBoundary e C (P i)) (core_source i)
  have hD := core_parameter_domain (P := P) i
  have hw := (ae_physicalPoint_iff e C F hboundary _ _ (P i).modelPoint_mem_frontier
    (isCompact_coreBoundary e C (P i)) (core_source i) inter_subset_right
    (fun p ↦ (v : M → ℝ) p = q (boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p))).mp hv
  have hl := (ae_lengthMeasure_iff e _ _ F (P i).modelPoint_mem_frontier hK.measurableSet hD _).mp hw
  have hline : (fun t ↦ weight e C P Q i t * (v : M → ℝ)
      (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t)) =ᵐ[volume]
      fun t ↦ weight e C P Q i t * q t := by
    filter_upwards [ae_imp_of_ae_restrict hl] with t ht
    by_cases hmem : t ∈ K
    · have he := ht hmem
      rw [boundaryCoordinate_physicalPoint e _ _ (hD hmem)] at he
      rw [he]
    · have hz : weight e C P Q i t = 0 :=
        image_eq_zero_of_notMem_tsupport (fun H ↦ hmem (support_weight e C P Q i H))
      simp only [hz, zero_mul]
  have hc := (parameter_quasiMeasurePreserving A.positive_scale).ae_eq_comp hline
  exact (A.reading i v (v : M → ℝ) .rfl).trans hc

include A in
/-- Every actual smooth partition weight acts boundedly at both fractional
orders on the prescribed common circle and commutes with the original j32. -/
theorem exists_fractional_multipliers :
    ∃ (T12 : Fin r → B12 Unit →L[ℝ] B12 Unit) (T32 : Fin r → B32 Unit →L[ℝ] B32 Unit),
      (∀ i f, (i12 (T12 i f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ weight e C P Q i (parameter scale θ) * (i12 f () : AddCircle (2 * Real.pi) → ℝ) θ) ∧
      (∀ i f, (i12 (j32 (T32 i f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ weight e C P Q i (parameter scale θ) * (i12 (j32 f) () : AddCircle (2 * Real.pi) → ℝ) θ) ∧
      ∀ i f, T12 i (j32 f) = j32 (T32 i f) := by
  have hex (i : Fin r) := FullChartBoundarySobolevMultiplier.exists_multipliers
    e (P i).modelPoint (C.centres (P i).chartIndex) (core_parameter_domain (P := P) i)
    (P i).modelPoint_mem_frontier
    (isCompact_coordinate_image e _ _ (isCompact_coreBoundary e C (P i)) (core_source i))
    A.positive_scale (A.support_margin i) (smooth_weight e C P Q i) (support_weight e C P Q i)
  choose T12 T32 h12 h32 hj using hex
  exact ⟨T12, T32, h12, h32, hj⟩

end SteklovLean.FullChartPhysicalSobolevSpace.Localization

section AxiomCheck

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.localize_reading_on_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.localize_reading_on_core

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.exists_fractional_multipliers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.exists_fractional_multipliers

end AxiomCheck
