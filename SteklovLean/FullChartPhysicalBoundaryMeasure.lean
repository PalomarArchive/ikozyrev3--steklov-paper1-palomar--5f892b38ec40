module

public import SteklovLean.FullChartBoundaryLengthMeasure

@[expose] public section

/-!
# Physical chart measures and their restrictions

The measure is the pushforward of the immersion's actual speed-weighted
line measure. Restrictions on arbitrary measurable physical pieces commute
with this pushforward; different charts agree on their common source.
Compact physical boundary pieces have finite measure.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartPhysicalBoundaryMeasure

open FullChartBoundaryParameter FullChartBoundaryTransition FullChartBoundaryLengthMeasure
open FullChartAffineWeakJet ImmersionCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

/-- Actual physical boundary length in the full source of one chart. -/
def chartMeasure : Measure M :=
  Measure.map (physicalPoint e z c) (lengthMeasure e z c F (parameterDomain e z c))

/-- Smoothness in the valid parameter domain gives the measurability
needed by the physical pushforward, without a global chart extension. -/
theorem aemeasurable_physicalPoint_length
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    AEMeasurable (physicalPoint e z c) (lengthMeasure e z c F (parameterDomain e z c)) :=
  ((show ContinuousOn (physicalPoint e z c) (parameterDomain e z c) from
    fun _ ht ↦ (contMDiffAt_physicalPoint_smooth e z c hz ht).continuousAt.continuousWithinAt).aemeasurable
      (isOpen_parameterDomain e z c hz).measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

/-- This chart measure is supported on the genuine physical boundary
inside the chart source. -/
theorem ae_mem_boundary_source
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    ∀ᵐ p ∂chartMeasure e z c F,
      p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M ∩
        (chartAt (EuclideanHalfSpace 2) c).source := by
  apply (ae_map_iff (aemeasurable_physicalPoint_length e z c F hz) ?_).mpr
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem (isOpen_parameterDomain e z c hz).measurableSet] with t ht
    exact ⟨physicalPoint_isBoundaryPoint e z c hz ht, physicalPoint_mem_source e z c ht⟩
  · exact ((((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞) (by simp)).measurableSet.inter
      (chartAt (EuclideanHalfSpace 2) c).open_source.measurableSet)

/-- Restriction to the actual boundary leaves the physical chart measure unchanged. -/
theorem restrict_boundary
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    (chartMeasure e z c F).restrict (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) =
      chartMeasure e z c F :=
  Measure.restrict_eq_self_of_ae_mem ((ae_mem_boundary_source e z c F hz).mono (fun _ h ↦ h.1))

/-- Restricting a chart measure to another source gives exactly the
previously constructed measure of the real overlap. -/
theorem restrict_source
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) (d : M) :
    (chartMeasure e z c F).restrict (chartAt (EuclideanHalfSpace 2) d).source =
      Measure.map (physicalPoint e z c) (lengthMeasure e z c F (overlap e z c d)) := by
  rw [chartMeasure, Measure.restrict_map_of_aemeasurable
    (aemeasurable_physicalPoint_length e z c F hz) (chartAt (EuclideanHalfSpace 2) d).open_source.measurableSet]
  simp only [lengthMeasure, restrict_withDensity',
    Measure.restrict_restrict' (isOpen_parameterDomain e z c hz).measurableSet, overlap, inter_comm]

/-- The full physical chart measures agree after restricting to each
other's source, with no chosen compact window or trace in the statement. -/
theorem restrict_sources_eq (w : E) (d : M)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    (chartMeasure e z c F).restrict (chartAt (EuclideanHalfSpace 2) d).source =
      (chartMeasure e w d F).restrict (chartAt (EuclideanHalfSpace 2) c).source := by
  rw [restrict_source e z c F hz, restrict_source e w d F hw]
  exact map_physical_lengthMeasure_overlap e z c F w d hz hw

/-- The two charts give the same measure on every common physical piece. -/
theorem restrict_piece_eq (w : E) (d : M)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set M} (hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source)
    (hSd : S ⊆ (chartAt (EuclideanHalfSpace 2) d).source) :
    (chartMeasure e z c F).restrict S = (chartMeasure e w d F).restrict S := by
  have h := congrArg (fun ν : Measure M ↦ ν.restrict S) (restrict_sources_eq e z c F w d hz hw)
  simpa only [Measure.restrict_restrict_of_subset hSc, Measure.restrict_restrict_of_subset hSd] using h

omit [MeasurableSpace M] [BorelSpace M] in
/-- Valid parameters of a physical boundary piece are its literal image
under the inverse boundary coordinate. -/
theorem parameters_piece_eq
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set M} (hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source)
    (hSb : S ⊆ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    (physicalPoint e z c) ⁻¹' S ∩ parameterDomain e z c = boundaryCoordinate e z c '' S := by
  ext t
  constructor
  · rintro ⟨htS, htD⟩
    exact ⟨physicalPoint e z c t, htS, boundaryCoordinate_physicalPoint e z c htD⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, boundaryCoordinate_mem_domain e z c hz (hSc hp) (hSb hp)⟩
    change physicalPoint e z c (boundaryCoordinate e z c p) ∈ S
    rw [physicalPoint_boundaryCoordinate e z c hz (hSc hp) (hSb hp)]
    exact hp

/-- Every measurable physical boundary piece has its exact induced
measure in the true chart parameter. -/
theorem restrict_piece
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set M} (hS : MeasurableSet S) (hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source)
    (hSb : S ⊆ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    (chartMeasure e z c F).restrict S = Measure.map (physicalPoint e z c)
      (lengthMeasure e z c F (boundaryCoordinate e z c '' S)) := by
  rw [chartMeasure, Measure.restrict_map_of_aemeasurable (aemeasurable_physicalPoint_length e z c F hz) hS]
  simp only [lengthMeasure, restrict_withDensity',
    Measure.restrict_restrict' (isOpen_parameterDomain e z c hz).measurableSet,
    parameters_piece_eq e z c hz hSc hSb]

omit [MeasurableSpace M] [BorelSpace M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The actual parameter image of a compact physical piece is compact. -/
theorem isCompact_coordinate_image {S : Set M} (hS : IsCompact S)
    (hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source) :
    IsCompact (boundaryCoordinate e z c '' S) := by
  have hc : ContinuousOn (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c) S :=
    (continuousOn_extChartAt _).mono (fun p hp ↦ by simpa only [extChartAt_source] using hSc hp)
  exact hS.image_of_continuousOn
    (((continuous_apply 1).comp_continuousOn ((coordinateFrame e).continuous.comp_continuousOn hc)).sub
      continuousOn_const)

/-- Every compact physical boundary piece in a chart has finite actual length. -/
theorem isFiniteMeasure_restrict_compact [T2Space M]
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set M} (hS : IsCompact S) (hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source)
    (hSb : S ⊆ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    IsFiniteMeasure ((chartMeasure e z c F).restrict S) := by
  rw [restrict_piece e z c F hz hS.measurableSet hSc hSb]
  have hD : boundaryCoordinate e z c '' S ⊆ parameterDomain e z c := by
    rintro _ ⟨p, hp, rfl⟩
    exact boundaryCoordinate_mem_domain e z c hz (hSc hp) (hSb hp)
  let := isFiniteMeasure_lengthMeasure e z c F hz (isCompact_coordinate_image e z c hS hSc) hD
  infer_instance

end SteklovLean.FullChartPhysicalBoundaryMeasure

section AxiomCheck

/-- info: 'SteklovLean.FullChartPhysicalBoundaryMeasure.chartMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryMeasure.chartMeasure


/-- info: 'SteklovLean.FullChartPhysicalBoundaryMeasure.aemeasurable_physicalPoint_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryMeasure.aemeasurable_physicalPoint_length


/-- info: 'SteklovLean.FullChartPhysicalBoundaryMeasure.ae_mem_boundary_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryMeasure.ae_mem_boundary_source


/-- info: 'SteklovLean.FullChartPhysicalBoundaryMeasure.restrict_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryMeasure.restrict_boundary


/-- info: 'SteklovLean.FullChartPhysicalBoundaryMeasure.restrict_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryMeasure.restrict_source


/-- info: 'SteklovLean.FullChartPhysicalBoundaryMeasure.restrict_sources_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryMeasure.restrict_sources_eq


/-- info: 'SteklovLean.FullChartPhysicalBoundaryMeasure.restrict_piece_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryMeasure.restrict_piece_eq


/-- info: 'SteklovLean.FullChartPhysicalBoundaryMeasure.parameters_piece_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryMeasure.parameters_piece_eq


/-- info: 'SteklovLean.FullChartPhysicalBoundaryMeasure.restrict_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryMeasure.restrict_piece


/-- info: 'SteklovLean.FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image


/-- info: 'SteklovLean.FullChartPhysicalBoundaryMeasure.isFiniteMeasure_restrict_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryMeasure.isFiniteMeasure_restrict_compact

end AxiomCheck
