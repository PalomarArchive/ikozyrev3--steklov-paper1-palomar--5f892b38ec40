module

public import SteklovLean.RiemannianBoundaryLengthMeasure
public import SteklovLean.FullChartPhysicalBoundaryMeasure

@[expose] public section

/-!
# Actual boundary chart measures for an intrinsic metric

Push forward the proved metric length density along the existing physical
boundary parameter. Chart overlap compatibility is derived from the
intrinsic Jacobian law. The former geometric parameter lemmas are reused.
-/

noncomputable section

set_option autoImplicit false

open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianPhysicalBoundaryMeasure

open FullChartBoundaryParameter FullChartBoundaryTransition RiemannianBoundaryLengthMeasure
open FullChartAffineWeakJet

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))

/-- Actual physical boundary length in the full source of one chart. -/
def chartMeasure : Measure M :=
  Measure.map (physicalPoint e z c) (lengthMeasure e z c g (parameterDomain e z c))

/-- Smoothness in the valid parameter domain gives the measurability
needed by the physical pushforward, without a global chart extension. -/
theorem aemeasurable_physicalPoint_length
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    AEMeasurable (physicalPoint e z c) (lengthMeasure e z c g (parameterDomain e z c)) :=
  ((show ContinuousOn (physicalPoint e z c) (parameterDomain e z c) from
    fun _ ht ↦ (contMDiffAt_physicalPoint_smooth e z c hz ht).continuousAt.continuousWithinAt).aemeasurable
      (isOpen_parameterDomain e z c hz).measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

/-- This chart measure is supported on the genuine physical boundary
inside the chart source. -/
theorem ae_mem_boundary_source
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    ∀ᵐ p ∂chartMeasure e z c g,
      p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M ∩
        (chartAt (EuclideanHalfSpace 2) c).source := by
  apply (ae_map_iff (aemeasurable_physicalPoint_length e z c g hz) ?_).mpr
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem (isOpen_parameterDomain e z c hz).measurableSet] with t ht
    exact ⟨physicalPoint_isBoundaryPoint e z c hz ht, physicalPoint_mem_source e z c ht⟩
  · exact ((((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞) (by simp)).measurableSet.inter
      (chartAt (EuclideanHalfSpace 2) c).open_source.measurableSet)

/-- Restriction to the actual boundary leaves the physical chart measure unchanged. -/
theorem restrict_boundary
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    (chartMeasure e z c g).restrict (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) =
      chartMeasure e z c g :=
  Measure.restrict_eq_self_of_ae_mem ((ae_mem_boundary_source e z c g hz).mono (fun _ h ↦ h.1))

/-- Restricting a chart measure to another source gives exactly the
previously constructed measure of the real overlap. -/
theorem restrict_source
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) (d : M) :
    (chartMeasure e z c g).restrict (chartAt (EuclideanHalfSpace 2) d).source =
      Measure.map (physicalPoint e z c) (lengthMeasure e z c g (overlap e z c d)) := by
  rw [chartMeasure, Measure.restrict_map_of_aemeasurable
    (aemeasurable_physicalPoint_length e z c g hz) (chartAt (EuclideanHalfSpace 2) d).open_source.measurableSet]
  simp only [lengthMeasure, restrict_withDensity',
    Measure.restrict_restrict' (isOpen_parameterDomain e z c hz).measurableSet, overlap, inter_comm]

/-- The full physical chart measures agree after restricting to each
other's source, with no chosen compact window or trace in the statement. -/
theorem restrict_sources_eq (w : E) (d : M)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    (chartMeasure e z c g).restrict (chartAt (EuclideanHalfSpace 2) d).source =
      (chartMeasure e w d g).restrict (chartAt (EuclideanHalfSpace 2) c).source := by
  rw [restrict_source e z c g hz, restrict_source e w d g hw]
  exact map_physical_lengthMeasure_overlap e z c g w d hz hw

/-- The two charts give the same measure on every common physical piece. -/
theorem restrict_piece_eq (w : E) (d : M)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set M} (hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source)
    (hSd : S ⊆ (chartAt (EuclideanHalfSpace 2) d).source) :
    (chartMeasure e z c g).restrict S = (chartMeasure e w d g).restrict S := by
  have h := congrArg (fun ν : Measure M ↦ ν.restrict S) (restrict_sources_eq e z c g w d hz hw)
  simpa only [Measure.restrict_restrict_of_subset hSc, Measure.restrict_restrict_of_subset hSd] using h

/-- Every measurable physical boundary piece has its exact induced
measure in the true chart parameter. -/
theorem restrict_piece
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set M} (hS : MeasurableSet S) (hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source)
    (hSb : S ⊆ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    (chartMeasure e z c g).restrict S = Measure.map (physicalPoint e z c)
      (lengthMeasure e z c g (boundaryCoordinate e z c '' S)) := by
  rw [chartMeasure, Measure.restrict_map_of_aemeasurable (aemeasurable_physicalPoint_length e z c g hz) hS]
  simp only [lengthMeasure, restrict_withDensity',
    Measure.restrict_restrict' (isOpen_parameterDomain e z c hz).measurableSet,
    FullChartPhysicalBoundaryMeasure.parameters_piece_eq e z c hz hSc hSb]

/-- Every compact physical boundary piece in a chart has finite actual length. -/
theorem isFiniteMeasure_restrict_compact [T2Space M]
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set M} (hS : IsCompact S) (hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source)
    (hSb : S ⊆ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    IsFiniteMeasure ((chartMeasure e z c g).restrict S) := by
  rw [restrict_piece e z c g hz hS.measurableSet hSc hSb]
  have hD : boundaryCoordinate e z c '' S ⊆ parameterDomain e z c := by
    rintro _ ⟨p, hp, rfl⟩
    exact boundaryCoordinate_mem_domain e z c hz (hSc hp) (hSb hp)
  let := isFiniteMeasure_lengthMeasure e z c g hz (FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image e z c hS hSc) hD
  infer_instance

omit [BorelSpace M] in
/-- Equality of the actual metrics on the boundary gives equality of chart
measures; no equality of the interior metrics is required. -/
theorem chartMeasure_eq_of_boundary_metric_eq
    (g' : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
      (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
    (hgg' : ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M,
      g.inner p = g'.inner p)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    chartMeasure e z c g = chartMeasure e z c g' := by
  unfold chartMeasure lengthMeasure
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_parameterDomain e z c hz).measurableSet] with t ht
  exact congrArg ENNReal.ofReal (RiemannianBoundaryLength.density_eq_of_boundary_metric_eq
    e g g' hgg' z c hz ht)

omit [BorelSpace M] in
/-- The new intrinsic chart measure equals the former physical measure
when the metric is induced by the original immersion. -/
theorem chartMeasure_pullback
    (F : ImmersionCoordinates.C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)) :
    chartMeasure e z c (ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F) =
      FullChartPhysicalBoundaryMeasure.chartMeasure e z c F := by
  simp only [chartMeasure, lengthMeasure, RiemannianBoundaryLength.density_pullback,
    FullChartPhysicalBoundaryMeasure.chartMeasure, FullChartBoundaryLengthMeasure.lengthMeasure]

end SteklovLean.RiemannianPhysicalBoundaryMeasure

/-- info: 'SteklovLean.RiemannianPhysicalBoundaryMeasure.restrict_sources_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalBoundaryMeasure.restrict_sources_eq

/-- info: 'SteklovLean.RiemannianPhysicalBoundaryMeasure.chartMeasure_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalBoundaryMeasure.chartMeasure_pullback
