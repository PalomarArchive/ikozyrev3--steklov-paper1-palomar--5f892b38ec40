module

public import SteklovLean.ConformalBoundaryMeasure

@[expose] public section

/-! # Explicit chart readings of canonical boundary length

The frame formula keeps the model and metric explicit. It is proved equal to
the existing intrinsic length construction, so it can be transported through
aligned old charts without replacing the physical measure.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.ConformalBoundaryChartMeasure
open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition

abbrev Model2 := EuclideanSpace ℝ (Fin 2)
section Definitions
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
  [IsManifold I ∞ M] (e : Model2 ≃L[ℝ] Model2)

def point (z : Model2) (c : M) (t : ℝ) : M :=
  (extChartAt I c).symm (linePoint e z t)

def parameters (z : Model2) (c : M) : Set ℝ :=
  (linePoint e z) ⁻¹' (extChartAt I c).target

def density (g : ContMDiffRiemannianMetric I 1 Model2
    (fun q : M ↦ TangentSpace I q)) (z : Model2) (c : M) (t : ℝ) : ℝ :=
  let q := point I e z c t
  let v := chartFrameFib I c q (halfSpaceBasis e 1)
  Real.sqrt (g.inner q v v)

def chartMeasure (g : ContMDiffRiemannianMetric I 1 Model2
    (fun q : M ↦ TangentSpace I q)) (z : Model2) (c : M) : Measure M :=
  Measure.map (point I e z c)
    ((volume.restrict (parameters I e z c)).withDensity
      (fun t ↦ ENNReal.ofReal (density I e g z c t)))
end Definitions

section Standard
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  (e : Model2 ≃L[ℝ] Model2)
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 Model2
    (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q))
local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

theorem chartMeasure_eq_standard (z : Model2) (c : M)
    (hz : z ∈ frontier (range 𝓙)) :
    chartMeasure 𝓙 e g z c = RiemannianPhysicalBoundaryMeasure.chartMeasure e z c g := by
  unfold chartMeasure RiemannianPhysicalBoundaryMeasure.chartMeasure
    RiemannianBoundaryLengthMeasure.lengthMeasure
  change Measure.map (physicalPoint e z c) _ = Measure.map (physicalPoint e z c) _
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_parameterDomain e z c hz).measurableSet] with t ht
  have ha : ImmersionChartConormal.axis (I := 𝓙) (halfSpaceBasis e) c 1 (physicalPoint e z c t) =
      chartFrameFib 𝓙 c (physicalPoint e z c t) (halfSpaceBasis e 1) := by
    simp only [ImmersionChartConormal.axis, chartFrameFib,
      chartFrame_eq_symmL 𝓙 (physicalPoint_mem_source e z c ht)]
    rfl
  simp only [RiemannianBoundaryLength.density, RiemannianBoundaryLength.metricCoeff, ha]
  rfl
end Standard

section Canonical
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SecondCountableTopology M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
  (e : Model2 ≃L[ℝ] Model2) (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
  [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I 1 Model2 (fun q : M ↦ TangentSpace I q))
  (hb : IsCompact (I.boundary M))

include hI

theorem point_mem_boundary (z : Model2) (c : M) (hz : z ∈ frontier (range I))
    {t : ℝ} (ht : t ∈ parameters I e z c) : point I e z c t ∈ I.boundary M := by
  subst I
  exact physicalPoint_isBoundaryPoint e z c hz ht

theorem isOpen_parameters (z : Model2) (c : M) (hz : z ∈ frontier (range I)) :
    IsOpen (parameters I e z c) := by
  subst I
  exact isOpen_parameterDomain e z c hz

theorem aemeasurable_point_length (z : Model2) (c : M) (hz : z ∈ frontier (range I)) :
    AEMeasurable (point I e z c)
      ((volume.restrict (parameters I e z c)).withDensity
        (fun t ↦ ENNReal.ofReal (density I e g z c t))) := by
  subst I
  exact ((show ContinuousOn (physicalPoint e z c) (parameterDomain e z c) from
    fun _ ht ↦ (contMDiffAt_physicalPoint_smooth e z c hz ht).continuousAt.continuousWithinAt).aemeasurable
      (isOpen_parameterDomain e z c hz).measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

/-- The canonical measure has exactly the frame-based physical chart readings. -/
theorem measureOf_restrict_chart (z : Model2) (c : M)
    (hz : z ∈ frontier (range I)) :
    (ConformalBoundaryMeasure.measureOf I e hI g hb).restrict
      (chartAt (EuclideanHalfSpace 2) c).source = chartMeasure I e g z c := by
  subst I
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e)
  rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C g hb,
    (RiemannianGlobalBoundaryMeasure.boundaryMeasure_spec e C g hb).2.2 c z hz,
    chartMeasure_eq_standard e g z c hz]

/-- Physical boundary support and exact chart readings characterize the
canonical length measure; no assumed global measure transport is required. -/
theorem measureOf_eq_of_chart_readings (ν : Measure M)
    (hνb : ν.restrict (I.boundary M) = ν)
    (hν : ∀ c z, z ∈ frontier (range I) →
      ν.restrict (chartAt (EuclideanHalfSpace 2) c).source = chartMeasure I e g z c) :
    ConformalBoundaryMeasure.measureOf I e hI g hb = ν := by
  subst I
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e)
  rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C g hb]
  apply RiemannianGlobalBoundaryMeasure.measure_unique e C g hb
  · exact (RiemannianGlobalBoundaryMeasure.boundaryMeasure_spec e C g hb).2.1
  · exact hνb
  · exact (RiemannianGlobalBoundaryMeasure.boundaryMeasure_spec e C g hb).2.2
  · intro c z hz
    exact (hν c z hz).trans (chartMeasure_eq_standard e g z c hz)
end Canonical
end SteklovLean.ConformalBoundaryChartMeasure

/-- info: 'SteklovLean.ConformalBoundaryChartMeasure.measureOf_restrict_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryChartMeasure.measureOf_restrict_chart

/-- info: 'SteklovLean.ConformalBoundaryChartMeasure.measureOf_eq_of_chart_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryChartMeasure.measureOf_eq_of_chart_readings
