module

public import SteklovLean.FraserSargentBoundaryLengthDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-! # Transport of the genuine boundary chart parameters -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set MeasureTheory Manifold
open scoped Manifold Topology ENNReal
namespace SteklovLean.FraserSargentBoundaryMeasureTransport
open FraserSargentProperEmbedding FraserSargentHalfCylinderCharts
open FraserSargentBoundaryLengthDensity FraserSargentPhysicalBoundaryL2
open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The genuine boundary parameter domain is one open fundamental interval,
translated by the chart's boundary origin. -/
theorem parameters_eq (T : ℝ) (z : Model2) (c : HalfCylinder T) (hz : z 0 = 0) :
    ConformalBoundaryChartMeasure.parameters (𝓡∂ 2) idEquiv z c =
      Ioo ((exists_boundaryChart T c).choose - z 1)
        ((exists_boundaryChart T c).choose + 2*Real.pi - z 1) := by
  ext t
  have hline0 : linePoint idEquiv z t 0 = 0 := by
    simp [linePoint, idEquiv, halfSpaceBasis, hz]
  have hline1 : linePoint idEquiv z t 1 = z 1+t := by
    simp [linePoint, idEquiv, halfSpaceBasis]
  have hr : linePoint idEquiv z t ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ linePoint idEquiv z t 0
    rw [hline0]
  have hinv : ((𝓡∂ 2).symm (linePoint idEquiv z t)).1 = linePoint idEquiv z t :=
    (𝓡∂ 2).right_inv hr
  change linePoint idEquiv z t ∈ (extChartAt (𝓡∂ 2) c).target ↔ _
  rw [extChartAt_target]
  change ((𝓡∂ 2).symm (linePoint idEquiv z t) ∈
    (boundaryChart T (exists_boundaryChart T c).choose).target ∧
      linePoint idEquiv z t ∈ range (𝓡∂ 2)) ↔ _
  rw [boundaryChart_target]
  simp only [mem_ofPred_eq, hinv, hline1, hr, and_true, mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Removing the endpoint of a fundamental interval does not change the
pushforward volume on the actual angular circle. -/
theorem map_volume_Ioo (a : ℝ) :
    Measure.map ((↑) : ℝ → AddCircle (2*Real.pi))
      (volume.restrict (Ioo a (a+2*Real.pi))) = volume := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk (2*Real.pi) a).map_eq

/-- Translation of the angular origin preserves the physical circle volume. -/
theorem map_angle_volume (a b : ℝ) :
    Measure.map (fun t : ℝ => ((b+t : ℝ) : AddCircle (2*Real.pi)))
      (volume.restrict (Ioo (a-b) (a+2*Real.pi-b))) = volume := by
  have hi : a+2*Real.pi-b = (a-b)+2*Real.pi := by ring
  rw [hi]
  have heq : (fun t : ℝ => ((b+t : ℝ) : AddCircle (2*Real.pi))) =
      (fun θ : AddCircle (2*Real.pi) => (b : AddCircle (2*Real.pi))+θ) ∘
        ((↑) : ℝ → AddCircle (2*Real.pi)) := by
    funext t
    exact AddCircle.coe_add (2*Real.pi) b t
  have hcoe : Measurable ((↑) : ℝ → AddCircle (2*Real.pi)) :=
    (AddCircle.continuous_mk' (2*Real.pi)).measurable
  have hadd : Measurable (fun θ : AddCircle (2*Real.pi) => (b : AddCircle (2*Real.pi))+θ) :=
    ((continuous_const (y := (b : AddCircle (2*Real.pi)))).add continuous_id).measurable
  rw [heq, ← Measure.map_map hadd hcoe, map_volume_Ioo]
  exact (measurePreserving_add_left (volume : Measure (AddCircle (2*Real.pi)))
    (b : AddCircle (2*Real.pi))).map_eq

/-- Every genuine chart reading is the same constant multiple of circle
volume pushed into the original source boundary. -/
theorem chartMeasure_eq (k l : ℕ) (s T : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (z : Model2) (c : HalfCylinder T) (hz : z ∈ frontier (range (𝓡∂ 2))) :
    ConformalBoundaryChartMeasure.chartMeasure (𝓡∂ 2) idEquiv
      (FinitePunctureConformalHarmonicity.metricAtOne
        (FraserSargentIntrinsicEnd.metric k l s T hk hl hs)) z c =
      ENNReal.ofReal (Real.sqrt (FraserSargentParametrization.metricFactor k l s T)) •
        Measure.map (boundaryInclusion T) (volume : Measure (AddCircle (2*Real.pi))) := by
  have hz0 : z 0 = 0 := by
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hz
    exact hz.symm
  unfold ConformalBoundaryChartMeasure.chartMeasure
  have hd : (fun t => ENNReal.ofReal (ConformalBoundaryChartMeasure.density (𝓡∂ 2)
      idEquiv (FinitePunctureConformalHarmonicity.metricAtOne
        (FraserSargentIntrinsicEnd.metric k l s T hk hl hs)) z c t)) =ᵐ[
      volume.restrict (ConformalBoundaryChartMeasure.parameters (𝓡∂ 2) idEquiv z c)]
      (fun _ => ENNReal.ofReal (Real.sqrt (FraserSargentParametrization.metricFactor k l s T))) := by
    filter_upwards [ae_restrict_mem (by
      rw [parameters_eq T z c hz0]
      exact measurableSet_Ioo)] with t ht
    rw [density_eq k l s T hk hl hs z c hz ht]
  have heq : ConformalBoundaryChartMeasure.point (𝓡∂ 2) idEquiv z c =
      boundaryInclusion T ∘ (fun t : ℝ => ((z 1+t : ℝ) : AddCircle (2*Real.pi))) :=
    funext (point_eq_boundaryInclusion T z c hz0)
  have hang : Measurable (fun t : ℝ => ((z 1+t : ℝ) : AddCircle (2*Real.pi))) :=
    ((AddCircle.continuous_mk' (2*Real.pi)).comp (continuous_const.add continuous_id)).measurable
  have hpoint := (boundaryInclusion_continuous T).measurable.comp hang
  rw [withDensity_congr_ae hd, withDensity_const, heq,
    Measure.map_smul _ hpoint.aemeasurable, parameters_eq T z c hz0]
  rw [← Measure.map_map (boundaryInclusion_continuous T).measurable hang,
    map_angle_volume]

/-- The omitted angular cut of a genuine chart is a null singleton. -/
theorem circle_map_restrict_chart (T : ℝ) (c : HalfCylinder T) :
    (Measure.map (boundaryInclusion T) (volume : Measure (AddCircle (2*Real.pi)))).restrict
      (chartAt (EuclideanHalfSpace 2) c).source =
        Measure.map (boundaryInclusion T) (volume : Measure (AddCircle (2*Real.pi))) := by
  rw [Measure.restrict_map (boundaryInclusion_continuous T).measurable
    (chartAt (EuclideanHalfSpace 2) c).open_source.measurableSet]
  congr 1
  apply Measure.restrict_eq_self_of_ae_mem
  change ∀ᵐ θ ∂(volume : Measure (AddCircle (2*Real.pi))),
    boundaryInclusion T θ ∈ (boundaryChart T (exists_boundaryChart T c).choose).source
  rw [boundaryChart_source]
  simp [boundaryInclusion, ae_iff]
  simpa using (AddCircle.volume_closedBall (T := 2*Real.pi)
    (x := (0 : AddCircle (2*Real.pi))) 0)

/-- The pushforward circle measure is supported on the original physical
boundary, not on a substitute carrier. -/
theorem circle_map_restrict_boundary (T : ℝ) :
    (Measure.map (boundaryInclusion T) (volume : Measure (AddCircle (2*Real.pi)))).restrict
      ((𝓡∂ 2).boundary (HalfCylinder T)) =
        Measure.map (boundaryInclusion T) (volume : Measure (AddCircle (2*Real.pi))) := by
  rw [Measure.restrict_map (boundaryInclusion_continuous T).measurable
    (isCompact_boundary T).measurableSet]
  have hp : (boundaryInclusion T) ⁻¹' ((𝓡∂ 2).boundary (HalfCylinder T)) = univ := by
    ext θ
    simp only [mem_preimage, mem_univ, iff_true]
    rw [← range_boundaryInclusion]
    exact mem_range_self θ
  rw [hp, Measure.restrict_univ]

/-- The canonical metric length is derived from the metric's actual chart
readings as the constant-speed pushforward of circle volume. -/
theorem boundaryMeasure_eq (k l : ℕ) (s T : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    boundaryMeasure k l s T hk hl hs =
      ENNReal.ofReal (Real.sqrt (FraserSargentParametrization.metricFactor k l s T)) •
        Measure.map (boundaryInclusion T) (volume : Measure (AddCircle (2*Real.pi))) := by
  unfold boundaryMeasure ConformalBoundaryMeasure.measure
  apply ConformalBoundaryChartMeasure.measureOf_eq_of_chart_readings (𝓡∂ 2) idEquiv
    ConformalDirichletModelTransport.trans_refl_eq.symm
  · rw [Measure.restrict_smul, circle_map_restrict_boundary]
  · intro c z hz
    rw [Measure.restrict_smul, circle_map_restrict_chart]
    exact (chartMeasure_eq k l s T hk hl hs z c hz).symm

/-- Exact normalization relative to probability Haar measure: the total
length factor is 2*pi times the induced boundary speed. -/
theorem boundaryMeasure_eq_haar (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    boundaryMeasure k l s T hk hl hs =
      (ENNReal.ofReal (Real.sqrt (FraserSargentParametrization.metricFactor k l s T)) *
        ENNReal.ofReal (2*Real.pi)) •
          Measure.map (boundaryInclusion T) AddCircle.haarAddCircle := by
  rw [boundaryMeasure_eq k l s T hk hl hs, AddCircle.volume_eq_smul_haarAddCircle,
    Measure.map_smul _ (boundaryInclusion_continuous T).measurable.aemeasurable, smul_smul]

/-- The boundary inclusion preserves the metric-scaled circle measure and
canonical physical boundary length. This is a proved transport for L2. -/
theorem boundaryInclusion_measurePreserving (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    MeasurePreserving (boundaryInclusion T)
      (ENNReal.ofReal (Real.sqrt (FraserSargentParametrization.metricFactor k l s T)) •
        (volume : Measure (AddCircle (2*Real.pi))))
      (boundaryMeasure k l s T hk hl hs) := by
  refine ⟨(boundaryInclusion_continuous T).measurable, ?_⟩
  rw [Measure.map_smul _ (boundaryInclusion_continuous T).measurable.aemeasurable,
    boundaryMeasure_eq k l s T hk hl hs]

end SteklovLean.FraserSargentBoundaryMeasureTransport

/-- info: 'SteklovLean.FraserSargentBoundaryMeasureTransport.parameters_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryMeasureTransport.parameters_eq

/-- info: 'SteklovLean.FraserSargentBoundaryMeasureTransport.map_volume_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryMeasureTransport.map_volume_Ioo

/-- info: 'SteklovLean.FraserSargentBoundaryMeasureTransport.map_angle_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryMeasureTransport.map_angle_volume

/-- info: 'SteklovLean.FraserSargentBoundaryMeasureTransport.chartMeasure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryMeasureTransport.chartMeasure_eq

/-- info: 'SteklovLean.FraserSargentBoundaryMeasureTransport.circle_map_restrict_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryMeasureTransport.circle_map_restrict_chart

/-- info: 'SteklovLean.FraserSargentBoundaryMeasureTransport.circle_map_restrict_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryMeasureTransport.circle_map_restrict_boundary

/-- info: 'SteklovLean.FraserSargentBoundaryMeasureTransport.boundaryMeasure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryMeasureTransport.boundaryMeasure_eq

/-- info: 'SteklovLean.FraserSargentBoundaryMeasureTransport.boundaryMeasure_eq_haar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryMeasureTransport.boundaryMeasure_eq_haar

/-- info: 'SteklovLean.FraserSargentBoundaryMeasureTransport.boundaryInclusion_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryMeasureTransport.boundaryInclusion_measurePreserving
