module

public import SteklovLean.HigherCodimensionBoundaryLengthSpeed
public import SteklovLean.FraserSargentConformalMetricTransfer
public import SteklovLean.ConformalBoundaryChartMeasure

@[expose] public section

/-! # Exact constant physical boundary density in genuine cylinder charts -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter Manifold Bundle Function
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SteklovLean.FraserSargentBoundaryLengthDensity
open FraserSargentProperEmbedding FraserSargentHalfCylinderCharts FraserSargentParametrization
open FraserSargentHarmonicCoordinates FraserSargentFourierExtensions
open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open ImmersionChartConormal
open FinitePunctureConformalHarmonicity (metricAtOne)

abbrev idEquiv : Model2 ≃L[ℝ] Model2 := ContinuousLinearEquiv.refl ℝ Model2

/-- The frame-based chart density is the same actual speed, with the
original model explicitly identified. -/
theorem frame_density_eq_norm_deriv {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
    (hI : I = (𝓡∂ 2).transContinuousLinearEquiv idEquiv)
    [IsManifold I ∞ M] (F : C2Immersion n (M := M) I) (z : Model2) (c : M)
    (hz : z ∈ frontier (range I)) {t : ℝ}
    (ht : t ∈ ConformalBoundaryChartMeasure.parameters I idEquiv z c) :
    ConformalBoundaryChartMeasure.density I idEquiv
      (pullbackContMDiffRiemannianMetric F) z c t =
      ‖deriv (fun s => F.toFun (ConformalBoundaryChartMeasure.point I idEquiv z c s)) t‖ := by
  subst I
  have hp := physicalPoint_mem_source idEquiv z c ht
  have haxis : axis (I := (𝓡∂ 2).transContinuousLinearEquiv idEquiv)
      (halfSpaceBasis idEquiv) c 1 (physicalPoint idEquiv z c t) =
      chartFrameFib ((𝓡∂ 2).transContinuousLinearEquiv idEquiv) c
        (physicalPoint idEquiv z c t) (halfSpaceBasis idEquiv 1) := by
    simp only [axis, chartFrameFib, chartFrame_eq_symmL _ hp]
    rfl
  change Real.sqrt ((pullbackContMDiffRiemannianMetric F).inner _
    (chartFrameFib _ c (physicalPoint idEquiv z c t) (halfSpaceBasis idEquiv 1))
    (chartFrameFib _ c (physicalPoint idEquiv z c t) (halfSpaceBasis idEquiv 1))) = _
  rw [← haxis]
  exact HigherCodimensionBoundaryLengthSpeed.density_eq_norm_deriv idEquiv z c F hz ht

/-- The actual boundary curve in any chosen genuine chart is the angular
quotient circle with parameter z1+t, without a global chosen angle. -/
theorem point_eq_boundaryInclusion (T : ℝ) (z : Model2) (c : HalfCylinder T)
    (hz : z 0 = 0) (t : ℝ) :
    ConformalBoundaryChartMeasure.point (𝓡∂ 2) idEquiv z c t =
      FraserSargentPhysicalBoundaryL2.boundaryInclusion T
        ((z 1+t : ℝ) : AddCircle (2*Real.pi)) := by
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
  change (boundaryChart T (exists_boundaryChart T c).choose).symm
    ((𝓡∂ 2).symm (linePoint idEquiv z t)) = _
  apply Prod.ext
  · apply Subtype.ext
    change T + (((𝓡∂ 2).symm (linePoint idEquiv z t)).1 0) = T
    rw [hinv, hline0, add_zero]
  · change ((((𝓡∂ 2).symm (linePoint idEquiv z t)).1 1) : AddCircle (2*Real.pi)) = _
    rw [hinv, hline1]
    rfl

/-- Exact ambient reading of the original boundary parameter. -/
theorem position_point (k l : ℕ) (s T : ℝ) (z : Model2) (c : HalfCylinder T)
    (hz : z 0 = 0) (t : ℝ) :
    exteriorPosition k l s T (ConformalBoundaryChartMeasure.point (𝓡∂ 2) idEquiv z c t) =
      position k l s T (z 1+t) := by
  rw [point_eq_boundaryInclusion T z c hz t]
  exact FraserSargentPunctureParametrization.circlePosition_coe k l s T (z 1+t)

theorem hasDerivAt_position_point (k l : ℕ) (s T : ℝ) (z : Model2) (c : HalfCylinder T)
    (hz : z 0 = 0) (t : ℝ) :
    HasDerivAt (fun u => exteriorPosition k l s T
      (ConformalBoundaryChartMeasure.point (𝓡∂ 2) idEquiv z c u))
      (angleVector k l s T (z 1+t)) t := by
  have heq : (fun u => exteriorPosition k l s T
      (ConformalBoundaryChartMeasure.point (𝓡∂ 2) idEquiv z c u)) =
      fun u => position k l s T (z 1+u) := funext (position_point k l s T z c hz)
  rw [heq]
  have hlin : HasDerivAt (fun u : ℝ => z 1+u) 1 t := by
    simpa only [id_eq] using (hasDerivAt_id t).const_add (z 1)
  simpa only [Function.comp_def, one_smul] using
    (hasDerivAt_position_angle k l s T (z 1+t)).scomp t hlin

/-- The physical length density is constant in every actual chart, for
arbitrary nonzero scales and frequencies of the constructed immersion. -/
theorem density_eq (k l : ℕ) (s T : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (z : Model2) (c : HalfCylinder T) (hz : z ∈ frontier (range (𝓡∂ 2)))
    {t : ℝ} (ht : t ∈ ConformalBoundaryChartMeasure.parameters (𝓡∂ 2) idEquiv z c) :
    ConformalBoundaryChartMeasure.density (𝓡∂ 2) idEquiv
      (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl hs)) z c t =
      Real.sqrt (metricFactor k l s T) := by
  have hz0 : z 0 = 0 := by
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hz
    exact hz.symm
  rw [metricAtOne_eq_pullback, frame_density_eq_norm_deriv (𝓡∂ 2)
    ConformalDirichletModelTransport.trans_refl_eq.symm _ z c hz ht]
  change ‖deriv (fun u => exteriorPosition k l s T
    (ConformalBoundaryChartMeasure.point (𝓡∂ 2) idEquiv z c u)) t‖ = _
  rw [(hasDerivAt_position_point k l s T z c hz0 t).deriv]
  have hn := angle_squared_norm (k : ℝ) (l : ℝ) s T (z 1+t)
  rw [real_inner_self_eq_norm_sq] at hn
  rw [← hn, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

end SteklovLean.FraserSargentBoundaryLengthDensity

/-- info: 'SteklovLean.FraserSargentBoundaryLengthDensity.frame_density_eq_norm_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryLengthDensity.frame_density_eq_norm_deriv

/-- info: 'SteklovLean.FraserSargentBoundaryLengthDensity.point_eq_boundaryInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryLengthDensity.point_eq_boundaryInclusion

/-- info: 'SteklovLean.FraserSargentBoundaryLengthDensity.position_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryLengthDensity.position_point

/-- info: 'SteklovLean.FraserSargentBoundaryLengthDensity.hasDerivAt_position_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryLengthDensity.hasDerivAt_position_point

/-- info: 'SteklovLean.FraserSargentBoundaryLengthDensity.density_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryLengthDensity.density_eq
