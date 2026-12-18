module

public import SteklovLean.ConformalExtendedGeodesic
public import SteklovLean.RiemannianCoordinateMetricTensor

@[expose] public section

/-! Identify the intrinsic coordinate tensor with the actual metric on
the open continuation region, using its singleton identity chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalRegionMetricReading
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ClosableManifold
def regionTensor (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p))
    (p : U) : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  letI : RiemannianBundle (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  exact RiemannianCoordinateMetricTensor.tensor 𝓘(ℝ, Plane) (Module.Basis.finTwoProd ℝ) p


theorem region_frame (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) (p q : U) :
    letI : ChartedSpace Plane U := regionChartedSpace U hU hne
    letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
    chartFrame 𝓘(ℝ, Plane) p q = ContinuousLinearMap.id ℝ Plane := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  have he : extChartAt 𝓘(ℝ, Plane) p = extChartAt 𝓘(ℝ, Plane) q := by
    simp [extChartAt, regionChartedSpace,
      OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq]
  have hf : chartFrame 𝓘(ℝ, Plane) p q = chartFrame 𝓘(ℝ, Plane) q q := by
    simp only [chartFrame, tangentCoordChange_def, he]
  rw [hf, chartFrame_center]

/-- The coordinate tensor used in intrinsic speed conservation is exactly
the supplied continued metric, evaluated on the same planar vectors. -/
theorem regionTensor_apply (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) (p q : U) (v w : Plane) :
    letI : ChartedSpace Plane U := regionChartedSpace U hU hne
    letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
    regionTensor U hU hne g p q.1 v w = g.inner q v w := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  letI : RiemannianBundle (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hcoord : extChartAt 𝓘(ℝ, Plane) p q = q.1 := by
    simp [extChartAt, regionChartedSpace,
      OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq]
  have hinv : (extChartAt 𝓘(ℝ, Plane) p).symm q.1 = q := by
    rw [← hcoord]
    apply (extChartAt 𝓘(ℝ, Plane) p).left_inv
    simp [extChartAt_source, regionChartedSpace,
      OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
  change RiemannianCoordinateMetricTensor.tensor 𝓘(ℝ, Plane)
    (Module.Basis.finTwoProd ℝ) p q.1 v w = _
  rw [RiemannianCoordinateMetricTensor.tensor_apply_eq_chartMetric, hinv,
    chartMetric_apply, region_frame U hU hne p q]
  rfl

open ConformalExtendedGeodesic

/-- Conservation of speed measured in the actual continued metric, with
compatibility derived from that metric's intrinsic connection. -/
theorem region_speed_eq_initial (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) (p : U)
    {γ V : ℝ → Plane} {S : Set ℝ} (hS : IsOpen S) (hc : IsPreconnected S)
    (hregion : ∀ t ∈ S, γ t ∈ U)
    (hγ : ∀ t ∈ S, HasDerivAt γ (V t) t)
    (hV : ∀ t ∈ S,
      HasDerivAt V (-(regionConnection U hU hne g p (γ t) (V t) (V t))) t)
    {t t₀ : ℝ} (ht : t ∈ S) (ht₀ : t₀ ∈ S) :
    letI : ChartedSpace Plane U := regionChartedSpace U hU hne
    letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
    g.inner ⟨γ t, hregion t ht⟩ (V t) (V t) =
      g.inner ⟨γ t₀, hregion t₀ ht₀⟩ (V t₀) (V t₀) := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  letI : RiemannianBundle (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hchart : ∀ u ∈ S, γ u ∈ chartU 𝓘(ℝ, Plane) p := by
    simpa only [region_chartU U hU hne p] using hregion
  have hs := RiemannianCoordinateMetricTensor.source_speed_eq_initial
    𝓘(ℝ, Plane) (Module.Basis.finTwoProd ℝ) p hS hc hchart hγ hV ht ht₀
  change regionTensor U hU hne g p (γ t) (V t) (V t) =
    regionTensor U hU hne g p (γ t₀) (V t₀) (V t₀) at hs
  rw [regionTensor_apply U hU hne g p ⟨γ t, hregion t ht⟩,
    regionTensor_apply U hU hne g p ⟨γ t₀, hregion t₀ ht₀⟩] at hs
  exact hs

end SteklovLean.ConformalRegionMetricReading

/-- info: 'SteklovLean.ConformalRegionMetricReading.region_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRegionMetricReading.region_frame

/-- info: 'SteklovLean.ConformalRegionMetricReading.regionTensor_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRegionMetricReading.regionTensor_apply

/-- info: 'SteklovLean.ConformalRegionMetricReading.region_speed_eq_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRegionMetricReading.region_speed_eq_initial
