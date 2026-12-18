module

public import SteklovLean.SmoothFieldOpenFlow
public import SteklovLean.ConformalExtendedGeodesic

@[expose] public section

/-! Jointly smooth geodesic flow for the exact metric installed on the
open continuation through the physical boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalExtendedGeodesic
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ClosableManifold

theorem exists_smooth_region_flow (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p))
    (p : U) (v : Plane) :
    ∃ (δ : ℝ) (α : (Plane × Plane) × ℝ → Plane × Plane), 0 < δ ∧
      ContDiffOn ℝ ∞ α (ball (p.1, v) δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ q ∈ ball (p.1, v) δ, α (q, 0) = q) ∧
      ∀ q ∈ ball (p.1, v) δ, ∀ t ∈ ball (0 : ℝ) δ,
        (α (q, t)).1 ∈ U ∧ HasDerivAt (fun s => α (q, s))
          ((α (q, t)).2, -(regionConnection U hU hne g p
            (α (q, t)).1 (α (q, t)).2 (α (q, t)).2)) t := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  letI : RiemannianBundle (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hp : p.1 ∈ chartU 𝓘(ℝ, Plane) p := by
    rw [region_chartU U hU hne p]
    exact p.2
  have h := RiemannianSmoothChristoffel.exists_smooth_geodesic_flow
    𝓘(ℝ, Plane) (Module.Basis.finTwoProd ℝ) p hp v
  simpa only [region_chartU U hU hne p, RiemannianSmoothChristoffel.spray,
    regionConnection] using h
end SteklovLean.ConformalExtendedGeodesic

/-- info: 'SteklovLean.ConformalExtendedGeodesic.exists_smooth_region_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalExtendedGeodesic.exists_smooth_region_flow
