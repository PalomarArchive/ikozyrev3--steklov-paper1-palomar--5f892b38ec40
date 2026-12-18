module

public import SteklovLean.ConformalExtendedMetricTensor
public import SteklovLean.RiemannianSmoothChristoffel
public import Mathlib.LinearAlgebra.Basis.Fin

@[expose] public section

/-! Geodesic existence for the actual smooth metric on the extended open
region. The region's chart coordinates are the original planar coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalExtendedGeodesic
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ClosableManifold

theorem region_chartU (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) (p : U) :
    letI : ChartedSpace Plane U := regionChartedSpace U hU hne
    chartU 𝓘(ℝ, Plane) p = U := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  haveI : Nonempty U := hne.to_subtype
  simp [chartU, extChartAt_target, regionChartedSpace,
    OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]

/-- Install exactly the supplied smooth metric before reading its
constructed intrinsic connection in the region's planar chart. -/
def regionConnection (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p))
    (p : U) : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  letI : RiemannianBundle (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  exact RiemannianSmoothChristoffel.chartConnection 𝓘(ℝ, Plane) p

theorem exists_region_geodesic (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p))
    (p : U) (v : Plane) :
    ∃ γ V : ℝ → Plane, γ 0 = p.1 ∧ V 0 = v ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U ∧ HasDerivAt γ (V t) t ∧
        HasDerivAt V (-(regionConnection U hU hne g p (γ t) (V t) (V t))) t := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  letI : RiemannianBundle (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hp : p.1 ∈ chartU 𝓘(ℝ, Plane) p := by
    rw [region_chartU U hU hne p]
    exact p.2
  have h := RiemannianSmoothChristoffel.exists_local_geodesic
    𝓘(ℝ, Plane) (Module.Basis.finTwoProd ℝ) p hp v
  simpa only [region_chartU U hU hne p, regionConnection] using h
section PhysicalSource
open FullChartAffineWeakJet ConformalSourceMetricExtension ConformalPhysicalBoundaryRectangle
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- The original physical metric supplies both its continuation and local
geodesics for every initial vector in that continuation. In particular the
origin (the original boundary point) is an admissible initial position. -/
theorem exists_physical_metric_geodesics (c : M) {z : E}
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I)) :
    ∃ (ε : ℝ) (A B C : Plane → ℝ) (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty),
      0 < ε ∧ (0, 0) ∈ U ∧
      EqOn A (entry I b c z 0 0) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      EqOn B (fun p => -entry I b c z 0 1 p) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      EqOn C (entry I b c z 1 1) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      (letI : ChartedSpace Plane U := regionChartedSpace U hU hne
       letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
       ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
          (fun p : U => TangentSpace 𝓘(ℝ, Plane) p),
         (∀ p : U, g.inner p = tensor A B C p.1) ∧
         ∀ (p : U) (v : Plane), ∃ γ V : ℝ → Plane,
           γ 0 = p.1 ∧ V 0 = v ∧
           ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U ∧ HasDerivAt γ (V t) t ∧
             HasDerivAt V (-(regionConnection U hU hne g p (γ t) (V t) (V t))) t) := by
  obtain ⟨ε, A, B, C, U, hU, hne, hε, h0, eA, eB, eC, g, hg⟩ :=
    exists_physical_smooth_metric e c hz hboundary
  exact ⟨ε, A, B, C, U, hU, hne, hε, h0, eA, eB, eC, g, hg,
    exists_region_geodesic U hU hne g⟩
end PhysicalSource

end SteklovLean.ConformalExtendedGeodesic

/-- info: 'SteklovLean.ConformalExtendedGeodesic.region_chartU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalExtendedGeodesic.region_chartU

/-- info: 'SteklovLean.ConformalExtendedGeodesic.exists_region_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalExtendedGeodesic.exists_region_geodesic

/-- info: 'SteklovLean.ConformalExtendedGeodesic.exists_physical_metric_geodesics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalExtendedGeodesic.exists_physical_metric_geodesics
