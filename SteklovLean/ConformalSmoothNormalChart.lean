module

public import SteklovLean.ConformalNormalMapDerivative
public import SteklovLean.SmoothLocalChartRestriction

@[expose] public section

/-! A genuine smooth normal chart for the continued metric, restricted to
the domain of its constructed geodesic variation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalSmoothNormalChart
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalExtendedGeodesic
open ConformalNormalMapDerivative
open ConformalReflectedInitialNormal ConformalSmoothBoundaryInitialData FullChartBoundaryParameter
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



variable (z : E) (c : M)




/-- A source-normal chart with smooth inverse on the whole open target. -/
theorem exists_smooth_normal_chart (hz : z ∈ (extChartAt I c).target)
    (hboundary : z ∈ frontier (range I))
    (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) (h0 : ((0, 0) : Plane) ∈ U)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) :
    ∃ (W : Set Plane) (β : Plane → Plane × Plane),
      IsOpen W ∧ (0, 0) ∈ W ∧ ContDiffOn ℝ ∞ β W ∧
      (∀ t : ℝ, (0, t) ∈ W → β (0, t) = initialPhase e z c t) ∧
      (∀ p ∈ W, (β p).1 ∈ U ∧
        HasDerivAt (fun s => β (s, p.2))
          ((β p).2, -(regionConnection U hU hne g ⟨(0, 0), h0⟩
            (β p).1 (β p).2 (β p).2)) p.1) ∧
      ∃ φ : OpenPartialHomeomorph Plane Plane,
        (φ : Plane → Plane) = (fun p => (β p).1) ∧
        (0, 0) ∈ φ.source ∧ φ.source ⊆ W ∧
        ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  obtain ⟨W, β, hW, h0W, hβ, hinit, hode, φ, hφ, hφ0, _⟩ :=
    exists_normal_variation_chart e z c hz hboundary U hU hne h0 g
  have hq : (extChartAt I c).symm z ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz
  have hd := position_derivative e z c hW h0W hβ hinit (hode (0, 0) h0W).2.fst
  obtain ⟨ψ, hψ, hψ0, hsub, hforward, hinverse⟩ :=
    SmoothLocalChartRestriction.exists_smooth_restriction hW h0W hβ.fst φ hφ hφ0
      (normalFrameEquiv I b c ((extChartAt I c).symm z) hq) hd
  exact ⟨W, β, hW, h0W, hβ, hinit, hode, ψ, hψ, hψ0, hsub, hforward, hinverse⟩

end SteklovLean.ConformalSmoothNormalChart

/-- info: 'SteklovLean.ConformalSmoothNormalChart.exists_smooth_normal_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothNormalChart.exists_smooth_normal_chart
