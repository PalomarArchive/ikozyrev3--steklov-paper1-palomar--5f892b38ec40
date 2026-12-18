module

public import SteklovLean.ConformalContinuousNormalMap
public import SteklovLean.ConformalNormalImageCoverage

@[expose] public section

/-! A single source-constructed witness retains the metric, flow, normal chart,
original Fermi map and inverse, and the exact original flow identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalNormalNeighborhood
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalExtendedGeodesic
open ConformalPhysicalNormalCoordinates ConformalAngularMetric ConformalRegionMetricReading
open ConformalFermiMixedVariation ConformalNormalBilinearForm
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

open ConformalNormalPatchData ConformalIntrinsicFermiPatch ConformalBoundaryReparameterization
open CompactOneSidedCollar
local notation "∂M" => {p : M // ModelWithCorners.IsBoundaryPoint I p}

open ConformalNormalPatchDomain

/-- Source-constructed injective continuous normal strip covering an original
neighborhood at every boundary point, with all actual local Fermi data retained.
Global smoothness and smooth inverse transfer remain separate obligations. -/
theorem exists_normal_neighborhood [CompactSpace ∂M] [Nonempty ∂M] :
    ∃ (P : ∀ p : ∂M, Data e (extChartAt I p.1 p.1) p.1) (S : Finset ∂M)
      (r : ℝ) (F : ∂M × OldTime → M),
      S.Nonempty ∧ (∀ x : ∂M, ∃ p ∈ S, x ∈ domain e (P p)) ∧ 0 < r ∧
      (∀ i ∈ S, ∀ x ∈ domain e (P i),
        F =ᶠ[𝓝 (x,zeroTime)] patch e (extChartAt I i.1 i.1) i.1 (P i).F) ∧
      (∀ x, F (x,zeroTime) = x.1) ∧
      (∀ x, ContinuousAt F (x,zeroTime)) ∧
      ContinuousOn F (univ ×ˢ strip r) ∧ InjOn F (univ ×ˢ strip r) ∧
      Topology.IsClosedEmbedding (fun p : ∂M × Icc (-r/2) 0 =>
        F (p.1,⟨(p.2 : ℝ),p.2.property.2⟩)) ∧
      (∀ x : ∂M, F '' (univ ×ˢ strip r) ∈ 𝓝 x.1) := by
  obtain ⟨P,S,r,F,hS,hcover,hr,hg,ht,hc,hcon,hinj,hemb⟩ :=
    ConformalContinuousNormalMap.exists_continuous_injective_normal_map (M := M) e
  exact ⟨P,S,r,F,hS,hcover,hr,hg,ht,hc,hcon,hinj,hemb,
    fun x => ConformalNormalImageCoverage.image_strip_mem_nhds e P S hcover hg hr x⟩

end SteklovLean.ConformalNormalNeighborhood

/-- info: 'SteklovLean.ConformalNormalNeighborhood.exists_normal_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalNeighborhood.exists_normal_neighborhood
