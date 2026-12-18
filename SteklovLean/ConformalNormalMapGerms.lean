module

public import SteklovLean.ConformalNormalPatchCompatibility

@[expose] public section

/-! A single source-constructed witness retains the metric, flow, normal chart,
original Fermi map and inverse, and the exact original flow identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalNormalMapGerms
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

/-- Agreement with a covering family implies agreement with ANY constructed
patch at a point of its domain, including a fresh patch centered at that point. -/
theorem eventuallyEq_any_patch
    (P : ∀ p : ∂M, Data e (extChartAt I p.1 p.1) p.1) (S : Finset ∂M)
    {F : ∂M × OldTime → M}
    (hcover : ∀ x : ∂M, ∃ p ∈ S, x ∈ domain e (P p))
    (hg : ∀ i ∈ S, ∀ x ∈ domain e (P i),
      F =ᶠ[𝓝 (x,zeroTime)] patch e (extChartAt I i.1 i.1) i.1 (P i).F)
    {z : E} {c : M} (Q : Data e z c) {x : ∂M} (hx : x ∈ domain e Q) :
    F =ᶠ[𝓝 (x,zeroTime)] patch e z c Q.F := by
  obtain ⟨i,hi,hxi⟩ := hcover x
  exact (hg i hi x hxi).trans
    (ConformalNormalPatchCompatibility.eventuallyEq e (P i) Q ⟨hxi,hx⟩)

/-- For every original boundary point the same global map agrees locally
with a source-constructed patch centered exactly at that point. -/
theorem exists_centered_patch_germ
    (P : ∀ p : ∂M, Data e (extChartAt I p.1 p.1) p.1) (S : Finset ∂M)
    {F : ∂M × OldTime → M}
    (hcover : ∀ x : ∂M, ∃ p ∈ S, x ∈ domain e (P p))
    (hg : ∀ i ∈ S, ∀ x ∈ domain e (P i),
      F =ᶠ[𝓝 (x,zeroTime)] patch e (extChartAt I i.1 i.1) i.1 (P i).F)
    (x : ∂M) :
    ∃ Q : Data e (extChartAt I x.1 x.1) x.1,
      x ∈ domain e Q ∧ F =ᶠ[𝓝 (x,zeroTime)]
        patch e (extChartAt I x.1 x.1) x.1 Q.F := by
  obtain ⟨Q,hx⟩ := exists_patch_at e x
  exact ⟨Q,hx,eventuallyEq_any_patch e P S hcover hg Q hx⟩

end SteklovLean.ConformalNormalMapGerms

/-- info: 'SteklovLean.ConformalNormalMapGerms.eventuallyEq_any_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalMapGerms.eventuallyEq_any_patch

/-- info: 'SteklovLean.ConformalNormalMapGerms.exists_centered_patch_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalMapGerms.exists_centered_patch_germ
