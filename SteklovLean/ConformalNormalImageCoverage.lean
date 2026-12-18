module

public import SteklovLean.ConformalNormalMapGerms
public import SteklovLean.ConformalNormalPatchNeighborhood
public import SteklovLean.ConformalBoundaryTimeLift

@[expose] public section

/-! A single source-constructed witness retains the metric, flow, normal chart,
original Fermi map and inverse, and the exact original flow identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalNormalImageCoverage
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

open ConformalBoundaryTimeLift

/-- A centered local germ already forces image-neighborhood coverage for
EVERY positive-width intrinsic strip of the same global map. -/
theorem image_strip_mem_nhds_of_centered_germ {z : E} {c : M}
    (Q : Data e z c) {x : ∂M} (hx : (extChartAt I c).symm z = x.1)
    {F : ∂M × OldTime → M}
    (hg : F =ᶠ[𝓝 (x,zeroTime)] patch e z c Q.F)
    {r : ℝ} (hr : 0 < r) : F '' (univ ×ˢ strip r) ∈ 𝓝 x.1 := by
  let L := lift e z c Q.boundary x
  have hL : Tendsto L (𝓝 ((0,0) : Plane)) (𝓝 (x,zeroTime)) := by
    have h := lift_continuousAt_zero e z c Q.target Q.boundary x
    rw [ContinuousAt, lift_zero e z c Q.target Q.boundary x hx] at h
    exact h
  have he : {q | F (L q) = patch e z c Q.F (L q)} ∈ 𝓝 ((0,0) : Plane) := hL hg
  have ha : univ ×ˢ parameterDomain e z c ∈ 𝓝 ((0,0) : Plane) :=
    (isOpen_univ.prod (isOpen_parameterDomain e z c Q.boundary)).mem_nhds
      ⟨mem_univ _,zero_mem_parameterDomain e z c Q.target⟩
  have hs : univ ×ˢ strip r ∈ 𝓝 (x,zeroTime) :=
    (isOpen_univ.prod (isOpen_Ioi.preimage continuous_subtype_val)).mem_nhds
      ⟨mem_univ _,by change -r < (0 : ℝ); linarith⟩
  let A : Set Plane := ({q | F (L q) = patch e z c Q.F (L q)} ∩
    (univ ×ˢ parameterDomain e z c)) ∩ L ⁻¹' (univ ×ˢ strip r)
  have hA : A ∈ 𝓝 ((0,0) : Plane) := Filter.inter_mem (Filter.inter_mem he ha) (hL hs)
  have hn := ConformalNormalPatchNeighborhood.image_inter_mem_nhds e Q
    (mem_nhdsWithin_of_mem_nhds hA)
  rw [hx] at hn
  apply Filter.mem_of_superset hn
  rintro y ⟨q,⟨hq,hqA⟩,rfl⟩
  refine ⟨L q,hqA.2,?_⟩
  exact hqA.1.1.trans (patch_lift e z c Q.boundary x Q.F hq.1.2 hqA.1.2.2)

/-- The retained covering-family germs of the constructed normal map imply
coverage of an original manifold neighborhood at every boundary point. -/
theorem image_strip_mem_nhds
    (P : ∀ p : ∂M, Data e (extChartAt I p.1 p.1) p.1) (S : Finset ∂M)
    {F : ∂M × OldTime → M}
    (hcover : ∀ x : ∂M, ∃ p ∈ S, x ∈ domain e (P p))
    (hg : ∀ i ∈ S, ∀ x ∈ domain e (P i),
      F =ᶠ[𝓝 (x,zeroTime)] patch e (extChartAt I i.1 i.1) i.1 (P i).F)
    {r : ℝ} (hr : 0 < r) (x : ∂M) : F '' (univ ×ˢ strip r) ∈ 𝓝 x.1 := by
  obtain ⟨Q,hx,hgQ⟩ := ConformalNormalMapGerms.exists_centered_patch_germ e P S hcover hg x
  exact image_strip_mem_nhds_of_centered_germ e Q
    ((extChartAt I x.1).left_inv (mem_extChartAt_source x.1)) hgQ hr

end SteklovLean.ConformalNormalImageCoverage

/-- info: 'SteklovLean.ConformalNormalImageCoverage.image_strip_mem_nhds_of_centered_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalImageCoverage.image_strip_mem_nhds_of_centered_germ

/-- info: 'SteklovLean.ConformalNormalImageCoverage.image_strip_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalImageCoverage.image_strip_mem_nhds
