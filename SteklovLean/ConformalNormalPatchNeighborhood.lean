module

public import SteklovLean.ConformalNormalPatchData
public import SteklovLean.LocalInverseNeighborhoodImage

@[expose] public section

/-! A single source-constructed witness retains the metric, flow, normal chart,
original Fermi map and inverse, and the exact original flow identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalNormalPatchNeighborhood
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

variable {z : E} {c : M}

theorem map_zero (P : Data e z c) : P.F (0,0) = (extChartAt I c).symm z := by
  have h := P.trace_F 0 ⟨by linarith [P.s_pos],P.s_pos⟩
  simpa only [physicalPoint,linePoint,zero_smul,add_zero] using h

/-- Shrinking to any relative neighborhood of the parameter origin preserves
coverage of a neighborhood of the original boundary center. -/
theorem image_inter_mem_nhds (P : Data e z c) {A : Set Plane}
    (hA : A ∈ 𝓝[Ioc (-P.s) 0 ×ˢ Ioo (-P.s) P.s] ((0,0) : Plane)) :
    P.F '' ((Ioc (-P.s) 0 ×ˢ Ioo (-P.s) P.s) ∩ A) ∈
      𝓝 ((extChartAt I c).symm z) := by
  have hz0 : ((0,0) : Plane) ∈ Ioc (-P.s) 0 ×ˢ Ioo (-P.s) P.s :=
    ⟨⟨by linarith [P.s_pos],le_rfl⟩,⟨by linarith [P.s_pos],P.s_pos⟩⟩
  have hn : P.F '' (Ioc (-P.s) 0 ×ˢ Ioo (-P.s) P.s) ∈ 𝓝 (P.F (0,0)) := by
    rw [map_zero e P]
    exact P.neighborhood
  have hg := P.smooth_G.continuousOn _ (mem_image_of_mem P.F hz0)
  have h := LocalInverseNeighborhoodImage.image_inter_mem_nhds
    hz0 P.left_inverse hn hg hA
  simpa only [map_zero e P] using h

/-- Every positive old-time/angle half-rectangle maps onto a neighborhood of
the original center, even when its radius is smaller than the constructor's. -/
theorem image_half_rectangle_mem_nhds (P : Data e z c) {δ : ℝ} (hδ : 0 < δ) :
    P.F '' (Ioc (-δ) 0 ×ˢ Ioo (-δ) δ) ∈ 𝓝 ((extChartAt I c).symm z) := by
  have hA : Ioo (-δ) δ ×ˢ Ioo (-δ) δ ∈ 𝓝 ((0,0) : Plane) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith,hδ⟩,⟨by linarith,hδ⟩⟩
  apply Filter.mem_of_superset (image_inter_mem_nhds e P (mem_nhdsWithin_of_mem_nhds hA))
  apply image_mono
  intro p hp
  exact ⟨⟨hp.2.1.1,hp.1.1.2⟩,hp.2.2⟩

end SteklovLean.ConformalNormalPatchNeighborhood

/-- info: 'SteklovLean.ConformalNormalPatchNeighborhood.map_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalPatchNeighborhood.map_zero

/-- info: 'SteklovLean.ConformalNormalPatchNeighborhood.image_inter_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalPatchNeighborhood.image_inter_mem_nhds

/-- info: 'SteklovLean.ConformalNormalPatchNeighborhood.image_half_rectangle_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalPatchNeighborhood.image_half_rectangle_mem_nhds
