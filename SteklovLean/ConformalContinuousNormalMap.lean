module

public import SteklovLean.ConformalGluedNormalMap
public import SteklovLean.CompactOneSidedCollarContinuity
public import SteklovLean.OneSidedClosedStripEmbedding

@[expose] public section

/-! A single source-constructed witness retains the metric, flow, normal chart,
original Fermi map and inverse, and the exact original flow identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalContinuousNormalMap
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

/-- The source-constructed normal map is continuous on a whole uniform strip.
The same map and local Fermi witnesses are retained; only the radius shrinks. -/
theorem exists_continuous_injective_normal_map [CompactSpace ∂M] [Nonempty ∂M] :
    ∃ (P : ∀ p : ∂M, Data e (extChartAt I p.1 p.1) p.1) (S : Finset ∂M)
      (r : ℝ) (F : ∂M × OldTime → M),
      S.Nonempty ∧ (∀ x : ∂M, ∃ p ∈ S, x ∈ domain e (P p)) ∧ 0 < r ∧
      (∀ i ∈ S, ∀ x ∈ domain e (P i),
        F =ᶠ[𝓝 (x,zeroTime)] patch e (extChartAt I i.1 i.1) i.1 (P i).F) ∧
      (∀ x, F (x,zeroTime) = x.1) ∧
      (∀ x, ContinuousAt F (x,zeroTime)) ∧
      ContinuousOn F (univ ×ˢ strip r) ∧ InjOn F (univ ×ˢ strip r) ∧
      Topology.IsClosedEmbedding (fun p : ∂M × Icc (-r/2) 0 =>
        F (p.1,⟨(p.2 : ℝ),p.2.property.2⟩)) := by
  obtain ⟨P,S,r,F,hS,hcover,hr,hg,ht,hc,hinj⟩ :=
    ConformalGluedNormalMap.exists_injective_normal_map (M := M) e
  have hl : ∀ x : ∂M, ∃ W : Set (∂M × OldTime),
      IsOpen W ∧ (x,zeroTime) ∈ W ∧ ContinuousOn F W := by
    intro x
    obtain ⟨i,hi,hxi⟩ := hcover x
    have hd := domain_data e (P i) hxi
    have hs : IsOpen (strip (P i).s) := isOpen_Ioi.preimage continuous_subtype_val
    have hz : zeroTime ∈ strip (P i).s := by
      change -(P i).s < (0 : ℝ)
      linarith [(P i).s_pos]
    exact CompactOneSidedCollarContinuity.exists_open_continuousOn_of_eventuallyEq
      (hg i hi x hxi)
      ((isOpen_boundaryDomain e (extChartAt I i.1 i.1) i.1 isOpen_Ioo).prod hs)
      ⟨⟨hd.1,hd.2.2.1⟩,hz⟩
      (patch_continuousOn e (extChartAt I i.1 i.1) i.1 (P i).smooth_F.continuousOn)
  obtain ⟨s,U,hs,hU,hKU,hcont⟩ :=
    CompactOneSidedCollarContinuity.exists_uniform_continuous_strip isCompact_univ
      (fun x _ => hl x)
  have hsubr : univ ×ˢ strip (min r s) ⊆ (univ : Set ∂M) ×ˢ strip r := by
    intro p hp
    refine ⟨mem_univ _,?_⟩
    have ht : -(min r s) < (p.2 : ℝ) := hp.2
    change -r < (p.2 : ℝ)
    linarith [min_le_left r s]
  have hsubs : univ ×ˢ strip (min r s) ⊆ U ×ˢ strip s := by
    intro p hp
    refine ⟨hKU (mem_univ _),?_⟩
    have ht : -(min r s) < (p.2 : ℝ) := hp.2
    change -s < (p.2 : ℝ)
    linarith [min_le_right r s]
  exact ⟨P,S,min r s,F,hS,hcover,lt_min hr hs,hg,ht,hc,hcont.mono hsubs,hinj.mono hsubr,
    OneSidedClosedStripEmbedding.isClosedEmbedding_closedStrip (lt_min hr hs)
      (hcont.mono hsubs) (hinj.mono hsubr)⟩

end SteklovLean.ConformalContinuousNormalMap

/-- info: 'SteklovLean.ConformalContinuousNormalMap.exists_continuous_injective_normal_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalContinuousNormalMap.exists_continuous_injective_normal_map
