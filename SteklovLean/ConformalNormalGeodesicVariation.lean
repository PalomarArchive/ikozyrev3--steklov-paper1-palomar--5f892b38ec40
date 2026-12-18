module

public import SteklovLean.ConformalSmoothBoundaryInitialData
public import SteklovLean.ConformalExtendedSmoothFlow

@[expose] public section

/-! Constructed normal geodesic variation for the continued metric,
initialized by the actual source boundary position and normal field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalNormalGeodesicVariation
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor
open ConformalSmoothBoundaryInitialData FullChartBoundaryParameter ConformalExtendedGeodesic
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


/-- One smooth variation on an open neighborhood of the seam origin.
The geodesic equation and initial data are derived from the constructed flow. -/
theorem exists_normal_variation (hz : z ∈ (extChartAt I c).target)
    (hboundary : z ∈ frontier (range I))
    (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) (h0 : ((0, 0) : Plane) ∈ U)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) :
    ∃ (W : Set Plane) (β : Plane → Plane × Plane),
      IsOpen W ∧ (0, 0) ∈ W ∧ ContDiffOn ℝ ∞ β W ∧
      (∀ t : ℝ, (0, t) ∈ W → β (0, t) = initialPhase e z c t) ∧
      ∀ p ∈ W, (β p).1 ∈ U ∧
        HasDerivAt (fun s => β (s, p.2))
          ((β p).2, -(regionConnection U hU hne g ⟨(0, 0), h0⟩
            (β p).1 (β p).2 (β p).2)) p.1 := by
  obtain ⟨δ, α, hδ, hα, hinit, hode⟩ :=
    exists_smooth_region_flow U hU hne g ⟨(0, 0), h0⟩ (seamNormal e z c 0)
  let S : Set Plane := univ ×ˢ parameterDomain e z c
  let L : Plane → (Plane × Plane) × ℝ := fun p => (initialPhase e z c p.2, p.1)
  let D := ball (((0, 0) : Plane), seamNormal e z c 0) δ ×ˢ ball (0 : ℝ) δ
  let W := S ∩ L ⁻¹' D
  have hS : IsOpen S := isOpen_univ.prod (isOpen_parameterDomain e z c hboundary)
  have hL : ContDiffOn ℝ ∞ L S := by
    exact ((smooth_initialPhase e z c hboundary).comp contDiffOn_snd
      (fun p hp => hp.2)).prodMk contDiffOn_fst
  have hW : IsOpen W := hL.continuousOn.isOpen_inter_preimage hS
    (isOpen_ball.prod isOpen_ball)
  have hW0 : ((0, 0) : Plane) ∈ W := by
    refine ⟨⟨mem_univ _, zero_mem_parameterDomain e z c hz⟩, ?_⟩
    change (initialPhase e z c 0, (0 : ℝ)) ∈ D
    simp [D, initialPhase, hδ]
  refine ⟨W, fun p => α (L p), hW, hW0, ?_, ?_, ?_⟩
  · exact hα.comp (hL.mono inter_subset_left) (fun p hp => hp.2)
  · intro t ht
    exact hinit _ ht.2.1
  · intro p hp
    exact hode _ hp.2.1 _ hp.2.2

end SteklovLean.ConformalNormalGeodesicVariation

/-- info: 'SteklovLean.ConformalNormalGeodesicVariation.exists_normal_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalGeodesicVariation.exists_normal_variation
