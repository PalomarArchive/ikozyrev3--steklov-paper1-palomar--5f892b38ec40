module

public import SteklovLean.ConformalBoundaryReparameterization

@[expose] public section

/-! Construct the common parameter domain from actual original chart geometry. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalNormalParameterDomain
open ProductHalfPlaneC1Splice FullChartAffineWeakJet ConformalSourceMetricExtension
open ConformalReflectedInitialNormal BoundaryChartTransitionJet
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




open ConformalReflectedLinearInverse ConformalCrossChartPhase

open FullChartBoundaryParameter FullChartBoundaryTransition ConformalPhysicalNeighborhood
open ConformalSmoothBoundaryInitialData

open ConformalBoundaryReparameterization

/-- Shared original boundary point determines a valid boundary center in the
second chart, and its recovered parameter is zero. -/
theorem target_center_data (c d : M) (z zd : E)
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I))
    (hd : (extChartAt I c).symm z ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    (hcentre : zd = extChartAt I d ((extChartAt I c).symm z)) :
    zd ∈ (extChartAt I d).target ∧ zd ∈ frontier (range I) ∧
      parameter e zd d (physicalPoint e z c 0) = 0 := by
  have hp0 : physicalPoint e z c 0 = (extChartAt I c).symm z := by
    simp only [physicalPoint, linePoint, zero_smul, add_zero]
  have hb := physicalPoint_isBoundaryPoint e z c hboundary (zero_mem_parameterDomain e z c hz)
  rw [hp0] at hb
  have hd' : (extChartAt I c).symm z ∈ (extChartAt I d).source := by
    simpa only [extChartAt_source] using hd
  rw [hcentre]
  refine ⟨(extChartAt I d).map_source hd', coordinates_mem_model_boundary e d hd hb, ?_⟩
  rw [hp0]
  exact parameter_center e d _

/-- No common parameter domain or valid nearby target parameters are assumed.
The two original open variation domains and physical chart overlap construct them. -/
theorem exists_common_domain (c d : M) (z zd : E)
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I))
    (hd : (extChartAt I c).symm z ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    (hcentre : zd = extChartAt I d ((extChartAt I c).symm z))
    {Wα Wβ : Set Plane} (hWα : IsOpen Wα) (hWβ : IsOpen Wβ)
    (h0α : (0,0) ∈ Wα) (h0β : (0,0) ∈ Wβ) :
    ∃ W : Set Plane, IsOpen W ∧ (0,0) ∈ W ∧
      (∀ p ∈ W, (p.2,p.1) ∈ Wα) ∧
      (∀ p ∈ W, (p.2, parameter e zd d (physicalPoint e z c p.1)) ∈ Wβ) ∧
      (∀ p ∈ W, p.1 ∈ parameterDomain e z c) ∧
      (∀ p ∈ W, physicalPoint e z c p.1 ∈ (chartAt (EuclideanHalfSpace 2) d).source) := by
  let D : Set ℝ := parameterDomain e z c ∩
    (physicalPoint e z c) ⁻¹' (chartAt (EuclideanHalfSpace 2) d).source
  have hpoint : ContinuousOn (physicalPoint e z c) (parameterDomain e z c) := by
    intro t ht
    exact (smooth_physicalPoint e z c hboundary ht).continuousAt.continuousWithinAt
  have hD : IsOpen D := hpoint.isOpen_inter_preimage
    (isOpen_parameterDomain e z c hboundary) (chartAt (EuclideanHalfSpace 2) d).open_source
  have hp0 : physicalPoint e z c 0 = (extChartAt I c).symm z := by
    simp only [physicalPoint, linePoint, zero_smul, add_zero]
  have h0D : (0 : ℝ) ∈ D := ⟨zero_mem_parameterDomain e z c hz, by simpa only [mem_preimage, hp0] using hd⟩
  let τ : ℝ → ℝ := fun θ => parameter e zd d (physicalPoint e z c θ)
  have hτ : ContinuousOn τ D := by
    intro t ht
    exact (change_continuousAt e z zd c d hboundary ht.1 ht.2).continuousWithinAt
  have hτ0 : τ 0 = 0 := by
    dsimp only [τ]
    rw [hp0, hcentre]
    exact parameter_center e d _
  let S : Set Plane := D ×ˢ univ
  let L : Plane → Plane := fun p => (p.2,τ p.1)
  have hS : IsOpen S := hD.prod isOpen_univ
  have hL : ContinuousOn L S :=
    continuousOn_snd.prodMk (hτ.comp continuousOn_fst (fun p hp => hp.1))
  let A : Set Plane := S ∩ Prod.swap ⁻¹' Wα
  have hA : IsOpen A := hS.inter (hWα.preimage continuous_swap)
  let W : Set Plane := A ∩ L ⁻¹' Wβ
  have hW : IsOpen W := (hL.mono inter_subset_left).isOpen_inter_preimage hA hWβ
  refine ⟨W, hW, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨⟨h0D, mem_univ _⟩, h0α⟩, by change (0,τ 0) ∈ Wβ; rwa [hτ0]⟩
  · intro p hp
    exact hp.1.2
  · intro p hp
    exact hp.2
  · intro p hp
    exact hp.1.1.1.1
  · intro p hp
    exact hp.1.1.1.2

/-- Common variation domain at any point of an overlapping boundary arc.
The two chart centers need not represent the same point. -/
theorem exists_common_domain_at (c d : M) (z zd : E)
    (hboundary : z ∈ frontier (range I)) {θ₀ : ℝ}
    (hθ : θ₀ ∈ parameterDomain e z c)
    (hd : physicalPoint e z c θ₀ ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    {Wα Wβ : Set Plane} (hWα : IsOpen Wα) (hWβ : IsOpen Wβ)
    (h0α : (0,θ₀) ∈ Wα)
    (h0β : (0, parameter e zd d (physicalPoint e z c θ₀)) ∈ Wβ) :
    ∃ W : Set Plane, IsOpen W ∧ (θ₀,0) ∈ W ∧
      (∀ p ∈ W, (p.2,p.1) ∈ Wα) ∧
      (∀ p ∈ W, (p.2, parameter e zd d (physicalPoint e z c p.1)) ∈ Wβ) ∧
      (∀ p ∈ W, p.1 ∈ parameterDomain e z c) ∧
      (∀ p ∈ W, physicalPoint e z c p.1 ∈ (chartAt (EuclideanHalfSpace 2) d).source) := by
  let D : Set ℝ := parameterDomain e z c ∩
    (physicalPoint e z c) ⁻¹' (chartAt (EuclideanHalfSpace 2) d).source
  have hpoint : ContinuousOn (physicalPoint e z c) (parameterDomain e z c) := by
    intro t ht
    exact (smooth_physicalPoint e z c hboundary ht).continuousAt.continuousWithinAt
  have hD : IsOpen D := hpoint.isOpen_inter_preimage
    (isOpen_parameterDomain e z c hboundary) (chartAt (EuclideanHalfSpace 2) d).open_source
  have h0D : θ₀ ∈ D := ⟨hθ,hd⟩
  let τ : ℝ → ℝ := fun θ => parameter e zd d (physicalPoint e z c θ)
  have hτ : ContinuousOn τ D := by
    intro t ht
    exact (change_continuousAt e z zd c d hboundary ht.1 ht.2).continuousWithinAt
  let S : Set Plane := D ×ˢ univ
  let L : Plane → Plane := fun p => (p.2,τ p.1)
  have hS : IsOpen S := hD.prod isOpen_univ
  have hL : ContinuousOn L S :=
    continuousOn_snd.prodMk (hτ.comp continuousOn_fst (fun p hp => hp.1))
  let A : Set Plane := S ∩ Prod.swap ⁻¹' Wα
  have hA : IsOpen A := hS.inter (hWα.preimage continuous_swap)
  let W : Set Plane := A ∩ L ⁻¹' Wβ
  have hW : IsOpen W := (hL.mono inter_subset_left).isOpen_inter_preimage hA hWβ
  refine ⟨W, hW, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨⟨h0D, mem_univ _⟩, h0α⟩, h0β⟩
  · intro p hp
    exact hp.1.2
  · intro p hp
    exact hp.2
  · intro p hp
    exact hp.1.1.1.1
  · intro p hp
    exact hp.1.1.1.2

end SteklovLean.ConformalNormalParameterDomain

/-- info: 'SteklovLean.ConformalNormalParameterDomain.target_center_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalParameterDomain.target_center_data

/-- info: 'SteklovLean.ConformalNormalParameterDomain.exists_common_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalParameterDomain.exists_common_domain

/-- info: 'SteklovLean.ConformalNormalParameterDomain.exists_common_domain_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalParameterDomain.exists_common_domain_at
