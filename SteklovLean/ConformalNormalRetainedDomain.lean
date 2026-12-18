module

public import SteklovLean.ConformalNormalParameterDomain
public import SteklovLean.ConformalCrossChartRetention
public import SteklovLean.NormalFlowOldSide

@[expose] public section

/-! Simultaneously retain a normal family in both old rectangles and the chart overlap. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalNormalRetainedDomain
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

open Metric

theorem exists_retained_domain (c d : M) (z zd : E)
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I))
    (hd : (extChartAt I c).symm z ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    (hcentre : zd = extChartAt I d ((extChartAt I c).symm z))
    {r rd : ℝ} (hr : 0 < r) (hrd : 0 < rd)
    (hmap : MapsTo (reflectedPoint b z) (Ioc (-r) 0 ×ˢ Ioo (-r) r) (extChartAt I c).target)
    {α : Plane → Plane × Plane} {Wα W : Set Plane}
    (hWα : IsOpen Wα) (h0α : (0,0) ∈ Wα) (hα : ContinuousOn α Wα)
    (hinit : ∀ θ, (0,θ) ∈ Wα → α (0,θ) = initialPhase e z c θ)
    (hder : ∀ p ∈ Wα, HasDerivAt (fun t => (α (t,p.2)).1.1) (α p).2.1 p.1)
    (hW : IsOpen W) (h0 : (0,0) ∈ W) (hsub : ∀ p ∈ W, (p.2,p.1) ∈ Wα) :
    ∃ V : Set Plane, IsOpen V ∧ (0,0) ∈ V ∧ V ⊆ W ∧
      (∀ p ∈ V, p.2 ≤ 0 → (α (p.2,p.1)).1 ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ V, p.2 ≤ 0 → reflectedPoint b z (α (p.2,p.1)).1 ∈ domain I d c) ∧
      (∀ p ∈ V, p.2 ≤ 0 → position I b c d z zd (α (p.2,p.1)).1 ∈ Ioc (-rd) 0 ×ˢ Ioo (-rd) rd) := by
  have ha0 : (α (0,0)).1 = (0,0) := by rw [hinit 0 h0α]; rfl
  have hv : 0 < (α (0,0)).2.1 := by
    rw [hinit 0 h0α]
    exact seamNormal_fst_pos e z c (zero_mem_parameterDomain e z c hz)
  obtain ⟨δ,hδ,hδW,hδold⟩ := NormalFlowOldSide.exists_old_side_rectangle hWα h0α hα
    (fun θ hθ => by rw [hinit θ hθ]; rfl) hv hder (half_pos hr)
  let W₀ := W ∩ (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
  have hW₀ : IsOpen W₀ := hW.inter (isOpen_Ioo.prod isOpen_Ioo)
  have h0W₀ : ((0,0) : Plane) ∈ W₀ := ⟨h0, ⟨by linarith,hδ⟩, ⟨by linarith,hδ⟩⟩
  have hs : ∀ p ∈ W₀, p.2 ≤ 0 → (α (p.2,p.1)).1 ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r := by
    intro p hp ht
    have hh := hδold p.2 hp.2.2 p.1 hp.2.1 ht
    exact ⟨⟨by linarith [hh.1.1], hh.1.2⟩, ⟨by linarith [hh.2.1], by linarith [hh.2.2]⟩⟩
  let γ : Plane → Plane := fun p => (α (p.2,p.1)).1
  have hγ : ContinuousOn γ W₀ := (hα.comp continuous_swap.continuousOn
    (fun p hp => hsub p hp.1)).fst
  have hR : ContinuousOn (fun p => reflectedPoint b z (γ p)) W₀ :=
    (reflectedPoint_smooth b z).continuous.comp_continuousOn hγ
  have hbase : ((0,0) : Plane) ∈ W₀ ∩ (univ ×ˢ Iic 0) := ⟨h0W₀,mem_univ _,by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  have hγ0 : reflectedPoint b z (γ (0,0)) = z := by
    dsimp only [γ]
    rw [ha0]
    simp [reflectedPoint]
  obtain ⟨ρ,hρ,hρW,hρover⟩ := BoundaryFamilyOverlap.exists_coordinate_overlap I c d hW₀ h0W₀
    ((hR.mono inter_subset_left) _ hbase)
    (fun p hp => hmap (hs p hp.1 hp.2.2))
    (by rw [hγ0,extChartAt_source]; exact hd)
  let W₁ : Set Plane := ball (0 : ℝ) ρ ×ˢ Ioo (-ρ) ρ
  have hW₁ : IsOpen W₁ := isOpen_ball.prod isOpen_Ioo
  have h0W₁ : ((0,0) : Plane) ∈ W₁ := ⟨mem_ball_self hρ,by linarith,hρ⟩
  have ho : ∀ p ∈ W₁, p.2 ≤ 0 → reflectedPoint b z (γ p) ∈ domain I d c :=
    fun p hp ht => hρover ⟨hp.1,hp.2.1,ht⟩
  have hzd := (ConformalNormalParameterDomain.target_center_data e c d z zd hz hboundary hd hcentre).2.1
  have hc : zd = transition I d c (reflectedPoint b z (γ (0,0))) := by
    rw [hγ0]
    exact hcentre
  obtain ⟨ε,hε,hεW,hεold⟩ := ConformalCrossChartRetention.exists_target_old_rectangle e c d z zd hzd
    hW₁ h0W₁ ((hγ.mono hρW).mono inter_subset_left)
    (fun p hp => ho p hp.1 hp.2.2) hc hrd
  let V : Set Plane := ball (0 : ℝ) ε ×ˢ Ioo (-ε) ε
  refine ⟨V, isOpen_ball.prod isOpen_Ioo, ⟨mem_ball_self hε,by linarith,hε⟩,
    fun p hp => (hρW (hεW hp)).1, ?_, ?_, ?_⟩
  · intro p hp ht
    exact hs p (hρW (hεW hp)) ht
  · intro p hp ht
    exact ho p (hεW hp) ht
  · intro p hp ht
    exact hεold ⟨hp.1,hp.2.1,ht⟩

end SteklovLean.ConformalNormalRetainedDomain

/-- info: 'SteklovLean.ConformalNormalRetainedDomain.exists_retained_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalRetainedDomain.exists_retained_domain
