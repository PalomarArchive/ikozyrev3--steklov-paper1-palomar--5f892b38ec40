module

public import SteklovLean.ConformalNormalParameterDomain
public import SteklovLean.ConformalCrossChartRetention
public import SteklovLean.NormalFlowOldSideAt

@[expose] public section

/-! Simultaneously retain a normal family in both old rectangles and the chart overlap. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalNormalRetainedDomainAt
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

theorem exists_retained_domain_at (c d : M) (z zd : E)
    (hboundary : z ∈ frontier (range I)) (hzd : zd ∈ frontier (range I))
    {θ₀ : ℝ} (hθ : θ₀ ∈ parameterDomain e z c)
    (hd : physicalPoint e z c θ₀ ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    {r rd : ℝ} (hr : 0 < r) (hrd : 0 < rd)
    (hθr : θ₀ ∈ Ioo (-r) r)
    (hτr : parameter e zd d (physicalPoint e z c θ₀) ∈ Ioo (-rd) rd)
    (hmap : MapsTo (reflectedPoint b z) (Ioc (-r) 0 ×ˢ Ioo (-r) r) (extChartAt I c).target)
    {α : Plane → Plane × Plane} {Wα W : Set Plane}
    (hWα : IsOpen Wα) (h0α : (0,θ₀) ∈ Wα) (hα : ContinuousOn α Wα)
    (hinit : ∀ θ, (0,θ) ∈ Wα → α (0,θ) = initialPhase e z c θ)
    (hder : ∀ p ∈ Wα, HasDerivAt (fun t => (α (t,p.2)).1.1) (α p).2.1 p.1)
    (hW : IsOpen W) (h0 : (θ₀,0) ∈ W) (hsub : ∀ p ∈ W, (p.2,p.1) ∈ Wα) :
    ∃ V : Set Plane, IsOpen V ∧ (θ₀,0) ∈ V ∧ V ⊆ W ∧
      (∀ p ∈ V, p.2 ≤ 0 → (α (p.2,p.1)).1 ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ V, p.2 ≤ 0 → reflectedPoint b z (α (p.2,p.1)).1 ∈ domain I d c) ∧
      (∀ p ∈ V, p.2 ≤ 0 → position I b c d z zd (α (p.2,p.1)).1 ∈ Ioc (-rd) 0 ×ˢ Ioo (-rd) rd) := by
  have ha0 : (α (0,θ₀)).1 = (0,θ₀) := by rw [hinit θ₀ h0α]; rfl
  have hv : 0 < (α (0,θ₀)).2.1 := by
    rw [hinit θ₀ h0α]
    exact seamNormal_fst_pos e z c hθ
  let η := min (r / 2) (min ((θ₀+r)/2) ((r-θ₀)/2))
  have hη : 0 < η := lt_min (half_pos hr)
    (lt_min (by linarith [hθr.1]) (by linarith [hθr.2]))
  have hηr : η ≤ r / 2 := min_le_left _ _
  have hηl : η ≤ (θ₀+r)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηu : η ≤ (r-θ₀)/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ,hδ,hδW,hδold⟩ := NormalFlowOldSide.exists_old_side_rectangle_at hWα h0α hα
    (fun θ hθ => by rw [hinit θ hθ]; rfl) hv hder hη
  let W₀ := W ∩ (Ioo (θ₀-δ) (θ₀+δ) ×ˢ Ioo (-δ) δ)
  have hW₀ : IsOpen W₀ := hW.inter (isOpen_Ioo.prod isOpen_Ioo)
  have h0W₀ : ((θ₀,0) : Plane) ∈ W₀ := ⟨h0, ⟨by linarith,by linarith⟩, ⟨by linarith,hδ⟩⟩
  have hs : ∀ p ∈ W₀, p.2 ≤ 0 → (α (p.2,p.1)).1 ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r := by
    intro p hp ht
    have hh := hδold p.2 hp.2.2 p.1 hp.2.1 ht
    exact ⟨⟨by linarith [hh.1.1], hh.1.2⟩, ⟨by linarith [hh.2.1], by linarith [hh.2.2]⟩⟩
  let γ : Plane → Plane := fun p => (α (p.2,p.1)).1
  have hγ : ContinuousOn γ W₀ := (hα.comp continuous_swap.continuousOn
    (fun p hp => hsub p hp.1)).fst
  have hR : ContinuousOn (fun p => reflectedPoint b z (γ p)) W₀ :=
    (reflectedPoint_smooth b z).continuous.comp_continuousOn hγ
  have hbase : ((θ₀,0) : Plane) ∈ W₀ ∩ (univ ×ˢ Iic 0) := ⟨h0W₀,mem_univ _,by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  have hγ0 : (extChartAt I c).symm (reflectedPoint b z (γ (θ₀,0))) =
      physicalPoint e z c θ₀ := by
    dsimp only [γ]
    rw [ha0]
    simp only [reflectedPoint, zero_smul, sub_zero, physicalPoint, linePoint]
  obtain ⟨ρ,hρ,hρW,hρover⟩ := BoundaryFamilyOverlap.exists_coordinate_overlap I c d hW₀ h0W₀
    ((hR.mono inter_subset_left) _ hbase)
    (fun p hp => hmap (hs p hp.1 hp.2.2))
    (by rw [hγ0,extChartAt_source]; exact hd)
  let W₁ : Set Plane := ball θ₀ ρ ×ˢ Ioo (-ρ) ρ
  have hW₁ : IsOpen W₁ := isOpen_ball.prod isOpen_Ioo
  have h0W₁ : ((θ₀,0) : Plane) ∈ W₁ := ⟨mem_ball_self hρ,by linarith,hρ⟩
  have ho : ∀ p ∈ W₁, p.2 ≤ 0 → reflectedPoint b z (γ p) ∈ domain I d c :=
    fun p hp ht => hρover ⟨hp.1,hp.2.1,ht⟩
  have hb : position I b c d z zd (γ (θ₀,0)) ∈ Ioo (-rd) rd ×ˢ Ioo (-rd) rd := by
    have he := congrArg Prod.fst
      (initial_phase_reparameterized e z zd c d hboundary hzd hθ hd).2
    change position I b c d z zd (0,θ₀) = (0, parameter e zd d (physicalPoint e z c θ₀)) at he
    change position I b c d z zd (α (0,θ₀)).1 ∈ _
    rw [ha0, he]
    exact ⟨⟨by linarith,hrd⟩,hτr⟩
  obtain ⟨ε,hε,hεW,hεold⟩ := ConformalCrossChartRetention.exists_target_old_rectangle_at e c d z zd hzd
    hW₁ h0W₁ ((hγ.mono hρW).mono inter_subset_left)
    (fun p hp => ho p hp.1 hp.2.2) hb
  let V : Set Plane := ball θ₀ ε ×ˢ Ioo (-ε) ε
  refine ⟨V, isOpen_ball.prod isOpen_Ioo, ⟨mem_ball_self hε,by linarith,hε⟩,
    fun p hp => (hρW (hεW hp)).1, ?_, ?_, ?_⟩
  · intro p hp ht
    exact hs p (hρW (hεW hp)) ht
  · intro p hp ht
    exact ho p (hεW hp) ht
  · intro p hp ht
    exact hεold ⟨hp.1,hp.2.1,ht⟩

end SteklovLean.ConformalNormalRetainedDomainAt

/-- info: 'SteklovLean.ConformalNormalRetainedDomainAt.exists_retained_domain_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalRetainedDomainAt.exists_retained_domain_at
