module

public import SteklovLean.ConformalCrossChartFamilyUniqueness
public import SteklovLean.ConformalBoundaryReparameterization

@[expose] public section

/-! Compare actual normal families after physical boundary reparameterization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Set Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalNormalFamilyComparison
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
open ConformalExtendedMetricTensor ConformalExtendedGeodesic

local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance

variable (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) (centre : U)

variable (V : Set Plane) (hV : IsOpen V) (hneV : V.Nonempty)
    (gV : letI : ChartedSpace Plane V := regionChartedSpace V hV hneV
         letI : IsManifold 𝓘(ℝ, Plane) ∞ V := regionIsManifold V hV hneV
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : V => TangentSpace 𝓘(ℝ, Plane) p)) (centreV : V)


open ConformalBoundaryReparameterization ConformalCrossChartPhase Metric ConformalExtendedMetricTensor ConformalExtendedGeodesic
theorem exists_old_side_eq (c d : M) (z : E) (A B C : Plane → ℝ)
    (hmetric : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
      letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
      ∀ q : U, g.inner q = tensor A B C q.1)
    {r : ℝ} (hSU : Ioc (-r) 0 ×ˢ Ioo (-r) r ⊆ U)
    (hmap : MapsTo (reflectedPoint b z) (Ioc (-r) 0 ×ˢ Ioo (-r) r)
      (extChartAt I c).target)
    (hA : EqOn A (entry I b c z 0 0) (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hB : EqOn B (fun p => -entry I b c z 0 1 p) (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hC : EqOn C (entry I b c z 1 1) (Ioc (-r) 0 ×ˢ Ioo (-r) r))
 (zd : E) (Ad Bd Cd : Plane → ℝ)
    (hmetricV : letI : ChartedSpace Plane V := regionChartedSpace V hV hneV
      letI : IsManifold 𝓘(ℝ, Plane) ∞ V := regionIsManifold V hV hneV
      ∀ q : V, gV.inner q = tensor Ad Bd Cd q.1)
    {rd : ℝ} (hSV : Ioc (-rd) 0 ×ˢ Ioo (-rd) rd ⊆ V)
    (hmapV : MapsTo (reflectedPoint b zd) (Ioc (-rd) 0 ×ˢ Ioo (-rd) rd)
      (extChartAt I d).target)
    (hAd : EqOn Ad (entry I b d zd 0 0) (Ioc (-rd) 0 ×ˢ Ioo (-rd) rd))
    (hBd : EqOn Bd (fun p => -entry I b d zd 0 1 p) (Ioc (-rd) 0 ×ˢ Ioo (-rd) rd))
    (hCd : EqOn Cd (entry I b d zd 1 1) (Ioc (-rd) 0 ×ˢ Ioo (-rd) rd))



    (hz : z ∈ frontier (range I)) (hzd : zd ∈ frontier (range I))
    {α β : Plane → Plane × Plane} {Wα Wβ W : Set Plane}
    (hα : ContinuousOn α Wα) (hβ : ContinuousOn β Wβ)
    (hαinit : ∀ θ, (0,θ) ∈ Wα → α (0,θ) = initialPhase e z c θ)
    (hβinit : ∀ θ, (0,θ) ∈ Wβ → β (0,θ) = initialPhase e zd d θ)
    (hαode : ∀ p ∈ Wα, (α p).1 ∈ U ∧ HasDerivAt (fun t => α (t,p.2))
      ((α p).2, -(regionConnection U hU hne g centre (α p).1 (α p).2 (α p).2)) p.1)
    (hβode : ∀ p ∈ Wβ, (β p).1 ∈ V ∧ HasDerivAt (fun t => β (t,p.2))
      ((β p).2, -(regionConnection V hV hneV gV centreV (β p).1 (β p).2 (β p).2)) p.1)
    {θ₀ : ℝ} (hW : IsOpen W) (h0 : (θ₀,0) ∈ W)
    (hWα : ∀ p ∈ W, (p.2,p.1) ∈ Wα)
    (hWβ : ∀ p ∈ W, (p.2, parameter e zd d (physicalPoint e z c p.1)) ∈ Wβ)
    (hparam : ∀ p ∈ W, p.1 ∈ parameterDomain e z c)
    (hchart : ∀ p ∈ W, physicalPoint e z c p.1 ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    (hsource : ∀ p ∈ W, p.2 ≤ 0 → (α (p.2,p.1)).1 ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r)
    (htarget : ∀ p ∈ W, p.2 ≤ 0 → position I b c d z zd (α (p.2,p.1)).1 ∈ Ioc (-rd) 0 ×ˢ Ioo (-rd) rd)
    (hover : ∀ p ∈ W, p.2 ≤ 0 → reflectedPoint b z (α (p.2,p.1)).1 ∈ domain I d c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ ∈ ball θ₀ ε, ∀ t ∈ Ioc (-ε) 0,
      (position I b c d z zd (α (t,θ)).1, velocity I b c d z (α (t,θ)).1 (α (t,θ)).2) =
        β (t, parameter e zd d (physicalPoint e z c θ)) ∧
      (extChartAt I c).symm (reflectedPoint b z (α (t,θ)).1) =
        (extChartAt I d).symm (reflectedPoint b zd (β (t, parameter e zd d (physicalPoint e z c θ))).1) := by
  let τ : ℝ → ℝ := fun θ => parameter e zd d (physicalPoint e z c θ)
  let a : Plane → Plane × Plane := fun p => α (p.2,p.1)
  let bfamily : Plane → Plane × Plane := fun p => β (p.2,τ p.1)
  have ha : ContinuousOn a W := hα.comp continuous_swap.continuousOn hWα
  have hL : ContinuousOn (fun p : Plane => (p.2,τ p.1)) W := by
    intro p hp
    have ht := change_continuousAt e z zd c d hz (hparam p hp) (hchart p hp)
    exact (continuous_snd.continuousAt.prodMk
      (ht.comp (f := Prod.fst) continuous_fst.continuousAt)).continuousWithinAt
  have hb : ContinuousOn bfamily W := hβ.comp hL hWβ
  have hinit : ∀ θ, (θ,0) ∈ W →
      (position I b c d z zd (a (θ,0)).1, velocity I b c d z (a (θ,0)).1 (a (θ,0)).2) = bfamily (θ,0) := by
    intro θ hθ
    have hs := hαinit θ (hWα (θ,0) hθ)
    have ht := hβinit (τ θ) (hWβ (θ,0) hθ)
    dsimp only [a, bfamily]
    rw [hs, ht]
    exact (initial_phase_reparameterized e z zd c d hz hzd (hparam (θ,0) hθ) (hchart (θ,0) hθ)).2
  exact ConformalCrossChartFamilyUniqueness.exists_old_side_eq
    (α := a) (β := bfamily) (x₀ := θ₀)
    I b c U hU hne g centre V hV hneV gV centreV d z A B C hmetric hSU hmap hA hB hC
    zd Ad Bd Cd hmetricV hSV hmapV hAd hBd hCd hW h0
    (hβode _ (hWβ (θ₀,0) h0)).1 (ha.mono inter_subset_left) (hb.mono inter_subset_left)
    hsource htarget hover hinit
    (fun p hp _ => (hαode _ (hWα p hp)).2.hasDerivWithinAt)
    (fun p hp _ => (hβode _ (hWβ p hp)).2.hasDerivWithinAt)

end SteklovLean.ConformalNormalFamilyComparison

/-- info: 'SteklovLean.ConformalNormalFamilyComparison.exists_old_side_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalFamilyComparison.exists_old_side_eq
