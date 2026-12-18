module

public import SteklovLean.ConformalNormalRetainedDomainAt
public import SteklovLean.ConformalNormalFamilyComparison
public import SteklovLean.ConformalNormalRetainedDomain

@[expose] public section

/-! Cross-chart compatibility of actual normal variations, with common domain and
all old-side retention conditions constructed from original geometric data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Set Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalPhysicalNormalCompatibility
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



    (hz : z ∈ frontier (range I))
    {α β : Plane → Plane × Plane} {Wα Wβ : Set Plane}
    (hα : ContinuousOn α Wα) (hβ : ContinuousOn β Wβ)
    (hαinit : ∀ θ, (0,θ) ∈ Wα → α (0,θ) = initialPhase e z c θ)
    (hβinit : ∀ θ, (0,θ) ∈ Wβ → β (0,θ) = initialPhase e zd d θ)
    (hαode : ∀ p ∈ Wα, (α p).1 ∈ U ∧ HasDerivAt (fun t => α (t,p.2))
      ((α p).2, -(regionConnection U hU hne g centre (α p).1 (α p).2 (α p).2)) p.1)
    (hβode : ∀ p ∈ Wβ, (β p).1 ∈ V ∧ HasDerivAt (fun t => β (t,p.2))
      ((β p).2, -(regionConnection V hV hneV gV centreV (β p).1 (β p).2 (β p).2)) p.1)

    (hzTarget : z ∈ (extChartAt I c).target)
    (hd : (extChartAt I c).symm z ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    (hcentre : zd = extChartAt I d ((extChartAt I c).symm z))
    (hr : 0 < r) (hrd : 0 < rd)
    (hWα : IsOpen Wα) (hWβ : IsOpen Wβ) (h0α : (0,0) ∈ Wα) (h0β : (0,0) ∈ Wβ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ ∈ ball (0 : ℝ) ε, ∀ t ∈ Ioc (-ε) 0,
      (position I b c d z zd (α (t,θ)).1, velocity I b c d z (α (t,θ)).1 (α (t,θ)).2) =
        β (t, parameter e zd d (physicalPoint e z c θ)) ∧
      (extChartAt I c).symm (reflectedPoint b z (α (t,θ)).1) =
        (extChartAt I d).symm (reflectedPoint b zd (β (t, parameter e zd d (physicalPoint e z c θ))).1) := by
  obtain ⟨W,hW,h0,haW,hbW,hparam,hchart⟩ :=
    ConformalNormalParameterDomain.exists_common_domain e c d z zd hzTarget hz hd hcentre hWα hWβ h0α h0β
  have hder : ∀ p ∈ Wα, HasDerivAt (fun t => (α (t,p.2)).1.1) (α p).2.1 p.1 := by
    intro p hp
    have h := (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt p.1 (hαode p hp).2
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 h
  obtain ⟨Q,hQ,h0Q,hQW,hsource,hover,htarget⟩ :=
    ConformalNormalRetainedDomain.exists_retained_domain e c d z zd hzTarget hz hd hcentre
      hr hrd hmap hWα h0α hα hαinit hder hW h0 haW
  have hzd := (ConformalNormalParameterDomain.target_center_data e c d z zd hzTarget hz hd hcentre).2.1
  exact ConformalNormalFamilyComparison.exists_old_side_eq
    (α := α) (β := β) (W := Q)
    e U hU hne g centre V hV hneV gV centreV c d z A B C hmetric hSU hmap hA hB hC
    zd Ad Bd Cd hmetricV hSV hmapV hAd hBd hCd hz hzd hα hβ hαinit hβinit hαode hβode hQ h0Q
    (fun p hp => haW p (hQW hp)) (fun p hp => hbW p (hQW hp))
    (fun p hp => hparam p (hQW hp)) (fun p hp => hchart p (hQW hp)) hsource htarget hover

/-- Physical normal compatibility at any shared boundary point of two patches,
with independently chosen chart centers and continuation metrics. The base
parameters lie inside the retained coefficient rectangles. All nearby domain,
trajectory retention, phase matching and transformed ODE conditions are derived. -/
theorem exists_old_side_eq_at (c d : M) (z : E) (A B C : Plane → ℝ)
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
    {α β : Plane → Plane × Plane} {Wα Wβ : Set Plane}
    (hα : ContinuousOn α Wα) (hβ : ContinuousOn β Wβ)
    (hαinit : ∀ θ, (0,θ) ∈ Wα → α (0,θ) = initialPhase e z c θ)
    (hβinit : ∀ θ, (0,θ) ∈ Wβ → β (0,θ) = initialPhase e zd d θ)
    (hαode : ∀ p ∈ Wα, (α p).1 ∈ U ∧ HasDerivAt (fun t => α (t,p.2))
      ((α p).2, -(regionConnection U hU hne g centre (α p).1 (α p).2 (α p).2)) p.1)
    (hβode : ∀ p ∈ Wβ, (β p).1 ∈ V ∧ HasDerivAt (fun t => β (t,p.2))
      ((β p).2, -(regionConnection V hV hneV gV centreV (β p).1 (β p).2 (β p).2)) p.1)

    {θ₀ : ℝ} (hθ : θ₀ ∈ parameterDomain e z c)
    (hd : physicalPoint e z c θ₀ ∈ (chartAt (EuclideanHalfSpace 2) d).source)
    (hr : 0 < r) (hrd : 0 < rd)
    (hθr : θ₀ ∈ Ioo (-r) r)
    (hτr : parameter e zd d (physicalPoint e z c θ₀) ∈ Ioo (-rd) rd)
    (hWα : IsOpen Wα) (hWβ : IsOpen Wβ) (h0α : (0,θ₀) ∈ Wα)
    (h0β : (0, parameter e zd d (physicalPoint e z c θ₀)) ∈ Wβ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ ∈ ball θ₀ ε, ∀ t ∈ Ioc (-ε) 0,
      (position I b c d z zd (α (t,θ)).1, velocity I b c d z (α (t,θ)).1 (α (t,θ)).2) =
        β (t, parameter e zd d (physicalPoint e z c θ)) ∧
      (extChartAt I c).symm (reflectedPoint b z (α (t,θ)).1) =
        (extChartAt I d).symm (reflectedPoint b zd (β (t, parameter e zd d (physicalPoint e z c θ))).1) := by
  obtain ⟨W,hW,h0,haW,hbW,hparam,hchart⟩ :=
    ConformalNormalParameterDomain.exists_common_domain_at e c d z zd hz hθ hd hWα hWβ h0α h0β
  have hder : ∀ p ∈ Wα, HasDerivAt (fun t => (α (t,p.2)).1.1) (α p).2.1 p.1 := by
    intro p hp
    have h := (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt p.1 (hαode p hp).2
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 h
  obtain ⟨Q,hQ,h0Q,hQW,hsource,hover,htarget⟩ :=
    ConformalNormalRetainedDomainAt.exists_retained_domain_at e c d z zd hz hzd hθ hd
      hr hrd hθr hτr hmap hWα h0α hα hαinit hder hW h0 haW
  exact ConformalNormalFamilyComparison.exists_old_side_eq
    (α := α) (β := β) (W := Q)
    e U hU hne g centre V hV hneV gV centreV c d z A B C hmetric hSU hmap hA hB hC
    zd Ad Bd Cd hmetricV hSV hmapV hAd hBd hCd hz hzd hα hβ hαinit hβinit hαode hβode hQ h0Q
    (fun p hp => haW p (hQW hp)) (fun p hp => hbW p (hQW hp))
    (fun p hp => hparam p (hQW hp)) (fun p hp => hchart p (hQW hp)) hsource htarget hover

end SteklovLean.ConformalPhysicalNormalCompatibility

/-- info: 'SteklovLean.ConformalPhysicalNormalCompatibility.exists_old_side_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalNormalCompatibility.exists_old_side_eq

/-- info: 'SteklovLean.ConformalPhysicalNormalCompatibility.exists_old_side_eq_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalNormalCompatibility.exists_old_side_eq_at
