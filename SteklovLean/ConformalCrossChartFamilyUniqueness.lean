module

public import SteklovLean.ConformalCrossChartContinuity
public import SteklovLean.ConformalRegionRelativeUniqueness

@[expose] public section

/-! Compare actual continued geodesic families across different original charts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter
open SteklovLean.CovariantHessianTransition SteklovLean.InducedLeviChristoffelTransition
open scoped ContDiff Topology
namespace SteklovLean.ConformalCrossChartFamilyUniqueness
open ProductHalfPlaneC1Splice ConformalSourceMetricExtension
open ConformalExtendedMetricTensor ConformalRegionMetricReading ConformalExtendedGeodesic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)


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

open ConformalReflectedLinearInverse BoundaryChartTransitionJet
variable (V : Set Plane) (hV : IsOpen V) (hneV : V.Nonempty)
    (gV : letI : ChartedSpace Plane V := regionChartedSpace V hV hneV
         letI : IsManifold 𝓘(ℝ, Plane) ∞ V := regionIsManifold V hV hneV
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : V => TangentSpace 𝓘(ℝ, Plane) p)) (centreV : V)


open ConformalCrossChartPhase Metric
theorem exists_old_side_eq (d : M) (z : E) (A B C : Plane → ℝ)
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


    {P : Type*} [PseudoMetricSpace P] {W : Set (P × ℝ)} {x₀ : P}
    {α β : P × ℝ → Plane × Plane}
    (hW : IsOpen W) (h0 : (x₀,0) ∈ W) (hq : (β (x₀,0)).1 ∈ V)
    (hα : ContinuousOn α (W ∩ (univ ×ˢ Iic 0)))
    (hβ : ContinuousOn β (W ∩ (univ ×ˢ Iic 0)))
    (hsource : ∀ p ∈ W, p.2 ≤ 0 → (α p).1 ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r)
    (htarget : ∀ p ∈ W, p.2 ≤ 0 → position I b c d z zd (α p).1 ∈ Ioc (-rd) 0 ×ˢ Ioo (-rd) rd)
    (hover : ∀ p ∈ W, p.2 ≤ 0 → reflectedPoint b z (α p).1 ∈ domain I d c)
    (hinit : ∀ x, (x,0) ∈ W →
      (position I b c d z zd (α (x,0)).1, velocity I b c d z (α (x,0)).1 (α (x,0)).2) = β (x,0))
    (hdα : ∀ p ∈ W, p.2 ≤ 0 → HasDerivWithinAt (fun t => α (p.1,t))
      ((α p).2, -(regionConnection U hU hne g centre (α p).1 (α p).2 (α p).2)) (Iic 0) p.2)
    (hdβ : ∀ p ∈ W, p.2 ≤ 0 → HasDerivWithinAt (fun t => β (p.1,t))
      ((β p).2, -(regionConnection V hV hneV gV centreV (β p).1 (β p).2 (β p).2)) (Iic 0) p.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ ball x₀ ε, ∀ t ∈ Ioc (-ε) 0,
      (position I b c d z zd (α (x,t)).1, velocity I b c d z (α (x,t)).1 (α (x,t)).2) = β (x,t) ∧
      (extChartAt I c).symm (reflectedPoint b z (α (x,t)).1) =
        (extChartAt I d).symm (reflectedPoint b zd (β (x,t)).1) := by
  let F : P × ℝ → Plane × Plane := fun p =>
    (position I b c d z zd (α p).1, velocity I b c d z (α p).1 (α p).2)
  have hF : ContinuousOn F (W ∩ (univ ×ˢ Iic 0)) :=
    ConformalCrossChartContinuity.phase_continuousOn I b c d z zd hα.fst hα.snd
      (fun p hp => hover p hp.1 hp.2.2)
  have hdF : ∀ p ∈ W, p.2 ≤ 0 → HasDerivWithinAt (fun t => F (p.1,t))
      ((F p).2, -(regionConnection V hV hneV gV centreV (F p).1 (F p).2 (F p).2)) (Iic 0) p.2 := by
    intro p hp ht
    have ha := hdα p hp ht
    have he : {s : ℝ | (p.1,s) ∈ W} ∈ 𝓝 p.2 :=
      (hW.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp
    have he' : ∀ᶠ s in 𝓝[Iic (0 : ℝ)] p.2, reflectedPoint b z (α (p.1,s)).1 ∈ domain I d c := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with s hs hs0
      exact hover (p.1,s) hs hs0
    exact ConformalCrossChartPhase.phase_hasDerivWithinAt_local
      I b c U hU hne g centre V hV hneV gV centreV d z A B C hmetric hSU hmap hA hB hC
      zd Ad Bd Cd hmetricV hSV hmapV hAd hBd hCd (hsource p hp ht) (htarget p hp ht)
      ((ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivWithinAt p.2 ha)
      ((ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt.comp_hasDerivWithinAt p.2 ha)
      (hover p hp ht) he'
  obtain ⟨ε, hε, heq⟩ := ConformalRegionRelativeUniqueness.exists_old_side_eq V hV hneV gV centreV
    hW h0 hq hF hβ (hinit x₀ h0) rfl hinit hdF hdβ
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h0)
  let R := min ε ρ
  have hR : 0 < R := lt_min hε hρ
  refine ⟨R, hR, ?_⟩
  intro x hx t ht
  have hpball : (x,t) ∈ ball (x₀,(0 : ℝ)) R := by
    rw [← ball_prod_same]
    refine ⟨hx, ?_⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨ht.1, lt_of_le_of_lt ht.2 hR⟩
  have hpW : (x,t) ∈ W := hρW (ball_subset_ball (min_le_right _ _) hpball)
  have htε : t ∈ Ioc (-ε) 0 := ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1, ht.2⟩
  have he := heq x (ball_subset_ball (min_le_left _ _) hx) t htε
  refine ⟨he, ?_⟩
  have hpos : position I b c d z zd (α (x,t)).1 = (β (x,t)).1 := congrArg Prod.fst he
  have hg := ConformalCrossChartPhase.source_point I b c d z zd (hover (x,t) hpW ht.2)
  rw [hpos] at hg
  exact hg.symm

end SteklovLean.ConformalCrossChartFamilyUniqueness

/-- info: 'SteklovLean.ConformalCrossChartFamilyUniqueness.exists_old_side_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCrossChartFamilyUniqueness.exists_old_side_eq
