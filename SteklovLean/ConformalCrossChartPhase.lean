module

public import SteklovLean.ConformalReflectedPhase
public import SteklovLean.ConformalInverseReflectedPhase

@[expose] public section

/-! Complete geodesic phase transport between two actual continued metrics. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter
open SteklovLean.CovariantHessianTransition SteklovLean.InducedLeviChristoffelTransition
open scoped ContDiff Topology
namespace SteklovLean.ConformalCrossChartPhase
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


def position (d : M) (z zd : E) (x : Plane) : Plane :=
  inversePoint b zd (transition I d c (reflectedPoint b z x))

def velocity (d : M) (z : E) (x v : Plane) : Plane :=
  inverseLinear b (first I d c (reflectedPoint b z x) (reflectedLinear b v))

theorem target_point (d : M) {y : E} (hy : y ∈ domain I d c) :
    (extChartAt I d).symm (transition I d c y) = (extChartAt I c).symm y := by
  change (extChartAt I d).symm (extChartAt I d ((extChartAt I c).symm y)) = _
  exact (extChartAt I d).left_inv hy.2

/-- Composite reflected coordinates represent exactly the same original point. -/
theorem source_point (d : M) (z zd : E) {x : Plane}
    (hx : reflectedPoint b z x ∈ domain I d c) :
    (extChartAt I d).symm (reflectedPoint b zd (position I b c d z zd x)) =
      (extChartAt I c).symm (reflectedPoint b z x) := by
  rw [position, point_inverse]
  exact target_point I c d hx

/-- The complete composite phase satisfies the TARGET continued metric ODE.
Both continued connections are the actual intrinsic connections of their metrics. -/
theorem phase_hasDerivWithinAt (d : M) (z : E) (A B C : Plane → ℝ)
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

    {γ v : ℝ → Plane} {J : Set ℝ} {t : ℝ}
    (ht : γ t ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r)
    (htV : position I b c d z zd (γ t) ∈ Ioc (-rd) 0 ×ˢ Ioo (-rd) rd)
    (hγ : HasDerivWithinAt γ (v t) J t)
    (hv : HasDerivWithinAt v (-(regionConnection U hU hne g centre (γ t) (v t) (v t))) J t)
    (hover : reflectedPoint b z (γ t) ∈ domain I d c)
    (hcurve : MapsTo (fun s => reflectedPoint b z (γ s)) J (domain I d c)) :
    HasDerivWithinAt (fun s => (position I b c d z zd (γ s), velocity I b c d z (γ s) (v s)))
      (velocity I b c d z (γ t) (v t),
        -(regionConnection V hV hneV gV centreV (position I b c d z zd (γ t))
          (velocity I b c d z (γ t) (v t)) (velocity I b c d z (γ t) (v t)))) J t := by
  have h := ConformalReflectedPhase.phase_in_other_chart_hasDerivWithinAt
    I b c U hU hne g centre z A B C hmetric hSU hmap hA hB hC ht hγ hv d hover hcurve
  have hp := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h
  have hw := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h
  have hw' : HasDerivWithinAt
      (fun s => first I d c (reflectedPoint b z (γ s)) (reflectedLinear b (v s)))
      (-(RiemannianCoordinateMetricTensor.connection I d
        (transition I d c (reflectedPoint b z (γ t)))
        (first I d c (reflectedPoint b z (γ t)) (reflectedLinear b (v t)))
        (first I d c (reflectedPoint b z (γ t)) (reflectedLinear b (v t))))) J t := by
    simpa only [RiemannianCoordinateMetricTensor.connection, target_point I c d hover,
      Function.comp_def, ContinuousLinearMap.coe_snd', Prod.snd] using hw
  exact ConformalInverseReflectedPhase.phase_hasDerivWithinAt
    I b d V hV hneV gV centreV zd Ad Bd Cd hmetricV hSV hmapV hAd hBd hCd htV hp hw'

/-- Only local overlap retention in the within-time filter is necessary. -/
theorem phase_hasDerivWithinAt_local (d : M) (z : E) (A B C : Plane → ℝ)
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

    {γ v : ℝ → Plane} {J : Set ℝ} {t : ℝ}
    (ht : γ t ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r)
    (htV : position I b c d z zd (γ t) ∈ Ioc (-rd) 0 ×ˢ Ioo (-rd) rd)
    (hγ : HasDerivWithinAt γ (v t) J t)
    (hv : HasDerivWithinAt v (-(regionConnection U hU hne g centre (γ t) (v t) (v t))) J t)
    (hover : reflectedPoint b z (γ t) ∈ domain I d c)
    (hcurve : ∀ᶠ s in nhdsWithin t J, reflectedPoint b z (γ s) ∈ domain I d c) :
    HasDerivWithinAt (fun s => (position I b c d z zd (γ s), velocity I b c d z (γ s) (v s)))
      (velocity I b c d z (γ t) (v t),
        -(regionConnection V hV hneV gV centreV (position I b c d z zd (γ t))
          (velocity I b c d z (γ t) (v t)) (velocity I b c d z (γ t) (v t)))) J t := by
  let K := J ∩ {s | reflectedPoint b z (γ s) ∈ domain I d c}
  have hK : K ∈ nhdsWithin t J := Filter.inter_mem self_mem_nhdsWithin hcurve
  have h := phase_hasDerivWithinAt I b c U hU hne g centre V hV hneV gV centreV
    d z A B C hmetric hSU hmap hA hB hC zd Ad Bd Cd hmetricV hSV hmapV hAd hBd hCd
    ht htV (hγ.mono (show K ⊆ J from inter_subset_left))
    (hv.mono (show K ⊆ J from inter_subset_left)) hover (fun s hs => hs.2)
  exact h.mono_of_mem_nhdsWithin hK

end SteklovLean.ConformalCrossChartPhase

/-- info: 'SteklovLean.ConformalCrossChartPhase.target_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCrossChartPhase.target_point

/-- info: 'SteklovLean.ConformalCrossChartPhase.source_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCrossChartPhase.source_point

/-- info: 'SteklovLean.ConformalCrossChartPhase.phase_hasDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCrossChartPhase.phase_hasDerivWithinAt

/-- info: 'SteklovLean.ConformalCrossChartPhase.phase_hasDerivWithinAt_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCrossChartPhase.phase_hasDerivWithinAt_local
