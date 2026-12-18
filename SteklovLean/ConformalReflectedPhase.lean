module

public import SteklovLean.ConformalReflectedConnection

@[expose] public section

/-! Transport actual continued geodesics to original charts, including boundary times. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open SteklovLean.CovariantHessianTransition SteklovLean.InducedLeviChristoffelTransition
open scoped ContDiff Topology
namespace SteklovLean.ConformalReflectedPhase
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

theorem phase_hasDerivWithinAt (z : E) (A B C : Plane → ℝ)
    (hmetric : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
      letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
      ∀ q : U, g.inner q = tensor A B C q.1)
    {r : ℝ} (hSU : Ioc (-r) 0 ×ˢ Ioo (-r) r ⊆ U)
    (hmap : MapsTo (reflectedPoint b z) (Ioc (-r) 0 ×ˢ Ioo (-r) r)
      (extChartAt I c).target)
    (hA : EqOn A (entry I b c z 0 0) (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hB : EqOn B (fun p => -entry I b c z 0 1 p) (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hC : EqOn C (entry I b c z 1 1) (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    {γ v : ℝ → Plane} {J : Set ℝ} {t : ℝ}
    (ht : γ t ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r)
    (hγ : HasDerivWithinAt γ (v t) J t)
    (hv : HasDerivWithinAt v (-(regionConnection U hU hne g centre (γ t) (v t) (v t))) J t) :
    HasDerivWithinAt (fun s => (reflectedPoint b z (γ s), reflectedLinear b (v s)))
      (reflectedLinear b (v t),
        -(RiemannianCoordinateMetricTensor.connection I c (reflectedPoint b z (γ t))
          (reflectedLinear b (v t)) (reflectedLinear b (v t)))) J t := by
  have hp := (reflectedPoint_hasFDerivAt b z (γ t)).comp_hasDerivWithinAt t hγ
  have hw := (reflectedLinear b).hasFDerivAt.comp_hasDerivWithinAt t hv
  have hc := ConformalReflectedConnection.connection_eq_source_on_old_rectangle
    I b c U hU hne g centre z A B C hmetric hSU hmap hA hB hC ht (v t) (v t)
  simp only [map_neg, hc] at hw
  exact hp.prodMk hw

/-- Compose reflection with an actual original chart transition. -/
theorem phase_in_other_chart_hasDerivWithinAt (z : E) (A B C : Plane → ℝ)
    (hmetric : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
      letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
      ∀ q : U, g.inner q = tensor A B C q.1)
    {r : ℝ} (hSU : Ioc (-r) 0 ×ˢ Ioo (-r) r ⊆ U)
    (hmap : MapsTo (reflectedPoint b z) (Ioc (-r) 0 ×ˢ Ioo (-r) r)
      (extChartAt I c).target)
    (hA : EqOn A (entry I b c z 0 0) (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hB : EqOn B (fun p => -entry I b c z 0 1 p) (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hC : EqOn C (entry I b c z 1 1) (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    {γ v : ℝ → Plane} {J : Set ℝ} {t : ℝ}
    (ht : γ t ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r)
    (hγ : HasDerivWithinAt γ (v t) J t)
    (hv : HasDerivWithinAt v (-(regionConnection U hU hne g centre (γ t) (v t) (v t))) J t)
    (d : M)
    (hover : reflectedPoint b z (γ t) ∈ BoundaryChartTransitionJet.domain I d c)
    (hcurve : MapsTo (fun s => reflectedPoint b z (γ s)) J
      (BoundaryChartTransitionJet.domain I d c)) :
    HasDerivWithinAt
      (fun s => (BoundaryChartTransitionJet.transition I d c (reflectedPoint b z (γ s)),
        BoundaryChartTransitionJet.first I d c (reflectedPoint b z (γ s)) (reflectedLinear b (v s))))
      (BoundaryChartTransitionJet.first I d c (reflectedPoint b z (γ t)) (reflectedLinear b (v t)),
        -(chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
          d ((extChartAt I c).symm (reflectedPoint b z (γ t)))
          (BoundaryChartTransitionJet.first I d c (reflectedPoint b z (γ t)) (reflectedLinear b (v t)))
          (BoundaryChartTransitionJet.first I d c (reflectedPoint b z (γ t)) (reflectedLinear b (v t))))) J t := by
  have h := phase_hasDerivWithinAt I b c U hU hne g centre z A B C
    hmetric hSU hmap hA hB hC ht hγ hv
  exact RiemannianBoundaryChristoffelTransition.phase_transition_hasDerivWithinAt
    I b d c (v := fun s => reflectedLinear b (v s)) (t := t) hover hcurve
      ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h)
      ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h)

end SteklovLean.ConformalReflectedPhase

/-- info: 'SteklovLean.ConformalReflectedPhase.phase_hasDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedPhase.phase_hasDerivWithinAt

/-- info: 'SteklovLean.ConformalReflectedPhase.phase_in_other_chart_hasDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedPhase.phase_in_other_chart_hasDerivWithinAt
