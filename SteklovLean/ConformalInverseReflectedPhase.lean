module

public import SteklovLean.ConformalReflectedLinearInverse

@[expose] public section

/-! Return original intrinsic geodesics to the actual continued region. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open SteklovLean.CovariantHessianTransition SteklovLean.InducedLeviChristoffelTransition
open scoped ContDiff Topology
namespace SteklovLean.ConformalInverseReflectedPhase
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

open ConformalReflectedLinearInverse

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

    {γ v : ℝ → E} {J : Set ℝ} {t : ℝ}
    (ht : inversePoint b z (γ t) ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r)
    (hγ : HasDerivWithinAt γ (v t) J t)
    (hv : HasDerivWithinAt v
      (-(RiemannianCoordinateMetricTensor.connection I c (γ t) (v t) (v t))) J t) :
    HasDerivWithinAt (fun s => (inversePoint b z (γ s), inverseLinear b (v s)))
      (inverseLinear b (v t),
        -(regionConnection U hU hne g centre (inversePoint b z (γ t))
          (inverseLinear b (v t)) (inverseLinear b (v t)))) J t := by
  have hc := ConformalReflectedConnection.connection_eq_source_on_old_rectangle
    I b c U hU hne g centre z A B C hmetric hSU hmap hA hB hC ht
      (inverseLinear b (v t)) (inverseLinear b (v t))
  rw [point_inverse, reflected_inverse] at hc
  have he := congrArg (inverseLinear b) hc
  rw [inverse_reflected] at he
  have hp := (inversePoint_hasFDerivAt b z (γ t)).comp_hasDerivWithinAt t hγ
  have hw := (inverseLinear b).hasFDerivAt.comp_hasDerivWithinAt t hv
  rw [map_neg, ← he] at hw
  exact hp.prodMk hw

end SteklovLean.ConformalInverseReflectedPhase

/-- info: 'SteklovLean.ConformalInverseReflectedPhase.phase_hasDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalInverseReflectedPhase.phase_hasDerivWithinAt
