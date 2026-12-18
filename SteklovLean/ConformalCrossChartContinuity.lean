module

public import SteklovLean.ConformalCrossChartPhase

@[expose] public section

/-! Relative continuity of the actual composite phase transformation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open SteklovLean.CovariantHessianTransition SteklovLean.InducedLeviChristoffelTransition
open scoped ContDiff Topology
namespace SteklovLean.ConformalCrossChartContinuity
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

open ConformalCrossChartPhase ConformalReflectedLinearInverse BoundaryChartTransitionJet

/-- Only continuity on the supplied old-side domain is used. -/
theorem phase_continuousOn {P : Type*} [TopologicalSpace P]
    (d : M) (z zd : E) {γ v : P → Plane} {S : Set P}
    (hγ : ContinuousOn γ S) (hv : ContinuousOn v S)
    (hmap : MapsTo (fun p => reflectedPoint b z (γ p)) S (domain I d c)) :
    ContinuousOn (fun p => (position I b c d z zd (γ p), velocity I b c d z (γ p) (v p))) S := by
  have hR := (reflectedPoint_smooth b z).continuous.comp_continuousOn hγ
  have hT : ContinuousOn (fun p => transition I d c (reflectedPoint b z (γ p))) S :=
    (contDiffOn_ext_coord_change (I := I) (n := ∞) d c).continuousOn.comp hR hmap
  have hi : Continuous (inversePoint b zd) :=
    (inverseLinear b).continuous.comp (continuous_id.sub continuous_const)
  have hp := hi.comp_continuousOn hT
  have hA := (first_smooth I d c).continuousOn.comp hR hmap
  have hL := (reflectedLinear b).continuous.comp_continuousOn hv
  have hw := (inverseLinear b).continuous.comp_continuousOn (hA.clm_apply hL)
  exact hp.prodMk hw

end SteklovLean.ConformalCrossChartContinuity

/-- info: 'SteklovLean.ConformalCrossChartContinuity.phase_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCrossChartContinuity.phase_continuousOn
