module

public import SteklovLean.ConformalCrossChartInitialPhase
public import SteklovLean.ConformalSmoothBoundaryInitialData

@[expose] public section

/-! Boundary parameters for the same original point in two physical charts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalBoundaryReparameterization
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

theorem inversePoint_eq_coordinates (z y : E) :
    inversePoint b z y = reflectedCoordinates e z y := by
  calc
    inversePoint b z y = inversePoint b z (reflectedPoint b z (reflectedCoordinates e z y)) :=
      congrArg (inversePoint b z) (reflectedPoint_coordinates e z y).symm
    _ = _ := inverse_point b z _

theorem inversePoint_boundary (z y : E) (hz : z ∈ frontier (range I))
    (hy : y ∈ frontier (range I)) :
    inversePoint b z y = (0, (inversePoint b z y).2) := by
  rw [inversePoint_eq_coordinates]
  apply Prod.ext
  · change -(e.symm (y-z)) 0 = 0
    simp [map_sub, coordinate_zero_of_model_boundary e z hz,
      coordinate_zero_of_model_boundary e y hy, sub_self, neg_zero]
  · rfl

def parameter (z : E) (c : M) (p : M) : ℝ := (inversePoint b z (extChartAt I c p)).2

theorem parameter_center (c p : M) : parameter e (extChartAt I c p) c p = 0 := by
  simp [parameter, inversePoint]

theorem parameter_continuousAt (z : E) (c p : M)
    (hc : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) :
    ContinuousAt (parameter e z c) p := by
  have hc' : p ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hc
  exact ((inversePoint_hasFDerivAt b z (extChartAt I c p)).continuousAt.comp
    (continuousAt_extChartAt' hc')).snd

theorem change_continuousAt (z zd : E) (c d : M)
    (hz : z ∈ frontier (range I)) {t : ℝ} (ht : t ∈ parameterDomain e z c)
    (hd : physicalPoint e z c t ∈ (chartAt (EuclideanHalfSpace 2) d).source) :
    ContinuousAt (fun s => parameter e zd d (physicalPoint e z c s)) t :=
  (parameter_continuousAt e zd d _ hd).comp
    (smooth_physicalPoint e z c hz ht).continuousAt

/-- Every boundary point in the chart has the exact seam parameter recovered
from its inverse reflected coordinates. -/
theorem parameter_represents (z : E) (c p : M) (hz : z ∈ frontier (range I))
    (hc : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) (hb : (I).IsBoundaryPoint p) :
    parameter e z c p ∈ parameterDomain e z c ∧
      physicalPoint e z c (parameter e z c p) = p ∧
      inversePoint b z (extChartAt I c p) = (0, parameter e z c p) := by
  have hy := coordinates_mem_model_boundary e c hc hb
  have hi := inversePoint_boundary e z (extChartAt I c p) hz hy
  have hl : linePoint e z (parameter e z c p) = extChartAt I c p := by
    have h := point_inverse b z (extChartAt I c p)
    rw [hi] at h
    simpa only [reflectedPoint, zero_smul, sub_zero, linePoint, parameter] using h
  have hc' : p ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hc
  refine ⟨?_, ?_, hi⟩
  · change linePoint e z (parameter e z c p) ∈ (extChartAt I c).target
    rw [hl]
    exact (extChartAt I c).map_source hc'
  · change (extChartAt I c).symm (linePoint e z (parameter e z c p)) = p
    rw [hl, (extChartAt I c).left_inv hc']

/-- Initial phases match at the RECOVERED target boundary parameter. -/
theorem initial_phase_reparameterized (z zd : E) (c d : M)
    (hz : z ∈ frontier (range I)) (hzd : zd ∈ frontier (range I))
    {t : ℝ} (ht : t ∈ parameterDomain e z c)
    (hd : physicalPoint e z c t ∈ (chartAt (EuclideanHalfSpace 2) d).source) :
    let τ := parameter e zd d (physicalPoint e z c t)
    τ ∈ parameterDomain e zd d ∧
    (position I b c d z zd (0,t), velocity I b c d z (0,t) (seamNormal e z c t)) =
      initialPhase e zd d τ := by
  dsimp only
  have hc := physicalPoint_mem_source e z c ht
  have hb := physicalPoint_isBoundaryPoint e z c hz ht
  obtain ⟨hτ, hp, hi⟩ := parameter_represents e zd d (physicalPoint e z c t) hzd hd hb
  have hs : inversePoint b z (extChartAt I c (physicalPoint e z c t)) = (0,t) := by
    rw [physicalPoint_coordinates e z c ht]
    simpa only [reflectedPoint, zero_smul, sub_zero, linePoint] using inverse_point b z (0,t)
  have h := ConformalCrossChartInitialPhase.initial_phase e c d (physicalPoint e z c t) z zd hc hd hb
  rw [hs, hi] at h
  refine ⟨hτ, ?_⟩
  simpa only [initialPhase, seamNormal, hp] using h

end SteklovLean.ConformalBoundaryReparameterization

/-- info: 'SteklovLean.ConformalBoundaryReparameterization.inversePoint_eq_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryReparameterization.inversePoint_eq_coordinates

/-- info: 'SteklovLean.ConformalBoundaryReparameterization.inversePoint_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryReparameterization.inversePoint_boundary

/-- info: 'SteklovLean.ConformalBoundaryReparameterization.parameter_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryReparameterization.parameter_center

/-- info: 'SteklovLean.ConformalBoundaryReparameterization.parameter_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryReparameterization.parameter_continuousAt

/-- info: 'SteklovLean.ConformalBoundaryReparameterization.change_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryReparameterization.change_continuousAt

/-- info: 'SteklovLean.ConformalBoundaryReparameterization.parameter_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryReparameterization.parameter_represents

/-- info: 'SteklovLean.ConformalBoundaryReparameterization.initial_phase_reparameterized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryReparameterization.initial_phase_reparameterized
