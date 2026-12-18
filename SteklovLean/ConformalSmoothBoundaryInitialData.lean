module

public import SteklovLean.ConformalExtendedNormalMetric

@[expose] public section

/-! Smooth initial data on the actual physical boundary parameter line.
The inverse boundary chart is only differentiated within its model range. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalSmoothBoundaryInitialData
open ProductHalfPlaneC1Splice ConformalReflectedInitialNormal FullChartBoundaryParameter
open FullChartAffineWeakJet ConformalSourceMetricExtension ConformalPhysicalBoundaryRectangle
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



variable (z : E) (c : M)

/-- Smoothness at all valid seam parameters, including the boundary itself. -/
theorem smooth_physicalPoint
    (hz : z ∈ frontier (range I)) {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (physicalPoint e z c) t := by
  have hInv := contMDiffWithinAt_extChartAt_symm_range (n := ∞) c ht
  have hLine := (contDiff_linePoint e z).contMDiff
  exact hInv.comp t (hLine t)
    (show MapsTo (linePoint e z) univ (range I) from
      fun s _ => linePoint_mem_range e z hz s)

/-- The source unit normal, expressed in the coordinates of the extension. -/
def seamNormal (t : ℝ) : Plane := normal I b c (physicalPoint e z c t)

theorem smooth_seamNormal (hz : z ∈ frontier (range I)) :
    ContDiffOn ℝ ∞ (seamNormal e z c) (parameterDomain e z c) := by
  intro t ht
  have hn := smooth_normal I b c (physicalPoint e z c t)
    (physicalPoint_mem_source e z c ht)
  exact (hn.comp t (smooth_physicalPoint e z c hz ht)).contDiffAt.contDiffWithinAt

/-- Initial position and velocity for the genuine normal geodesics. -/
def initialPhase (t : ℝ) : Plane × Plane := ((0, t), seamNormal e z c t)

theorem smooth_initialPhase (hz : z ∈ frontier (range I)) :
    ContDiffOn ℝ ∞ (initialPhase e z c) (parameterDomain e z c) := by
  exact (contDiffOn_const.prodMk contDiffOn_id).prodMk (smooth_seamNormal e z c hz)

theorem seamNormal_fst_pos {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    0 < (seamNormal e z c t).1 :=
  normal_fst_pos I b c _ (physicalPoint_mem_source e z c ht)

theorem initialPhase_zero :
    initialPhase e z c 0 = ((0, 0), normal I b c ((extChartAt I c).symm z)) := by
  simp [initialPhase, seamNormal, physicalPoint, linePoint]

end SteklovLean.ConformalSmoothBoundaryInitialData

/-- info: 'SteklovLean.ConformalSmoothBoundaryInitialData.smooth_physicalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothBoundaryInitialData.smooth_physicalPoint

/-- info: 'SteklovLean.ConformalSmoothBoundaryInitialData.smooth_seamNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothBoundaryInitialData.smooth_seamNormal

/-- info: 'SteklovLean.ConformalSmoothBoundaryInitialData.smooth_initialPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothBoundaryInitialData.smooth_initialPhase

/-- info: 'SteklovLean.ConformalSmoothBoundaryInitialData.seamNormal_fst_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothBoundaryInitialData.seamNormal_fst_pos

/-- info: 'SteklovLean.ConformalSmoothBoundaryInitialData.initialPhase_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothBoundaryInitialData.initialPhase_zero
