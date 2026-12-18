module

public import SteklovLean.ConformalIntrinsicFermiPatch

@[expose] public section

/-! A single source-constructed witness retains the metric, flow, normal chart,
original Fermi map and inverse, and the exact original flow identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalBoundaryTimeLift
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalExtendedGeodesic
open ConformalPhysicalNormalCoordinates ConformalAngularMetric ConformalRegionMetricReading
open ConformalFermiMixedVariation ConformalNormalBilinearForm
open ConformalReflectedInitialNormal ConformalSmoothBoundaryInitialData FullChartBoundaryParameter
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

open ConformalIntrinsicFermiPatch ConformalBoundaryReparameterization
open CompactOneSidedCollar
local notation "∂M" => {p : M // ModelWithCorners.IsBoundaryPoint I p}

/-- Recover the exact angular parameter of a point on the physical seam. -/
theorem parameter_physicalPoint (z : E) (c : M) {θ : ℝ}
    (hθ : θ ∈ parameterDomain e z c) :
    parameter e z c (physicalPoint e z c θ) = θ := by
  unfold parameter
  rw [physicalPoint_coordinates e z c hθ]
  have h := congrArg (fun p : Plane => p.2)
    (ConformalReflectedLinearInverse.inverse_point b z (0,θ))
  simpa only [reflectedPoint,zero_smul,sub_zero,linePoint] using h

/-- Outside the coordinate domain use a fixed boundary point; locally only
the physical seam branch is used. -/
def boundaryCurve (z : E) (c : M) (hb : z ∈ frontier (range I)) (x : ∂M)
    (θ : ℝ) : ∂M := by
  classical
  exact if hθ : θ ∈ parameterDomain e z c then
    ⟨physicalPoint e z c θ,physicalPoint_isBoundaryPoint e z c hb hθ⟩ else x

theorem boundaryCurve_continuousAt_zero (z : E) (c : M)
    (hz : z ∈ (extChartAt I c).target) (hb : z ∈ frontier (range I)) (x : ∂M) :
    ContinuousAt (boundaryCurve e z c hb x) 0 := by
  classical
  have h0 := zero_mem_parameterDomain e z c hz
  have he : (fun θ => (boundaryCurve e z c hb x θ).1) =ᶠ[𝓝 0] physicalPoint e z c := by
    apply Filter.mem_of_superset ((isOpen_parameterDomain e z c hb).mem_nhds h0)
    intro θ hθ
    change (boundaryCurve e z c hb x θ).1 = physicalPoint e z c θ
    simp only [boundaryCurve,dif_pos hθ]
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  exact (smooth_physicalPoint e z c hb h0).continuousAt.congr_of_eventuallyEq he

def lift (z : E) (c : M) (hb : z ∈ frontier (range I)) (x : ∂M)
    (q : Plane) : ∂M × OldTime :=
  (boundaryCurve e z c hb x q.2,⟨min q.1 0,by change min q.1 0 ≤ 0; exact min_le_right _ _⟩)

theorem lift_continuousAt_zero (z : E) (c : M)
    (hz : z ∈ (extChartAt I c).target) (hb : z ∈ frontier (range I)) (x : ∂M) :
    ContinuousAt (lift e z c hb x) (0,0) := by
  have hc : ContinuousAt (fun q : Plane => boundaryCurve e z c hb x q.2) (0,0) :=
    ContinuousAt.comp (g := boundaryCurve e z c hb x) (f := Prod.snd)
      (x := ((0,0) : Plane)) (boundaryCurve_continuousAt_zero e z c hz hb x)
      continuous_snd.continuousAt
  have ht : Continuous (fun q : Plane => (⟨min q.1 0,
      by change min q.1 0 ≤ 0; exact min_le_right _ _⟩ : OldTime)) :=
    (continuous_fst.min continuous_const).subtype_mk _
  exact hc.prodMk ht.continuousAt

theorem lift_zero (z : E) (c : M)
    (hz : z ∈ (extChartAt I c).target) (hb : z ∈ frontier (range I)) (x : ∂M)
    (hx : (extChartAt I c).symm z = x.1) : lift e z c hb x (0,0) = (x,zeroTime) := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    simpa only [lift,boundaryCurve,dif_pos (zero_mem_parameterDomain e z c hz),
      physicalPoint,linePoint,zero_smul,add_zero] using hx
  · apply Subtype.ext
    simp [lift,zeroTime]

theorem patch_lift (z : E) (c : M) (hb : z ∈ frontier (range I)) (x : ∂M)
    (F : Plane → M) {q : Plane} (ht : q.1 ≤ 0) (hθ : q.2 ∈ parameterDomain e z c) :
    patch e z c F (lift e z c hb x q) = F q := by
  classical
  simp only [patch,lift,boundaryCurve,dif_pos hθ,min_eq_left ht,
    parameter_physicalPoint e z c hθ,Prod.eta]

end SteklovLean.ConformalBoundaryTimeLift

/-- info: 'SteklovLean.ConformalBoundaryTimeLift.parameter_physicalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryTimeLift.parameter_physicalPoint

/-- info: 'SteklovLean.ConformalBoundaryTimeLift.boundaryCurve_continuousAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryTimeLift.boundaryCurve_continuousAt_zero

/-- info: 'SteklovLean.ConformalBoundaryTimeLift.lift_continuousAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryTimeLift.lift_continuousAt_zero

/-- info: 'SteklovLean.ConformalBoundaryTimeLift.lift_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryTimeLift.lift_zero

/-- info: 'SteklovLean.ConformalBoundaryTimeLift.patch_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryTimeLift.patch_lift
