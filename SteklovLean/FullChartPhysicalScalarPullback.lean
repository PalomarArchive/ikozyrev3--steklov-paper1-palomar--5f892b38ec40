module

public import SteklovLean.FullChartCenteredAreaMeasure
public import SteklovLean.FullChartCoreDomain
public import SteklovLean.ChartDirectionalDerivative

@[expose] public section

/-! # Genuine C1 physical functions read in the centered boundary chart
The pullback uses the original inverse chart, and its derivatives within the
closed half-plane are the original manifold differential in the old chart axes.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartPhysicalScalarPullback
open FullChartCenteredAreaMeasure FullChartAffineWeakJet AffineHaarWeakTransport
open FullChartBoundaryPullbackApprox HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceWithinGreen ImmersionChartConormal ChartDirectionalDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "b" => halfSpaceBasis e

/-- The literal physical scalar through the original inverse centered chart. -/
def read (f : M → ℝ) (y : CoordinatePlane) : ℝ := f ((extChartAt I c).symm ((T).symm y))

private theorem hasFDerivAt_uncenter (y : CoordinatePlane) :
    HasFDerivAt ((T).symm : CoordinatePlane → E)
      (coordinateFrame e).symm.toContinuousLinearMap y := by
  change HasFDerivAt (fun x ↦ (coordinateFrame e).symm
    (x - (-coordinateFrame e z))) _ y
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
    (coordinateFrame e).symm.hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const (-coordinateFrame e z))

/-- Physical C1 regularity gives actual within regularity even at the boundary. -/
theorem contDiffWithinAt_read
    (hz : z ∈ frontier (range I)) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    {y : CoordinatePlane} (hy : y ∈ planeTarget e z c) :
    ContDiffWithinAt ℝ 1 (read e z c f) upperHalfPlane y := by
  have ht := inverse_mem_target e z c hy
  have hc := (hf.contMDiffAt).comp_contMDiffWithinAt ((T).symm y)
    (contMDiffWithinAt_extChartAt_symm_range (n := 1) c ht)
  have hT : ContDiff ℝ 1 ((T).symm : CoordinatePlane → E) := by
    change ContDiff ℝ 1 (fun x ↦ (coordinateFrame e).symm (x - (-coordinateFrame e z)))
    exact (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  exact hc.contDiffWithinAt.comp y hT.contDiffAt.contDiffWithinAt
    (fun v hv ↦ uncenter_mem_range e z hz hv)

/-- The derivative of this physical reading is exactly the original manifold
scalar differential applied to the old chart axis, including boundary points. -/
theorem withinPartial_read
    (hz : z ∈ frontier (range I)) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    {y : CoordinatePlane} (hy : y ∈ planeTarget e z c) (hyU : y ∈ upperHalfPlane)
    (i : Fin 2) :
    withinPartial (read e z c f) i y =
      D I b c i f ((extChartAt I c).symm ((T).symm y)) := by
  have ht := inverse_mem_target e z c hy
  have hp : (extChartAt I c).symm ((T).symm y) ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target ht
  have hd := ChartDerivComp.hasFDerivWithinAt_comp_chart I hp
    ((hf.mdifferentiable one_ne_zero) _)
  rw [(extChartAt I c).right_inv ht] at hd
  have hcomp := hd.comp y (hasFDerivAt_uncenter e z y).hasFDerivWithinAt
    (fun v hv ↦ uncenter_mem_range e z hz hv)
  change (fderivWithin ℝ ((f ∘ (extChartAt I c).symm) ∘ (T).symm)
    upperHalfPlane y) (coordinateAxis i) = _
  rw [hcomp.fderivWithin (uniqueDiffOn_upper y hyU)]
  have haxis : (coordinateFrame e).symm (coordinateAxis i) = b i := by
    apply (coordinateFrame e).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, coordinateFrame_basis]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, haxis]
  change mvfderiv I f _ (chartFrameFib I c _ (b i)) = _
  rw [chartFrameFib, chartFrame_eq_symmL I hp]
  rfl

end SteklovLean.FullChartPhysicalScalarPullback

/-- info: 'SteklovLean.FullChartPhysicalScalarPullback.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalScalarPullback.read

/-- info: 'SteklovLean.FullChartPhysicalScalarPullback.contDiffWithinAt_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalScalarPullback.contDiffWithinAt_read

/-- info: 'SteklovLean.FullChartPhysicalScalarPullback.withinPartial_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalScalarPullback.withinPartial_read
