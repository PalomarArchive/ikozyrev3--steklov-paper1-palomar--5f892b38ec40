module

public import SteklovLean.FullChartSmoothBoundaryScalar
public import SteklovLean.RiemannianFluxDerivatives

@[expose] public section

/-! # Intrinsic metric flux coefficients in a centered physical boundary chart
The original geometric patch cutoff localizes the original area-weighted
inverse Gram matrix. C1 holds within the closed half-plane by the genuine
inverse chart and C¹ metric. The literal coefficient is recovered wherever
that same cutoff is one.
-/
noncomputable section
open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal
namespace SteklovLean.FullChartIntrinsicC1FluxCoefficients
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryParameter
open FullChartAffineWeakJet AffineHaarWeakTransport HalfSpaceW22Extension
open HalfSpaceW22SeamClosure HalfSpaceWithinGreen RiemannianChartFlux
open FullChartBoundaryTransition

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  [RiemannianBundle (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

/-- The old chart localization applied to the actual metric flux coefficient. -/
def coefficient (i j : Fin 2) : CoordinatePlane → ℝ :=
  FullChartSmoothBoundaryScalar.scalar e C P
    (fluxCoeff ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e)
      (C.centres P.chartIndex) i j)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The localized actual coefficient is C1 on the closed half-plane; no
extension of the metric across the boundary is assumed. -/
theorem contDiffOn_coefficient (i j : Fin 2) :
    ContDiffOn ℝ 1 (coefficient e C P i j) upperHalfPlane := by
  let T := affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
  have hT : ContDiff ℝ ∞ T.symm := by
    change ContDiff ℝ ∞ (fun y ↦ (coordinateFrame e).symm (y - (-coordinateFrame e P.modelPoint)))
    exact (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  intro x hx
  have hr := FullChartBoundaryPullbackApprox.uncenter_mem_range e P.modelPoint
    P.modelPoint_mem_frontier hx
  by_cases hS : T.symm x ∈ tsupport P.cutoff
  · have htarget := P.buffer_subset_target (P.support_range ⟨hS, hr⟩)
    have hp : (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres P.chartIndex)).symm
        (T.symm x) ∈ (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source := by
      simpa only [extChartAt_source] using
        (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres P.chartIndex)).map_target htarget
    have hi := (RiemannianFluxRegularity.contMDiffAt_fluxCoeff
      ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e)
      (C.centres P.chartIndex) _ hp i j).comp_contMDiffWithinAt (T.symm x)
        (contMDiffWithinAt_extChartAt_symm_range (n := 1) (C.centres P.chartIndex) htarget)
    have hc := hi.contDiffWithinAt.comp x (hT.of_le (by norm_num)).contDiffAt.contDiffWithinAt
      (fun y hy ↦ FullChartBoundaryPullbackApprox.uncenter_mem_range e P.modelPoint
        P.modelPoint_mem_frontier hy)
    exact (((P.smooth_cutoff.of_le (by norm_num)).comp (hT.of_le (by norm_num))).contDiffAt.contDiffWithinAt).mul hc
  · have he := (notMem_tsupport_iff_eventuallyEq.mp hS).comp_tendsto hT.continuous.continuousAt
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    change P.cutoff (T.symm y) = 0 at hy
    change P.cutoff (T.symm y) * _ = 0
    rw [hy, zero_mul]

/-- Compact support comes from the original geometric patch, not from the metric. -/
theorem hasCompactSupport_coefficient (i j : Fin 2) :
    HasCompactSupport (coefficient e C P i j) :=
  FullChartSmoothBoundaryScalar.hasCompactSupport_scalar e C P _

/-- On the boundary the coefficient uses the exact old physical parameter. -/
theorem coefficient_boundary (i j : Fin 2) (t : ℝ) :
    coefficient e C P i j (boundaryPoint t) = P.cutoff (linePoint e P.modelPoint t) *
      fluxCoeff ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e)
        (C.centres P.chartIndex) i j
        (physicalPoint e P.modelPoint (C.centres P.chartIndex) t) :=
  FullChartSmoothBoundaryScalar.scalar_boundary e C P _ t

/-- On the old patch core the localizing factor disappears exactly. -/
theorem coefficient_on_core (i j : Fin 2) {p : M} (hp : p ∈ P.core)
    (hb : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p) :
    coefficient e C P i j
      (boundaryPoint (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p)) =
      fluxCoeff ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e)
        (C.centres P.chartIndex) i j p :=
  FullChartSmoothBoundaryScalar.scalar_on_core e C P _ hp hb

end SteklovLean.FullChartIntrinsicC1FluxCoefficients

/-- info: 'SteklovLean.FullChartIntrinsicC1FluxCoefficients.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicC1FluxCoefficients.coefficient

/-- info: 'SteklovLean.FullChartIntrinsicC1FluxCoefficients.contDiffOn_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicC1FluxCoefficients.contDiffOn_coefficient

/-- info: 'SteklovLean.FullChartIntrinsicC1FluxCoefficients.hasCompactSupport_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicC1FluxCoefficients.hasCompactSupport_coefficient

/-- info: 'SteklovLean.FullChartIntrinsicC1FluxCoefficients.coefficient_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicC1FluxCoefficients.coefficient_boundary

/-- info: 'SteklovLean.FullChartIntrinsicC1FluxCoefficients.coefficient_on_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicC1FluxCoefficients.coefficient_on_core
