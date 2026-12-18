module

public import SteklovLean.FullChartBoundaryPullbackApprox
public import SteklovLean.FullChartFiniteBoundaryCover
public import SteklovLean.HalfSpaceWithinApprox

@[expose] public section

/-!
# Literal C² scalar localizations in the actual centered boundary chart

A constructed geometric patch localizes a global C² scalar to a compactly
supported function that is C² on the closed half-plane. Its actual boundary
reading is the literal physical restriction on the patch core.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartSmoothBoundaryScalar

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryParameter
open FullChartBoundaryTransition FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

private theorem smooth_uncenter : ContDiff ℝ ∞
    (affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)).symm := by
  change ContDiff ℝ ∞ (fun y ↦ (coordinateFrame e).symm (y - (-coordinateFrame e P.modelPoint)))
  exact (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)

/-- Literal cutoff times the scalar in the original physical chart. -/
def scalar (f : M → ℝ) (x : CoordinatePlane) : ℝ :=
  let y := (affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)).symm x
  P.cutoff y * f ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres P.chartIndex)).symm y)

/-- The patch support gives C² regularity within the actual closed half-plane.
No smooth extension of the manifold scalar across its boundary is used. -/
theorem contDiffOn_scalar {f : M → ℝ}
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 f) :
    ContDiffOn ℝ 2 (scalar e C P f) upperHalfPlane := by
  let T := affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
  have hT := smooth_uncenter e C P
  intro x hx
  have hr := FullChartBoundaryPullbackApprox.uncenter_mem_range e P.modelPoint
    P.modelPoint_mem_frontier hx
  by_cases hS : T.symm x ∈ tsupport P.cutoff
  · have htarget := P.buffer_subset_target (P.support_range ⟨hS, hr⟩)
    have hi := (hf.contMDiffAt).comp_contMDiffWithinAt (T.symm x)
      (contMDiffWithinAt_extChartAt_symm_range (n := 2) (C.centres P.chartIndex) htarget)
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

/-- A globally smooth scalar retains full one-sided smoothness after the
same physical chart localization. -/
theorem contDiffOn_scalar_smooth {f : M → ℝ}
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (scalar e C P f) upperHalfPlane := by
  let T := affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
  have hT := smooth_uncenter e C P
  intro x hx
  have hr := FullChartBoundaryPullbackApprox.uncenter_mem_range e P.modelPoint
    P.modelPoint_mem_frontier hx
  by_cases hS : T.symm x ∈ tsupport P.cutoff
  · have htarget := P.buffer_subset_target (P.support_range ⟨hS, hr⟩)
    have hi := hf.contMDiffAt.comp_contMDiffWithinAt (T.symm x)
      (contMDiffWithinAt_extChartAt_symm_range (n := ∞)
        (C.centres P.chartIndex) htarget)
    have hc := hi.contDiffWithinAt.comp x hT.contDiffAt.contDiffWithinAt
      (fun y hy ↦ FullChartBoundaryPullbackApprox.uncenter_mem_range e P.modelPoint
        P.modelPoint_mem_frontier hy)
    exact ((P.smooth_cutoff.comp hT).contDiffAt.contDiffWithinAt).mul hc
  · have he := (notMem_tsupport_iff_eventuallyEq.mp hS).comp_tendsto
      hT.continuous.continuousAt
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    change P.cutoff (T.symm y) = 0 at hy
    change P.cutoff (T.symm y) * _ = 0
    rw [hy, zero_mul]

/-- The local scalar is compactly supported, independently of f outside its chart. -/
theorem hasCompactSupport_scalar (f : M → ℝ) : HasCompactSupport (scalar e C P f) :=
  (P.compact_cutoff.comp_homeomorph
    (affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)).symm).mul_right

/-- The local scalar and its normal derivative are square integrable within
half-space as consequences of the geometric localization. -/
theorem memLp_scalar_and_normal {f : M → ℝ}
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 f) :
    MemLp (scalar e C P f) 2 (volume.restrict upperHalfPlane) ∧
      MemLp (withinPartial (scalar e C P f) 0) 2 (volume.restrict upperHalfPlane) :=
  ⟨memLp_restrict_of_continuousOn isClosed_upper (contDiffOn_scalar e C P hf).continuousOn
      (hasCompactSupport_scalar e C P f) 2,
    memLp_withinPartial ((contDiffOn_scalar e C P hf).of_le (by norm_num)) (hasCompactSupport_scalar e C P f) 0 2⟩

/-- Restricting the actual centered scalar to its boundary gives the literal
physical boundary curve and the original cutoff. -/
theorem scalar_boundary (f : M → ℝ) (t : ℝ) :
    scalar e C P f (boundaryPoint t) = P.cutoff (linePoint e P.modelPoint t) *
      f (physicalPoint e P.modelPoint (C.centres P.chartIndex) t) := by
  simp only [scalar, ← linePoint_eq_inverse_affine]
  rfl

/-- A localized scalar with zero physical boundary values vanishes on the
whole coordinate boundary line.  Outside the valid chart interval this is
forced by the patch cutoff. -/
theorem scalar_boundary_zero {f : M → ℝ}
    (hf : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0)
    (t : ℝ) : scalar e C P f (boundaryPoint t) = 0 := by
  rw [scalar_boundary]
  by_cases hc : P.cutoff (linePoint e P.modelPoint t) = 0
  · rw [hc, zero_mul]
  · have ht : t ∈ parameterDomain e P.modelPoint (C.centres P.chartIndex) :=
      P.buffer_subset_target
        (P.support_range ⟨subset_tsupport P.cutoff hc,
          linePoint_mem_range e P.modelPoint P.modelPoint_mem_frontier t⟩)
    rw [hf _ (physicalPoint_isBoundaryPoint e P.modelPoint
      (C.centres P.chartIndex) P.modelPoint_mem_frontier ht), mul_zero]

/-- On the physical patch core, the cutoff disappears and the original scalar
is recovered exactly at the same physical boundary point. -/
theorem scalar_on_core (f : M → ℝ) {p : M} (hp : p ∈ P.core)
    (hb : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p) :
    scalar e C P f (boundaryPoint (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p)) = f p := by
  have hs : p ∈ (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source := by
    simpa only [extChartAt_source] using P.core_subset_source hp
  rw [scalar_boundary, physicalPoint_boundaryCoordinate e _ _ P.modelPoint_mem_frontier hs hb]
  have he : linePoint e P.modelPoint (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p) =
      extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres P.chartIndex) p := by
    exact linePoint_tangential_coordinate e P.modelPoint _ P.modelPoint_mem_frontier
      (coordinates_mem_model_boundary e (C.centres P.chartIndex) hs hb)
  rw [he, (P.cutoff_one_on_core p hp).self_of_nhds]
  exact one_mul (f p)

end SteklovLean.FullChartSmoothBoundaryScalar

/-- info: 'SteklovLean.FullChartSmoothBoundaryScalar.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothBoundaryScalar.scalar

/-- info: 'SteklovLean.FullChartSmoothBoundaryScalar.contDiffOn_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothBoundaryScalar.contDiffOn_scalar

/-- info: 'SteklovLean.FullChartSmoothBoundaryScalar.contDiffOn_scalar_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothBoundaryScalar.contDiffOn_scalar_smooth

/-- info: 'SteklovLean.FullChartSmoothBoundaryScalar.hasCompactSupport_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothBoundaryScalar.hasCompactSupport_scalar

/-- info: 'SteklovLean.FullChartSmoothBoundaryScalar.memLp_scalar_and_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothBoundaryScalar.memLp_scalar_and_normal

/-- info: 'SteklovLean.FullChartSmoothBoundaryScalar.scalar_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothBoundaryScalar.scalar_boundary

/-- info: 'SteklovLean.FullChartSmoothBoundaryScalar.scalar_boundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothBoundaryScalar.scalar_boundary_zero

/-- info: 'SteklovLean.FullChartSmoothBoundaryScalar.scalar_on_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothBoundaryScalar.scalar_on_core
