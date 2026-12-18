module

public import SteklovLean.FixedHessianZeroTraceApprox

@[expose] public section
/-!
# Continuous zero-boundary representatives of local fixed-Hessian packets

This is the geometry-free boundary regularity bridge needed by the conformal
Poisson correction.  A local weak `W²,²` packet and its genuine zero first
trace are localized once more inside the trace-valid region.  The resulting
compact Green carrier has globally zero value trace; its tangential trace is
then zero by uniqueness of weak derivatives.  Odd reflection and the planar
`W²,² → C⁰` theorem produce a continuous representative which is literally
zero on the reflecting line and agrees locally almost everywhere with the
original scalar.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

namespace SteklovLean.FixedHessianZeroTraceContinuous

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceGreenMultiplier HalfSpaceDirichletOddExtension
open OddSmoothApproximation WholePlaneWeakW22Elliptic WeakDeriv

/-- A fixed-Hessian scalar with zero genuine first trace has, near the
specified boundary coordinate, a continuous representative which vanishes
pointwise on the boundary line.  The representative agrees almost everywhere
with the original scalar on an honest ambient neighborhood in the closed
upper half-plane. -/
theorem exists_local_continuous_zero_boundary
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z : CoordinatePlane} {s : ℝ}
    (hs : 0 < s) (hH2 : OriginalCenteredFixedHessian.OnBall v J z s)
    (htrace : OriginalRobinFixedH2Regularity.FirstTraceOn
      v (fun _ ↦ 0) z s) :
    ∃ (U : Set CoordinatePlane) (w : CoordinatePlane → ℝ),
      IsOpen U ∧ z ∈ U ∧ Continuous w ∧
      (∀ᵐ x ∂(volume : Measure CoordinatePlane),
        x ∈ U ∩ upperHalfPlane → w x = v x) ∧
      ∀ y, y 0 = 0 → w y = 0 := by
  obtain ⟨U, w, _g, _h, _base, hU, hzU, hw, _hwc, hlocal,
    _hgradient, _htrace, hboundary, _hsupport⟩ :=
    FixedHessianZeroTraceApprox.exists_local_continuous_zero_trace_approx hs hH2 htrace
  exact ⟨U, w, hU, hzU, hw, hlocal, hboundary⟩

end SteklovLean.FixedHessianZeroTraceContinuous

/-- info: 'SteklovLean.FixedHessianZeroTraceContinuous.exists_local_continuous_zero_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FixedHessianZeroTraceContinuous.exists_local_continuous_zero_boundary
