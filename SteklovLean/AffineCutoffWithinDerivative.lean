module

public import SteklovLean.FullChartBoundaryPullbackApprox

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff Manifold
namespace SteklovLean.AffineCutoffWithinDerivative
open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)

/-- The actual within derivative of the localized scalar obeys the full
Leibniz rule after the centered half-plane coordinate change. Regularity of
its unlocalized factor is required only where the cutoff is supported. -/
theorem within (ψ f : E → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hf : ∀ y ∈ tsupport ψ ∩ range ((𝓡∂ 2).transContinuousLinearEquiv e),
      DifferentiableWithinAt ℝ f (range ((𝓡∂ 2).transContinuousLinearEquiv e)) y)
    (i : Fin 2) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    let q := (affine (coordinateFrame e) (-coordinateFrame e z)).symm
    withinPartial (fun y ↦ ψ (q y) * f (q y)) i x =
      ψ (q x) * fderivWithin ℝ f (range ((𝓡∂ 2).transContinuousLinearEquiv e)) (q x) (halfSpaceBasis e i) +
      fderiv ℝ ψ (q x) (halfSpaceBasis e i) * f (q x) := by
  intro q
  have hq : HasFDerivAt q (coordinateFrame e).symm.toContinuousLinearMap x := by
    have h := (coordinateFrame e).symm.hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (-coordinateFrame e z))
    simp only [ContinuousLinearMap.comp_id] at h
    convert h using 1 <;> try rfl
  have hb : (coordinateFrame e).symm (coordinateAxis i) = halfSpaceBasis e i := by
    rw [← coordinateFrame_basis e i, ContinuousLinearEquiv.symm_apply_apply]
  by_cases hs : q x ∈ tsupport ψ
  · have hmap : MapsTo q upperHalfPlane (range ((𝓡∂ 2).transContinuousLinearEquiv e)) :=
      fun y hy ↦ FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hy
    have hdf := (hf (q x) ⟨hs, hmap hx⟩).hasFDerivWithinAt.comp x (hq.hasFDerivWithinAt (s := upperHalfPlane))
      hmap
    have hdψ := ((hψ.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasFDerivWithinAt x (hq.hasFDerivWithinAt (s := upperHalfPlane))
    have hprod := (hdψ.mul hdf).fderivWithin (uniqueDiffOn_upper x hx)
    change fderivWithin ℝ (fun y ↦ ψ (q y) * f (q y)) upperHalfPlane x = _ at hprod
    simp only [withinPartial, hprod, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Function.comp_apply, hb]
    ring
  · have hzψ : ψ (q x) = 0 := image_eq_zero_of_notMem_tsupport hs
    have heψ := (notMem_tsupport_iff_eventuallyEq.mp hs).comp_tendsto q.continuous.continuousAt
    have he : (fun y ↦ ψ (q y) * f (q y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [heψ] with y hy
      change ψ (q y) = 0 at hy
      rw [hy, zero_mul]
    have hder := he.fderivWithin_eq_of_nhds (𝕜 := ℝ) (s := upperHalfPlane)
    simp only [withinPartial, hder, fderivWithin_const_apply, _root_.zero_apply,
      hzψ, fderiv_of_notMem_tsupport ℝ hs, zero_mul, add_zero]

end SteklovLean.AffineCutoffWithinDerivative

/-- info: 'SteklovLean.AffineCutoffWithinDerivative.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineCutoffWithinDerivative.within
