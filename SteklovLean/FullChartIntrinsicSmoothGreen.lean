module

public import SteklovLean.FullChartIntrinsicC1FluxCoefficients
public import SteklovLean.HalfSpaceC1FluxGreen
public import SteklovLean.HalfSpaceSmoothGreenWitness
public import SteklovLean.HalfSpaceWithinApprox
public import SteklovLean.FullChartSmoothBoundaryScalar

@[expose] public section

/-! # Smooth Green identity with intrinsic metric coefficients

This applies the established one-sided Gauss--Green theorem to the localized
coefficients of an arbitrary intrinsic C¹ metric.  No immersion occurs.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.FullChartIntrinsicSmoothGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open FullChartIntrinsicC1FluxCoefficients HalfSpaceSmoothGreenWitness
open HalfSpaceWithinApprox HalfSpaceBoundaryLimits
open FullChartSmoothBoundaryScalar

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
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

local notation "A" => coefficient e C P

/-- One-sided Green for a smooth compact scalar with the localized intrinsic
metric flux. -/
theorem green {ψ φ : CoordinatePlane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ) :
    (∫ x, ∑ i, ∑ j, A i j x * fderiv ℝ ψ x (coordinateAxis j) *
        withinPartial φ i x ∂(volume.restrict upperHalfPlane)) =
      -(∫ t, ∑ j, A 0 j (boundaryPoint t) *
        fderiv ℝ ψ (boundaryPoint t) (coordinateAxis j) * φ (boundaryPoint t)) -
      ∫ x, ∑ i, ∑ j,
        (A i j x *
            fderiv ℝ (fun y ↦ fderiv ℝ ψ y (coordinateAxis j)) x (coordinateAxis i) +
          withinPartial (A i j) i x * fderiv ℝ ψ x (coordinateAxis j)) * φ x
        ∂(volume.restrict upperHalfPlane) := by
  let G := smoothUpperGreenW22Data hψ hψc
  have H := HalfSpaceC1FluxGreen.flux_green G
    (contDiffOn_coefficient e C P) hφ hφc
  have htrace (j : Fin 2) (t : ℝ) :
      G.firstTrace j t = fderiv ℝ ψ (boundaryPoint t) (coordinateAxis j) := rfl
  simp_rw [htrace] at H
  exact H

/-- If the test vanishes on the physical boundary, the boundary term in the
intrinsic local Green identity is literally zero. -/
theorem green_zero_boundary {ψ φ : CoordinatePlane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ)
    (hφzero : ∀ t : ℝ, φ (boundaryPoint t) = 0) :
    (∫ x, ∑ i, ∑ j, A i j x * fderiv ℝ ψ x (coordinateAxis j) *
        withinPartial φ i x ∂(volume.restrict upperHalfPlane)) =
      -∫ x, ∑ i, ∑ j,
        (A i j x *
            fderiv ℝ (fun y ↦ fderiv ℝ ψ y (coordinateAxis j)) x (coordinateAxis i) +
          withinPartial (A i j) i x * fderiv ℝ ψ x (coordinateAxis j)) * φ x
        ∂(volume.restrict upperHalfPlane) := by
  rw [green e C P hψ hψc hφ hφc]
  simp only [hφzero, mul_zero, Finset.sum_const_zero, integral_zero, neg_zero,
    zero_sub]

/-- The same zero-boundary intrinsic Green identity needs only `C²`
regularity on the actual closed half-plane.  Its first and second slots are
the genuine within derivatives, so no extension of the scalar through the
physical boundary is chosen. -/
theorem greenWithin_zero_boundary {ψ φ : CoordinatePlane → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ upperHalfPlane) (hψc : HasCompactSupport ψ)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ)
    (hφzero : ∀ t : ℝ, φ (boundaryPoint t) = 0) :
    (∫ x, ∑ i, ∑ j, A i j x * withinPartial ψ j x *
        withinPartial φ i x ∂(volume.restrict upperHalfPlane)) =
      -∫ x, ∑ i, ∑ j,
        (A i j x * withinPartial (withinPartial ψ j) i x +
          withinPartial (A i j) i x * withinPartial ψ j x) * φ x
        ∂(volume.restrict upperHalfPlane) := by
  let G := HalfSpaceBoundaryLimits.toUpperGreenW22Data (interiorApprox hψ hψc)
  have H := HalfSpaceC1FluxGreen.flux_green G
    (contDiffOn_coefficient e C P) hφ hφc
  rw [H]
  have hboundary :
      (∫ t, ∑ j, A 0 j (boundaryPoint t) *
        G.firstTrace j t * φ (boundaryPoint t)) = 0 := by
    have hz : (fun t ↦ ∑ j, A 0 j (boundaryPoint t) *
        G.firstTrace j t * φ (boundaryPoint t)) = fun _ ↦ 0 := by
      funext t
      simp only [hφzero, mul_zero, Finset.sum_const_zero]
    rw [hz, integral_zero]
  rw [hboundary, neg_zero, zero_sub]

/-- One-sided intrinsic Green for genuine `C²`/`C¹` fields on the closed
half-plane, retaining the two weak first traces in the boundary term. -/
theorem greenWithin {ψ φ : CoordinatePlane → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ upperHalfPlane) (hψc : HasCompactSupport ψ)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ) :
    let G := HalfSpaceWithinApprox.interiorApprox hψ hψc
    (∫ x, ∑ i, ∑ j, A i j x * withinPartial ψ j x *
        withinPartial φ i x ∂(volume.restrict upperHalfPlane)) =
      -(∫ t, ∑ j, A 0 j (boundaryPoint t) *
        HalfSpaceBoundaryLimits.firstTrace G j t * φ (boundaryPoint t)) -
      ∫ x, ∑ i, ∑ j,
        (A i j x * withinPartial (withinPartial ψ j) i x +
          withinPartial (A i j) i x * withinPartial ψ j x) * φ x
        ∂(volume.restrict upperHalfPlane) := by
  dsimp only
  let G := HalfSpaceBoundaryLimits.toUpperGreenW22Data
    (HalfSpaceWithinApprox.interiorApprox hψ hψc)
  have H := HalfSpaceC1FluxGreen.flux_green G
    (contDiffOn_coefficient e C P) hφ hφc
  exact H

/-- Intrinsic Green in one physical boundary chart for two genuine manifold
scalars.  The test scalar has zero physical boundary values; localization by
the patch cutoff supplies all compact-support hypotheses automatically. -/
theorem green_localized_zeroBoundary {u v : M → ℝ}
    (hu : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 u)
    (hv : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 v)
    (hvzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → v p = 0) :
    (∫ x, ∑ i, ∑ j,
        A i j x * withinPartial (scalar e C P u) j x *
          withinPartial (scalar e C P v) i x
        ∂(volume.restrict upperHalfPlane)) =
      -∫ x, ∑ i, ∑ j,
        (A i j x * withinPartial (withinPartial (scalar e C P u) j) i x +
          withinPartial (A i j) i x * withinPartial (scalar e C P u) j x) *
            scalar e C P v x
        ∂(volume.restrict upperHalfPlane) := by
  exact greenWithin_zero_boundary e C P
    (contDiffOn_scalar e C P hu) (hasCompactSupport_scalar e C P u)
    ((contDiffOn_scalar e C P hv).of_le (by norm_num))
    (hasCompactSupport_scalar e C P v)
    (scalar_boundary_zero e C P hvzero)

/-- Intrinsic Green in one physical boundary chart for arbitrary genuine
manifold scalars.  Patch localization supplies compact support, while the
boundary term keeps the actual weak first traces of the localized solution. -/
theorem green_localized {u v : M → ℝ}
    (hu : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 u)
    (hv : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 v) :
    let ψ := scalar e C P u
    let φ := scalar e C P v
    let G := HalfSpaceWithinApprox.interiorApprox
      (contDiffOn_scalar e C P hu) (hasCompactSupport_scalar e C P u)
    (∫ x, ∑ i, ∑ j,
        A i j x * withinPartial ψ j x * withinPartial φ i x
        ∂(volume.restrict upperHalfPlane)) =
      -(∫ t, ∑ j, A 0 j (boundaryPoint t) *
        HalfSpaceBoundaryLimits.firstTrace G j t * φ (boundaryPoint t)) -
      ∫ x, ∑ i, ∑ j,
        (A i j x * withinPartial (withinPartial ψ j) i x +
          withinPartial (A i j) i x * withinPartial ψ j x) * φ x
        ∂(volume.restrict upperHalfPlane) := by
  dsimp only
  exact greenWithin e C P
    (contDiffOn_scalar e C P hu) (hasCompactSupport_scalar e C P u)
    ((contDiffOn_scalar e C P hv).of_le (by norm_num))
    (hasCompactSupport_scalar e C P v)

end SteklovLean.FullChartIntrinsicSmoothGreen

/-! Axiom audit. -/

/-- info: 'SteklovLean.FullChartIntrinsicSmoothGreen.green_zero_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicSmoothGreen.green_zero_boundary

/-- info: 'SteklovLean.FullChartIntrinsicSmoothGreen.greenWithin_zero_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicSmoothGreen.greenWithin_zero_boundary

/-- info: 'SteklovLean.FullChartIntrinsicSmoothGreen.greenWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicSmoothGreen.greenWithin

/-- info: 'SteklovLean.FullChartIntrinsicSmoothGreen.green_localized_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicSmoothGreen.green_localized_zeroBoundary

/-- info: 'SteklovLean.FullChartIntrinsicSmoothGreen.green_localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicSmoothGreen.green_localized
