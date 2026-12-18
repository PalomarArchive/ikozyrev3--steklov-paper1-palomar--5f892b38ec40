module

public import SteklovLean.HigherCodimensionImmersionPullbackMetric
public import SteklovLean.FullChartBoundaryLength
public import SteklovLean.RiemannianBoundaryLength

@[expose] public section

/-! # Boundary length is the actual immersed speed in every codimension -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter Manifold Bundle Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.HigherCodimensionBoundaryLengthSpeed
open FullChartBoundaryParameter FullChartAffineWeakJet FullChartBoundaryTransition
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionInducedMetric
open ImmersionChartConormal

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (F : C2Immersion n (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
set_option quotPrecheck false in
local notation "𝓙" => (𝓡∂ 2).transContinuousLinearEquiv e

/-- The actual derivative of the boundary curve equals the ambient
differential applied to the genuine chart tangent axis. -/
theorem deriv_immersedCurve (hz : z ∈ frontier (range 𝓙))
    {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    deriv (fun s => F.toFun (physicalPoint e z c s)) t =
      ambientDifferential F (physicalPoint e z c t)
        (axis («I» := 𝓙) (halfSpaceBasis e) c 1 (physicalPoint e z c t)) := by
  have hF := (F.contMDiff_two.contMDiffAt (x := physicalPoint e z c t)).mdifferentiableAt
    (by decide)
  have hP := (contMDiffAt_physicalPoint e z c hz ht).mdifferentiableAt (by simp)
  calc
    _ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, AmbientN n) (F.toFun ∘ physicalPoint e z c) t 1 := by
      rw [mfderiv_eq_fderiv]
      rfl
    _ = ambientDifferential F (physicalPoint e z c t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓙 (physicalPoint e z c) t 1) :=
      DFunLike.congr_fun (mfderiv_comp t hF hP) 1
    _ = _ := congrArg (ambientDifferential F (physicalPoint e z c t))
      (FullChartBoundaryLength.mfderiv_physicalPoint_one e z c hz ht)

/-- The intrinsic length density for the exact pullback metric is the
norm of the actual immersed boundary derivative. No speed is an input. -/
theorem density_eq_norm_deriv (hz : z ∈ frontier (range 𝓙))
    {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    RiemannianBoundaryLength.density e (pullbackContMDiffRiemannianMetric F) z c t =
      ‖deriv (fun s => F.toFun (physicalPoint e z c s)) t‖ := by
  rw [deriv_immersedCurve e z c F hz ht]
  unfold RiemannianBoundaryLength.density RiemannianBoundaryLength.metricCoeff
  change Real.sqrt (pullbackInner F _ _ _) = _
  rw [pullbackInner_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

end SteklovLean.HigherCodimensionBoundaryLengthSpeed

/-- info: 'SteklovLean.HigherCodimensionBoundaryLengthSpeed.deriv_immersedCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionBoundaryLengthSpeed.deriv_immersedCurve

/-- info: 'SteklovLean.HigherCodimensionBoundaryLengthSpeed.density_eq_norm_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionBoundaryLengthSpeed.density_eq_norm_deriv
