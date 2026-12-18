module

public import SteklovLean.PlanarHalfSpaceUniqueContinuation
public import SteklovLean.ConformalBoundaryEllipticEquation

@[expose] public section

/-! # Local Cauchy uniqueness for actual intrinsic harmonic functions

The original smooth metric and zero physical Cauchy data construct the full
elliptic equation. The proved Carleman continuation then annihilates the
original harmonic scalar in a neighborhood of each boundary point.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalBoundaryLocalUniqueness
open PlanarFluxReflection (Plane)
open PlanarFluxOneSided (positive)
open HalfSpaceBoundaryPrimitive (fromPair normal_coordinate)
open ConformalSmoothNormalTrace ConformalSmoothHarmonicSpace
open FinitePunctureConformalHarmonicity
open ConformalPhysicalConormalDecomposition ConformalVariableOrderAsymptoticData

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Zero physical Dirichlet and conormal data imply a zero germ of the actual
intrinsic harmonic function at every boundary point, for an arbitrary smooth
Riemannian metric. This is local; global propagation remains separate. -/
theorem eventually_eq_zero_of_harmonic
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (u : smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
    (hzero : boundaryRestriction (𝓡∂ 2) u.1 = 0)
    (hnormal : normalDerivative g u.1 = 0)
    (c : M) (hc : c ∈ (𝓡∂ 2).boundary M) :
    (fun q ↦ u.1 q) =ᶠ[𝓝 c] 0 := by
  let e := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  let p : Plane := (fromPair e).symm (extChartAt (𝓡∂ 2) c c)
  have hp0 : p.1 = 0 := by
    rw [normal_coordinate]
    change (extChartAt (𝓡∂ 2) c c) 0 = 0
    change extChartAt (𝓡∂ 2) c c ∈ frontier (range (𝓡∂ 2)) at hc
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hc
    exact hc.symm
  obtain ⟨r, hr, w, A, hw, hA, hpos, _, heq, _, hread, hneg⟩ :=
    ConformalBoundaryEllipticEquation.exists_extended_equation_of_harmonic g u hzero hnormal c hc
  have hwzero : w =ᶠ[𝓝 p] 0 :=
    PlanarHalfSpaceUniqueContinuation.eventually_eq_zero Metric.isOpen_ball
      (Metric.mem_ball_self hr) hA hpos hw (fun x hx ↦ heq hx)
      (fun x _ hx ↦ hneg x (by simpa only [hp0] using hx))
  have hcoord : ContinuousAt (fun q : M ↦ (fromPair e).symm (extChartAt (𝓡∂ 2) c q)) c :=
    (fromPair e).symm.continuous.continuousAt.comp (continuousAt_extChartAt c)
  have hzeroNear := hcoord.tendsto.eventually hwzero
  have hballNear := hcoord.tendsto.eventually (Metric.ball_mem_nhds p hr)
  filter_upwards [hzeroNear, hballNear, extChartAt_source_mem_nhds (I := 𝓡∂ 2) c]
    with q hqzero hqball hqsource
  let z : Plane := (fromPair e).symm (extChartAt (𝓡∂ 2) c q)
  have hzpos : z ∈ positive := by
    change 0 ≤ z.1
    rw [normal_coordinate]
    change 0 ≤ (extChartAt (𝓡∂ 2) c q) 0
    have ht := extChartAt_target_subset_range (I := 𝓡∂ 2) c
      ((extChartAt (𝓡∂ 2) c).map_source hqsource)
    rw [range_modelWithCornersEuclideanHalfSpace] at ht
    exact ht
  have hsame := hread ⟨hzpos, hqball⟩
  have hinv : (extChartAt (𝓡∂ 2) c).symm (fromPair e z) = q := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (extChartAt (𝓡∂ 2) c).left_inv hqsource
  change w z = u.1 ((extChartAt (𝓡∂ 2) c).symm (fromPair e z)) at hsame
  rw [hinv] at hsame
  exact hsame.symm.trans hqzero

/-- Every zero relation among literal physical normal modes gives a zero germ
of the actual corrected harmonic combination, for every finite end/order data. -/
theorem eventually_eq_zero_of_normalModes_eq_zero
    {J : Type*} [Fintype J] {order : J → ℕ} {R : J → ℝ}
    {p : J → OpenPartialHomeomorph M ℂ}
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (D : ConformalGlobalCorrectedModes.Data order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)))
    (a : Coefficients J order) (ha : normalModes g D a = 0)
    (c : M) (hc : c ∈ (𝓡∂ 2).boundary M) : D.raw a =ᶠ[𝓝 c] 0 := by
  exact eventually_eq_zero_of_harmonic g ⟨D.raw a, D.raw_mem_smoothHarmonic a⟩
    (D.raw_trace a) (congrArg Subtype.val ha) c hc

end SteklovLean.ConformalBoundaryLocalUniqueness

/-- info: 'SteklovLean.ConformalBoundaryLocalUniqueness.eventually_eq_zero_of_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryLocalUniqueness.eventually_eq_zero_of_harmonic

/-- info: 'SteklovLean.ConformalBoundaryLocalUniqueness.eventually_eq_zero_of_normalModes_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryLocalUniqueness.eventually_eq_zero_of_normalModes_eq_zero
