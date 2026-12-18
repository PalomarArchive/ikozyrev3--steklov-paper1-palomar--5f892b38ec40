module

public import SteklovLean.ConformalCompactHarmonicReplacement
public import SteklovLean.ConformalSmoothBoundaryExtension

@[expose] public section

/-! # The smooth compact geometric Dirichlet problem

Boundary data are tested by their genuine one-dimensional chart readings.
The global smooth extension and Poisson correction are constructed, and
Green's identity supplies uniqueness. All conclusions concern literal
functions and the supplied intrinsic metric.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalCompactDirichlet

open ConformalSmoothBoundaryExtension ConformalSmoothHarmonicSpace
open ConformalCompactHarmonicReplacement RiemannianCoordinateLaplacian

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [T2Space X] [CompactSpace X]
  [Nonempty X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]

local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Unique smooth harmonic extension of boundary data smooth in the actual
boundary coordinates. No global smooth extension or PDE solver is an input. -/
theorem existsUnique_solution
    (metric : ContMDiffRiemannianMetric 𝓙 ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace 𝓙 p))
    (hcomponent : ∀ p : X, ∃ q ∈ connectedComponent p, q ∈ (𝓙).boundary X)
    (f : X → ℝ) (hf : IsSmoothBoundaryData e f) :
    let metricOne : ContMDiffRiemannianMetric 𝓙 1 (EuclideanSpace ℝ (Fin 2))
        (fun p : X ↦ TangentSpace 𝓙 p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    ∃! u : X → ℝ, u ∈ smoothHarmonicSubmodule 𝓙 metricOne ∧
      EqOn u f ((𝓙).boundary X) := by
  dsimp only
  obtain ⟨F, hF, hb⟩ := exists_smooth_extension e hf
  obtain ⟨u, hu, _huniq⟩ :=
    existsUnique_harmonic_with_same_boundary e metric hcomponent F hF
  refine ⟨u, ⟨hu.1, hu.2.trans hb⟩, ?_⟩
  intro v hv
  exact eq_of_boundary e _ hcomponent hv.1 hu.1 (hv.2.trans (hu.2.trans hb).symm)

/-- The constructed Dirichlet solution is bounded on the entire compact
surface, hence on every punctured restriction. -/
theorem exists_bounded_solution
    (metric : ContMDiffRiemannianMetric 𝓙 ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace 𝓙 p))
    (hcomponent : ∀ p : X, ∃ q ∈ connectedComponent p, q ∈ (𝓙).boundary X)
    (f : X → ℝ) (hf : IsSmoothBoundaryData e f) :
    let metricOne : ContMDiffRiemannianMetric 𝓙 1 (EuclideanSpace ℝ (Fin 2))
        (fun p : X ↦ TangentSpace 𝓙 p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    ∃ u : X → ℝ, ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ p, intrinsicLaplacianOf 𝓙 metricOne u p = 0) ∧
      EqOn u f ((𝓙).boundary X) ∧ ∃ C : ℝ, ∀ p, |u p| ≤ C := by
  dsimp only
  obtain ⟨u, hu, _huniq⟩ := existsUnique_solution e metric hcomponent f hf
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.1.1.continuous.continuousOn
  refine ⟨u, hu.1.1, hu.1.2, hu.2, C, ?_⟩
  intro p
  simpa only [Real.norm_eq_abs] using hC p (mem_univ _)

end SteklovLean.ConformalCompactDirichlet

/-- info: 'SteklovLean.ConformalCompactDirichlet.existsUnique_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactDirichlet.existsUnique_solution

/-- info: 'SteklovLean.ConformalCompactDirichlet.exists_bounded_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactDirichlet.exists_bounded_solution
