module

public import SteklovLean.ConformalCompactDirichlet

@[expose] public section

/-! # Dirichlet constructors in an identified half-space model

These adapters keep the physical model explicit. They also allow boundary
data which are smooth only near the boundary, as happens after transporting
a scalar to a puncture filling.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalDirichletModelTransport

open ConformalSmoothBoundaryExtension FullChartBoundaryParameter
open FullChartBoundaryTransition RiemannianCoordinateLaplacian

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The identity change of half-space model is literally the original
model, including its source and target. -/
theorem trans_refl_eq :
    (𝓡∂ 2).transContinuousLinearEquiv (ContinuousLinearEquiv.refl ℝ Model2) =
      (𝓡∂ 2) := by
  apply ModelWithCorners.ext
  · funext x; rfl
  · funext x; rfl
  · rw [ModelWithCorners.source_eq, ModelWithCorners.source_eq]
  · rw [ModelWithCorners.target_eq, ModelWithCorners.target_eq,
      ModelWithCorners.transContinuousLinearEquiv_range]
    simp

/-- Transport the proved extension theorem, not an assumed extension,
along an equality of the chosen physical model. -/
theorem exists_smooth_extension
    (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
    (e : Model2 ≃L[ℝ] Model2)
    (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
    [IsManifold I ∞ X] [SigmaCompactSpace X]
    {f : X → ℝ} (hf : IsSmoothBoundaryData e f) :
    ∃ F : X → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ EqOn F f (I.boundary X) := by
  subst I
  exact ConformalSmoothBoundaryExtension.exists_smooth_extension e hf

/-- Read a globally smooth scalar as boundary data in the identified model. -/
theorem isSmoothBoundaryData_of_contMDiff
    (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
    (e : Model2 ≃L[ℝ] Model2)
    (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
    [IsManifold I ∞ X] {f : X → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : IsSmoothBoundaryData e f := by
  subst I
  exact ConformalSmoothBoundaryExtension.isSmoothBoundaryData_of_contMDiff e hf

/-- Smooth ambient germs at boundary points suffice for smoothness of the
actual one-dimensional boundary readings. -/
theorem isSmoothBoundaryData_of_boundary_germs
    (e : Model2 ≃L[ℝ] Model2)
    [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
    {f : X → ℝ}
    (hf : ∀ q ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary X,
      ContMDiffAt ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞ f q) :
    IsSmoothBoundaryData e f := by
  intro c hc t ht
  have hz := coordinates_mem_model_boundary e c (mem_chart_source _ c) hc
  have hb := physicalPoint_isBoundaryPoint e _ c hz ht
  exact ((hf _ hb).comp t (contMDiffAt_physicalPoint_smooth e _ c hz ht)).contDiffAt.contDiffWithinAt

/-- Compact uniqueness in the identified physical model. -/
theorem eq_of_boundary
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [CompactSpace X] [Nonempty X]
    (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
    (e : Model2 ≃L[ℝ] Model2)
    (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
    [IsManifold I ∞ X]
    (g : ContMDiffRiemannianMetric I 1 Model2 (fun p : X ↦ TangentSpace I p))
    (hcomponent : ∀ p : X, ∃ q ∈ connectedComponent p, q ∈ I.boundary X)
    {u v : X → ℝ}
    (hu : u ∈ ConformalSmoothHarmonicSpace.smoothHarmonicSubmodule I g)
    (hv : v ∈ ConformalSmoothHarmonicSpace.smoothHarmonicSubmodule I g)
    (hb : EqOn u v (I.boundary X)) : u = v := by
  subst I
  exact ConformalCompactHarmonicReplacement.eq_of_boundary e g hcomponent hu hv hb

/-- Construct the bounded harmonic solution from smooth boundary germs in
an explicitly identified model. Interior values of the data need not be
smooth, continuous, or harmonic. -/
theorem exists_bounded_solution_of_boundary_germs
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [CompactSpace X] [Nonempty X]
    (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
    (e : Model2 ≃L[ℝ] Model2)
    (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
    [IsManifold I ∞ X]
    (metric : ContMDiffRiemannianMetric I ∞ Model2 (fun p : X ↦ TangentSpace I p))
    (hcomponent : ∀ p : X, ∃ q ∈ connectedComponent p, q ∈ I.boundary X)
    (f : X → ℝ)
    (hf : ∀ q ∈ I.boundary X, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f q) :
    let metricOne : ContMDiffRiemannianMetric I 1 Model2 (fun p : X ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    ∃ u : X → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ p, intrinsicLaplacianOf I metricOne u p = 0) ∧
      EqOn u f (I.boundary X) ∧ ∃ C : ℝ, ∀ p, |u p| ≤ C := by
  subst I
  exact ConformalCompactDirichlet.exists_bounded_solution e metric hcomponent f
    (isSmoothBoundaryData_of_boundary_germs e hf)

end SteklovLean.ConformalDirichletModelTransport

/-- info: 'SteklovLean.ConformalDirichletModelTransport.exists_bounded_solution_of_boundary_germs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalDirichletModelTransport.exists_bounded_solution_of_boundary_germs
