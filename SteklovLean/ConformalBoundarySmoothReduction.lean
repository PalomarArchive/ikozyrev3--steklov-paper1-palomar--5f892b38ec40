module

public import SteklovLean.BoundaryConstantNeighborhood
public import SteklovLean.ConformalSmoothHarmonicSpace

@[expose] public section

/-!
# Reducing global conformal smoothness to boundary-point regularity

The corrected conformal modes are already smooth and harmonic on the physical
interior.  This module isolates the exact remaining boundary input.  Local
smoothness at every boundary point gives global manifold smoothness, and
continuity of the explicit-metric Laplacian then extends its interior
vanishing to the boundary by density.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalBoundarySmoothReduction

open BoundaryConstantNeighborhood
open ConformalSmoothHarmonicSpace
open RiemannianCoordinateLaplacian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smoothness on the manifold interior and smoothness at every boundary
point together give global manifold smoothness.  The boundary premise is
pointwise because this is the form naturally produced by a local half-space
regularity theorem. -/
theorem contMDiff_of_interior_of_boundary
    {n : ℕ∞} {f : M → ℝ}
    (hinterior : ContMDiffOn I 𝓘(ℝ, ℝ) n f (I.interior M))
    (hboundary : ∀ x ∈ I.boundary M, ContMDiffAt I 𝓘(ℝ, ℝ) n f x) :
    ContMDiff I 𝓘(ℝ, ℝ) n f := by
  intro x
  rcases I.isInteriorPoint_or_isBoundaryPoint x with hx | hx
  · exact (hinterior x hx).contMDiffAt
      ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds hx)
  · exact hboundary x hx

/-- The intrinsic Laplacian associated with an explicitly supplied `C¹`
Riemannian metric is continuous on every globally `C²` scalar. -/
theorem continuous_intrinsicLaplacianOf
    (g : ContMDiffRiemannianMetric I 1 E
      (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    Continuous (intrinsicLaplacianOf I g f) := by
  unfold intrinsicLaplacianOf
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  exact CovariantHessian.laplacian_continuous I
    (RiemannianLeviCivita.connection (M := M) I)
    (RiemannianLeviCivita.connection_contMDiff_zero (M := M) I)
    (ContGrad.contMDiff_grad_of_contMDiff_two I hf)

/-- For a globally `C²` scalar, vanishing of the explicit-metric Laplacian
on the manifold interior implies vanishing everywhere, including at boundary
points. -/
theorem intrinsicLaplacianOf_eq_zero_of_interior
    (g : ContMDiffRiemannianMetric I 1 E
      (fun x : M ↦ TangentSpace I x))
    (mu : Measure E) [mu.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hzero : ∀ x ∈ I.interior M, intrinsicLaplacianOf I g f x = 0) :
    ∀ x, intrinsicLaplacianOf I g f x = 0 := by
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hdense : Dense (I.interior M) := dense_interior (M := M) I mu b
  have hclosure : EqOn (intrinsicLaplacianOf I g f) (fun _ ↦ (0 : ℝ))
      (closure (I.interior M)) :=
    Set.EqOn.closure hzero (continuous_intrinsicLaplacianOf I g hf)
      continuous_const
  rw [hdense.closure_eq] at hclosure
  intro x
  exact hclosure (mem_univ x)

/-- Exact endpoint needed by the conformal corrected-mode assembly.  Once a
boundary regularity theorem supplies `ContMDiffAt ∞` at every physical
boundary point, the existing interior package already proves membership in
the literal smooth harmonic submodule. -/
theorem mem_smoothHarmonicSubmodule_of_interior_of_boundary
    (g : ContMDiffRiemannianMetric I 1 E
      (fun x : M ↦ TangentSpace I x))
    (mu : Measure E) [mu.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    {f : M → ℝ}
    (hinterior : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (I.interior M))
    (hboundary : ∀ x ∈ I.boundary M,
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x)
    (hzero : ∀ x ∈ I.interior M, intrinsicLaplacianOf I g f x = 0) :
    f ∈ smoothHarmonicSubmodule I g := by
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
    contMDiff_of_interior_of_boundary I hinterior hboundary
  refine ⟨hf, ?_⟩
  exact intrinsicLaplacianOf_eq_zero_of_interior I g mu b
    (hf.of_le (by simp)) hzero

end SteklovLean.ConformalBoundarySmoothReduction

section AxiomCheck

/-- info: 'SteklovLean.ConformalBoundarySmoothReduction.mem_smoothHarmonicSubmodule_of_interior_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundarySmoothReduction.mem_smoothHarmonicSubmodule_of_interior_of_boundary

end AxiomCheck
