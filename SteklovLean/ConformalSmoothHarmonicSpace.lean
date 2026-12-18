module

public import SteklovLean.ConformalGlobalAdmissibleSpace
public import SteklovLean.RiemannianCoordinateLaplacian

@[expose] public section

/-!
# The literal smooth harmonic space in the conformal paper

This module instantiates the algebraic global admissible carrier with the
actual intrinsic Laplacian of a supplied smooth Riemannian metric.  It also
uses literal restriction to the manifold boundary.  Consequently the two
resulting submodules have exactly the membership conditions used in the
paper's definition of `𝓗` and `K`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Manifold
open scoped ContDiff Manifold

namespace SteklovLean.ConformalSmoothHarmonicSpace

open ConformalGlobalAdmissibleSpace
open ConformalVariableOrderAsymptoticData
open ConformalVariableOrderPunctureAdmissibility
open RiemannianCoordinateLaplacian

variable {E H M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

theorem intrinsicLaplacianOf_zero
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p)) (x : M) :
    intrinsicLaplacianOf I g (0 : M → ℝ) x = 0 := by
  unfold intrinsicLaplacianOf
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  exact CovariantHessian.laplacian_zero I
    (RiemannianLeviCivita.connection (M := M) I) x

theorem intrinsicLaplacianOf_add
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h) (x : M) :
    intrinsicLaplacianOf I g (f + h) x =
      intrinsicLaplacianOf I g f x + intrinsicLaplacianOf I g h x := by
  unfold intrinsicLaplacianOf
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  exact CovariantHessian.laplacian_add I
    (RiemannianLeviCivita.connection (M := M) I)
    (ContGrad.hasDiffGrad_of_contMDiff_two I hf)
    (ContGrad.hasDiffGrad_of_contMDiff_two I hh) x

theorem intrinsicLaplacianOf_smul
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p)) (a : ℝ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (x : M) :
    intrinsicLaplacianOf I g (a • f) x =
      a * intrinsicLaplacianOf I g f x := by
  unfold intrinsicLaplacianOf
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  exact CovariantHessian.laplacian_smul I
    (RiemannianLeviCivita.connection (M := M) I) a
    (ContGrad.hasDiffGrad_of_contMDiff_two I hf) x

/-- Globally smooth scalar fields harmonic for the supplied intrinsic metric. -/
def smoothHarmonicSubmodule
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p)) : Submodule ℝ (M → ℝ) where
  carrier := {u | ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
    ∀ x, intrinsicLaplacianOf I g u x = 0}
  zero_mem' := ⟨contMDiff_const, intrinsicLaplacianOf_zero I g⟩
  add_mem' := by
    rintro f h ⟨hf, hflap⟩ ⟨hh, hhlap⟩
    refine ⟨hf.add hh, fun x ↦ ?_⟩
    rw [intrinsicLaplacianOf_add I g (hf.of_le (by simp))
      (hh.of_le (by simp)) x, hflap x, hhlap x, add_zero]
  smul_mem' := by
    rintro a f ⟨hf, hflap⟩
    refine ⟨contMDiff_const.mul hf, fun x ↦ ?_⟩
    rw [intrinsicLaplacianOf_smul I g a (hf.of_le (by simp)) x,
      hflap x, mul_zero]

@[simp] theorem mem_smoothHarmonicSubmodule_iff
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p)) (u : M → ℝ) :
    u ∈ smoothHarmonicSubmodule I g ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
        ∀ x, intrinsicLaplacianOf I g u x = 0 :=
  Iff.rfl

/-- Literal restriction of a scalar field to the physical manifold boundary. -/
def boundaryRestriction :
    (M → ℝ) →ₗ[ℝ] ((I.boundary M) → ℝ) where
  toFun u x := u x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem boundaryRestriction_apply (u : M → ℝ)
    (x : I.boundary M) : boundaryRestriction I u x = u x.1 :=
  rfl

theorem boundaryRestriction_eq_zero_iff (u : M → ℝ) :
    boundaryRestriction I u = 0 ↔ ∀ x ∈ I.boundary M, u x = 0 := by
  constructor
  · intro h x hx
    have hx' := congrFun h ⟨x, hx⟩
    exact hx'
  · intro h
    funext x
    exact h x.1 x.2

variable [Fintype J]

/-- The paper's literal admissible smooth harmonic space `𝓗`. -/
def paperHarmonicSpace (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (g : ContMDiffRiemannianMetric I 1 E
      (fun q : M ↦ TangentSpace I q)) : Submodule ℝ (M → ℝ) :=
  admissibleHarmonicSpace order R p (smoothHarmonicSubmodule I g)

/-- The paper's literal zero-boundary harmonic kernel `K`. -/
def paperZeroBoundaryKernel (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (g : ContMDiffRiemannianMetric I 1 E
      (fun q : M ↦ TangentSpace I q)) : Submodule ℝ (M → ℝ) :=
  zeroBoundaryKernel order R p (smoothHarmonicSubmodule I g)
    (boundaryRestriction I)

theorem mem_paperHarmonicSpace_iff
    (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (g : ContMDiffRiemannianMetric I 1 E
      (fun q : M ↦ TangentSpace I q)) (u : M → ℝ) :
    u ∈ paperHarmonicSpace I order R p g ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, intrinsicLaplacianOf I g u x = 0) ∧
      ∃ c : Coefficients J order,
        HasCoefficients order R (chartReadings p u) c := by
  simp [paperHarmonicSpace, mem_admissibleHarmonicSpace_iff,
    mem_smoothHarmonicSubmodule_iff, and_assoc]

theorem mem_paperZeroBoundaryKernel_iff
    (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (g : ContMDiffRiemannianMetric I 1 E
      (fun q : M ↦ TangentSpace I q)) (u : M → ℝ) :
    u ∈ paperZeroBoundaryKernel I order R p g ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, intrinsicLaplacianOf I g u x = 0) ∧
      (∃ c : Coefficients J order,
        HasCoefficients order R (chartReadings p u) c) ∧
      ∀ x ∈ I.boundary M, u x = 0 := by
  rw [paperZeroBoundaryKernel, mem_zeroBoundaryKernel_iff]
  rw [boundaryRestriction_eq_zero_iff]
  rw [mem_smoothHarmonicSubmodule_iff]
  tauto

end SteklovLean.ConformalSmoothHarmonicSpace

section AxiomCheck

open SteklovLean.ConformalSmoothHarmonicSpace

/-- info: 'SteklovLean.ConformalSmoothHarmonicSpace.smoothHarmonicSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothHarmonicSubmodule

/-- info: 'SteklovLean.ConformalSmoothHarmonicSpace.mem_paperZeroBoundaryKernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_paperZeroBoundaryKernel_iff

end AxiomCheck
