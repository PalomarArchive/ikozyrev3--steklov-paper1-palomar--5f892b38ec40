module

public import SteklovLean.FullChartIntrinsicFiniteGreen
public import SteklovLean.FullChartIntrinsicMixedGreen
public import SteklovLean.RiemannianCoordinateLaplacian
public import SteklovLean.RiemannianZeroEnergyLocalConstancy
public import SteklovLean.MeasureFinite

@[expose] public section

/-!
# Finite Green identity for an explicitly supplied metric

The literal conformal harmonic space carries its metric as data, whereas the
chartwise Green API uses an installed Riemannian bundle.  This file installs
the supplied metric locally and rewrites the assembled Green identity into
the exact `intrinsicLaplacianOf` language of that harmonic space.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace SteklovLean.ExplicitMetricFiniteGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartIntrinsicFiniteGreen RiemannianCoordinateLaplacian
open FullChartAffineWeakJet

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The finite physical Green identity, expressed using the same explicit
metric Laplacian that occurs in `ConformalSmoothHarmonicSpace`. -/
theorem finite_green_zeroBoundary
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    {r : ℕ} (P : Fin r → Patch I C)
    {u f : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hfzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0)
    (hcover : ∀ p ∈ tsupport f, ∃ i, p ∈ (P i).region) :
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable
        (fun p ↦ inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p))
        (intrinsicMeasure e) ∧
      Integrable
        (fun p ↦ intrinsicLaplacianOf I g u p * f p)
        (intrinsicMeasure e) ∧
      (∫ p, inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p)
          ∂(intrinsicMeasure e)) =
        -∫ p, intrinsicLaplacianOf I g u p * f p
          ∂(intrinsicMeasure e) := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  simpa only [laplacianField_eq_intrinsicLaplacianOf I g hu] using
    FullChartIntrinsicFiniteGreen.finite_green_zeroBoundary
      e C P hu hf hfzero hcover

/-- If the explicit intrinsic Laplacian vanishes, the same finite assembly
forces the total squared-gradient energy to vanish. -/
theorem energy_eq_zero_of_harmonic
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    {r : ℕ} (P : Fin r → Patch I C)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (huzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → u p = 0)
    (hharm : ∀ p, intrinsicLaplacianOf I g u p = 0)
    (hcover : ∀ p ∈ tsupport u, ∃ i, p ∈ (P i).region) :
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable (fun p ↦ ‖ContGrad.grad I u p‖ ^ 2)
        (intrinsicMeasure e) ∧
      (∫ p, ‖ContGrad.grad I u p‖ ^ 2 ∂(intrinsicMeasure e)) = 0 := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨hint, -, hgreen⟩ :=
    finite_green_zeroBoundary e C g P hu (hu.of_le (by norm_num))
      huzero hcover
  have hint' : Integrable (fun p ↦ ‖ContGrad.grad I u p‖ ^ 2)
      (intrinsicMeasure e) := by
    simpa only [real_inner_self_eq_norm_sq] using hint
  refine ⟨hint', ?_⟩
  have hright : (∫ p, intrinsicLaplacianOf I g u p * u p
      ∂(intrinsicMeasure e)) = 0 := by
    simp only [hharm, zero_mul, integral_zero]
  rw [hright, neg_zero] at hgreen
  simpa only [real_inner_self_eq_norm_sq] using hgreen

/-- Compact zero-boundary uniqueness once the support is covered by the
finite chart family accepted by the current Green assembly.  The cover
hypothesis is deliberately visible: removing it by a mixed interior/boundary
localization is the remaining geometric assembly step. -/
theorem eq_zero_of_boundary_of_harmonic
    [CompactSpace M] [Nonempty M]
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    {r : ℕ} (P : Fin r → Patch I C)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hcomponents : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)
    (huzero : EqOn u 0
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    (hharm : ∀ p, intrinsicLaplacianOf I g u p = 0)
    (hcover : ∀ p ∈ tsupport u, ∃ i, p ∈ (P i).region) :
    u = 0 := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : Measure.IsOpenPosMeasure (intrinsicMeasure e) :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold
      (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  obtain ⟨hint, henergy⟩ :=
    energy_eq_zero_of_harmonic e C g P hu
      (fun p hp ↦ huzero hp) hharm hcover
  exact RiemannianZeroEnergyLocalConstancy.eq_zero_of_boundary_of_energy_eq_zero
    I (intrinsicMeasure e) (hu.of_le (by norm_num)) hcomponents huzero
      hint henergy

include C
/-- The explicit-metric Green identity without a prescribed chart cover.
The finite boundary/interior localization is constructed from the compact
support of the smooth Dirichlet test. -/
theorem global_green_zeroBoundary
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    (hboundary : IsCompact
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    {u f : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hfc : HasCompactSupport f)
    (hfzero : ∀ p,
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0) :
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable
        (fun p ↦ inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p))
        (intrinsicMeasure e) ∧
      Integrable
        (fun p ↦ intrinsicLaplacianOf I g u p * f p)
        (intrinsicMeasure e) ∧
      (∫ p, inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p)
          ∂(intrinsicMeasure e)) =
        -∫ p, intrinsicLaplacianOf I g u p * f p
          ∂(intrinsicMeasure e) := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  simpa only [laplacianField_eq_intrinsicLaplacianOf I g hu] using
    FullChartIntrinsicMixedGreen.mixed_green_zeroBoundary e C hboundary
      hu hf hfc hfzero

/-- A smooth compact harmonic Dirichlet function has zero total energy,
with no externally supplied finite cover. -/
theorem global_energy_eq_zero_of_harmonic
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    (hboundary : IsCompact
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (huc : HasCompactSupport u)
    (huzero : ∀ p,
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → u p = 0)
    (hharm : ∀ p, intrinsicLaplacianOf I g u p = 0) :
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable (fun p ↦ ‖ContGrad.grad I u p‖ ^ 2)
        (intrinsicMeasure e) ∧
      (∫ p, ‖ContGrad.grad I u p‖ ^ 2 ∂(intrinsicMeasure e)) = 0 := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨hint, -, hgreen⟩ :=
    global_green_zeroBoundary e C g hboundary (hu.of_le (by norm_num))
      hu huc huzero
  have hint' : Integrable (fun p ↦ ‖ContGrad.grad I u p‖ ^ 2)
      (intrinsicMeasure e) := by
    simpa only [real_inner_self_eq_norm_sq] using hint
  refine ⟨hint', ?_⟩
  have hright : (∫ p, intrinsicLaplacianOf I g u p * u p
      ∂(intrinsicMeasure e)) = 0 := by
    simp only [hharm, zero_mul, integral_zero]
  rw [hright, neg_zero] at hgreen
  simpa only [real_inner_self_eq_norm_sq] using hgreen

/-- The same energy conclusion only needs harmonicity at interior points.
The manifold boundary has zero Riemannian volume, so the bulk term in
Green's identity still vanishes almost everywhere. This is the form needed
for a compactification whose coordinate Laplacian is constructed on the
manifold interior. -/
theorem global_energy_eq_zero_of_interior_harmonic
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    (hboundary : IsCompact
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (huc : HasCompactSupport u)
    (huzero : ∀ p,
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → u p = 0)
    (hharm : ∀ p,
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsInteriorPoint p →
      intrinsicLaplacianOf I g u p = 0) :
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable (fun p ↦ ‖ContGrad.grad I u p‖ ^ 2)
        (intrinsicMeasure e) ∧
      (∫ p, ‖ContGrad.grad I u p‖ ^ 2 ∂(intrinsicMeasure e)) = 0 := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨hint, -, hgreen⟩ :=
    global_green_zeroBoundary e C g hboundary (hu.of_le (by norm_num))
      hu huc huzero
  have hint' : Integrable (fun p ↦ ‖ContGrad.grad I u p‖ ^ 2)
      (intrinsicMeasure e) := by
    simpa only [real_inner_self_eq_norm_sq] using hint
  refine ⟨hint', ?_⟩
  have hinterior : ∀ᵐ (p : M) ∂(intrinsicMeasure e),
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsInteriorPoint p := by
    simpa [intrinsicMeasure] using
      (BoundaryInteriorAtlas.ae_isInteriorPoint (M := M) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e) (fun _ ↦ 1))
  have hright : (∫ p, intrinsicLaplacianOf I g u p * u p
      ∂(intrinsicMeasure e)) = 0 := by
    calc
      (∫ p, intrinsicLaplacianOf I g u p * u p
          ∂(intrinsicMeasure e)) =
          ∫ _p : M, (0 : ℝ) ∂(intrinsicMeasure e) := by
            apply integral_congr_ae
            filter_upwards [hinterior] with p hp
            simp [hharm p hp]
      _ = 0 := integral_zero M ℝ
  rw [hright, neg_zero] at hgreen
  simpa only [real_inner_self_eq_norm_sq] using hgreen

/-- Smooth compact zero-boundary harmonic functions on the compact filled
surface vanish identically.  This is the cover-free uniqueness endpoint. -/
theorem global_eq_zero_of_boundary_of_harmonic
    [CompactSpace M] [Nonempty M]
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hcomponents : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)
    (huzero : EqOn u 0
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    (hharm : ∀ p, intrinsicLaplacianOf I g u p = 0) :
    u = 0 := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : Measure.IsOpenPosMeasure (intrinsicMeasure e) :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold
      (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  have hboundary : IsCompact
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :=
    (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary
      (n := ∞) (by simp)).isCompact
  obtain ⟨hint, henergy⟩ :=
    global_energy_eq_zero_of_harmonic e C g hboundary hu
      (HasCompactSupport.of_compactSpace u) (fun p hp ↦ huzero hp) hharm
  exact RiemannianZeroEnergyLocalConstancy.eq_zero_of_boundary_of_energy_eq_zero
    I (intrinsicMeasure e) (hu.of_le (by norm_num)) hcomponents huzero
      hint henergy

/-- Cover-free zero-boundary uniqueness when the supplied Laplacian is known
to vanish only on the manifold interior. -/
theorem global_eq_zero_of_boundary_of_interior_harmonic
    [CompactSpace M] [Nonempty M]
    (g : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hcomponents : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)
    (huzero : EqOn u 0
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    (hharm : ∀ p,
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsInteriorPoint p →
      intrinsicLaplacianOf I g u p = 0) :
    u = 0 := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : Measure.IsOpenPosMeasure (intrinsicMeasure e) :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold
      (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  have hboundary : IsCompact
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :=
    (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary
      (n := ∞) (by simp)).isCompact
  obtain ⟨hint, henergy⟩ :=
    global_energy_eq_zero_of_interior_harmonic e C g hboundary hu
      (HasCompactSupport.of_compactSpace u) (fun p hp ↦ huzero hp) hharm
  exact RiemannianZeroEnergyLocalConstancy.eq_zero_of_boundary_of_energy_eq_zero
    I (intrinsicMeasure e) (hu.of_le (by norm_num)) hcomponents huzero
      hint henergy

end SteklovLean.ExplicitMetricFiniteGreen

section AxiomCheck

/-- info: 'SteklovLean.ExplicitMetricFiniteGreen.finite_green_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitMetricFiniteGreen.finite_green_zeroBoundary

/-- info: 'SteklovLean.ExplicitMetricFiniteGreen.energy_eq_zero_of_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitMetricFiniteGreen.energy_eq_zero_of_harmonic

/-- info: 'SteklovLean.ExplicitMetricFiniteGreen.eq_zero_of_boundary_of_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitMetricFiniteGreen.eq_zero_of_boundary_of_harmonic

/-- info: 'SteklovLean.ExplicitMetricFiniteGreen.global_green_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitMetricFiniteGreen.global_green_zeroBoundary

/-- info: 'SteklovLean.ExplicitMetricFiniteGreen.global_energy_eq_zero_of_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitMetricFiniteGreen.global_energy_eq_zero_of_harmonic

/-- info: 'SteklovLean.ExplicitMetricFiniteGreen.global_energy_eq_zero_of_interior_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitMetricFiniteGreen.global_energy_eq_zero_of_interior_harmonic

/-- info: 'SteklovLean.ExplicitMetricFiniteGreen.global_eq_zero_of_boundary_of_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitMetricFiniteGreen.global_eq_zero_of_boundary_of_harmonic

/-- info: 'SteklovLean.ExplicitMetricFiniteGreen.global_eq_zero_of_boundary_of_interior_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExplicitMetricFiniteGreen.global_eq_zero_of_boundary_of_interior_harmonic

end AxiomCheck
