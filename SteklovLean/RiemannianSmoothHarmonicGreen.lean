module

public import SteklovLean.RiemannianSmoothGlobalGreen
public import SteklovLean.RiemannianCoordinateLaplacian

@[expose] public section

/-! # Physical Green, reciprocity and energy for smooth harmonic functions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianSmoothHarmonicGreen
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open RiemannianSmoothGreenBoundary RiemannianGlobalBoundaryMeasure
open FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartGlobalBoundaryMeasure (coreBoundary isCompact_coreBoundary coreBoundary_subset_source)

abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : Model2 ≃L[ℝ] Model2)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ Model2
    (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "g₁" => RiemannianSmoothPhysicalGreen.metricC1 e g
local notation "ν" => boundaryMeasure e C g₁ hb

open FullChartFinitePhysicalTests FullChartIntrinsicPhysicalTestGreen
local notation "rm" => FullChartIntrinsicFiniteGreen.intrinsicMeasure e

open FullChartBoundaryPartition FullChartCompactBoundaryInteriorPartition
open FullChartCompactBoundaryInteriorDecomposition

/-- A genuinely harmonic smooth scalar pairs its outward conormal with the
actual energy against every compactly supported smooth test. -/
theorem harmonic_green {u f : M → ℝ}
    (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ u)
    (hlap : ∀ p, RiemannianCoordinateLaplacian.intrinsicLaplacianOf 𝓙 g₁ u p = 0)
    (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 ∞ Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  Integrable (fun p ↦ inner ℝ (ContGrad.grad 𝓙 u p) (ContGrad.grad 𝓙 f p)) rm ∧
    Integrable (fun p ↦ normalReading e u p * f p) ν ∧
    (∫ p, normalReading e u p * f p ∂ν) =
      ∫ p, inner ℝ (ContGrad.grad 𝓙 u p) (ContGrad.grad 𝓙 f p) ∂rm := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 ∞ Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have h := RiemannianSmoothGlobalGreen.green e C g hb hu (hf.of_le (by norm_num)) hfc
  have hz (p : M) : RiemannianSmoothChartFlux.laplacianField 𝓙 u p = 0 :=
    (RiemannianCoordinateLaplacian.laplacianField_eq_intrinsicLaplacianOf
      𝓙 g₁ (hu.of_le (by simp)) p).trans (hlap p)
  exact ⟨h.1, h.2.2.1, by simpa only [hz, zero_mul, integral_zero, sub_zero] using h.2.2.2.symm⟩

/-- Reciprocity in the physical boundary measure, without any assumed
symmetry of a Dirichlet-to-Neumann operator. -/
theorem reciprocity {u v : M → ℝ}
    (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ v)
    (hlu : ∀ p, RiemannianCoordinateLaplacian.intrinsicLaplacianOf 𝓙 g₁ u p = 0)
    (hlv : ∀ p, RiemannianCoordinateLaplacian.intrinsicLaplacianOf 𝓙 g₁ v p = 0)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v) :
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 ∞ Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  (∫ p, normalReading e u p * v p ∂ν) = ∫ p, normalReading e v p * u p ∂ν := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 ∞ Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  rw [(harmonic_green e C g hb hu hlu hv hvc).2.2,
    (harmonic_green e C g hb hv hlv hu huc).2.2]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p ↦ real_inner_comm _ _)

/-- The true conormal quadratic pairing equals the Dirichlet energy and
is nonnegative. This applies to all smooth harmonic scalars on a compact surface. -/
theorem energy {u : M → ℝ}
    (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ u)
    (hlap : ∀ p, RiemannianCoordinateLaplacian.intrinsicLaplacianOf 𝓙 g₁ u p = 0)
    (huc : HasCompactSupport u) :
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 ∞ Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  Integrable (fun p ↦ ‖ContGrad.grad 𝓙 u p‖ ^ 2) rm ∧
    Integrable (fun p ↦ normalReading e u p * u p) ν ∧
    (∫ p, normalReading e u p * u p ∂ν) = (∫ p, ‖ContGrad.grad 𝓙 u p‖ ^ 2 ∂rm) ∧
    0 ≤ ∫ p, normalReading e u p * u p ∂ν := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 ∞ Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have h := harmonic_green e C g hb hu hlap hu huc
  have heq : (fun p ↦ inner ℝ (ContGrad.grad 𝓙 u p) (ContGrad.grad 𝓙 u p)) =
      (fun p ↦ ‖ContGrad.grad 𝓙 u p‖ ^ 2) := by
    funext p
    exact real_inner_self_eq_norm_sq _
  rw [heq] at h
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  rw [h.2.2]
  exact integral_nonneg (fun p ↦ sq_nonneg _)

end SteklovLean.RiemannianSmoothHarmonicGreen

/-- info: 'SteklovLean.RiemannianSmoothHarmonicGreen.harmonic_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothHarmonicGreen.harmonic_green

/-- info: 'SteklovLean.RiemannianSmoothHarmonicGreen.reciprocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothHarmonicGreen.reciprocity

/-- info: 'SteklovLean.RiemannianSmoothHarmonicGreen.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothHarmonicGreen.energy
