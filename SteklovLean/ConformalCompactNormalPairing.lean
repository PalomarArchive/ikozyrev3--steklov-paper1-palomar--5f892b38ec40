module

public import SteklovLean.RiemannianSmoothHarmonicGreen
public import SteklovLean.ConformalBoundaryMeasure

@[expose] public section

/-! # Compact physical harmonic pairing in an explicitly identified model -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalCompactNormalPairing
open FullChartAffineWeakJet RiemannianCoordinateLaplacian ConformalSmoothNormalTrace
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SecondCountableTopology M] [Nonempty M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
  (e : Model2 ≃L[ℝ] Model2) (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
  [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ Model2 (fun q : M ↦ TangentSpace I q))

def metricOne : ContMDiffRiemannianMetric I 1 Model2 (fun q : M ↦ TangentSpace I q) :=
  { g with contMDiff := g.contMDiff.of_le (by simp) }

theorem compact_boundary : IsCompact (I.boundary M) :=
  (I.isClosed_boundary (n := ∞) (by simp)).isCompact

local notation "ν" => ConformalBoundaryMeasure.measureOf I e hI (metricOne I g) (compact_boundary I)

/-- Canonical physical boundary reciprocity for arbitrary smooth harmonic
scalars on a compact surface, with the exact supplied metric. -/
theorem reciprocity {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v)
    (hlu : ∀ q, intrinsicLaplacianOf I (metricOne I g) u q = 0)
    (hlv : ∀ q, intrinsicLaplacianOf I (metricOne I g) v q = 0) :
    (∫ q, normalDerivativeRaw I e g u q * v q ∂ν) =
      ∫ q, normalDerivativeRaw I e g v q * u q ∂ν := by
  subst I
  letI : RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ Model2
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e)
  rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C]
  exact RiemannianSmoothHarmonicGreen.reciprocity e C g _ hu hv hlu hlv
    (HasCompactSupport.of_compactSpace u) (HasCompactSupport.of_compactSpace v)

/-- Integrability of every harmonic boundary pairing with a smooth test. -/
theorem integrable_pair {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v)
    (hlu : ∀ q, intrinsicLaplacianOf I (metricOne I g) u q = 0) :
    Integrable (fun q ↦ normalDerivativeRaw I e g u q * v q) ν := by
  subst I
  letI : RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ Model2
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e)
  rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C]
  exact (RiemannianSmoothHarmonicGreen.harmonic_green e C g _ hu hlu hv
    (HasCompactSupport.of_compactSpace v)).2.1

/-- Positivity of the genuine compact normal pairing, derived from Green. -/
theorem nonneg {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hlu : ∀ q, intrinsicLaplacianOf I (metricOne I g) u q = 0) :
    0 ≤ ∫ q, normalDerivativeRaw I e g u q * u q ∂ν := by
  subst I
  letI : RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ Model2
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e)
  rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C]
  exact (RiemannianSmoothHarmonicGreen.energy e C g _ hu hlu
    (HasCompactSupport.of_compactSpace u)).2.2.2

end SteklovLean.ConformalCompactNormalPairing

/-- info: 'SteklovLean.ConformalCompactNormalPairing.reciprocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactNormalPairing.reciprocity

/-- info: 'SteklovLean.ConformalCompactNormalPairing.integrable_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactNormalPairing.integrable_pair

/-- info: 'SteklovLean.ConformalCompactNormalPairing.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactNormalPairing.nonneg
