module

public import SteklovLean.HigherCodimensionAdmissibleCoordinates
public import SteklovLean.RiemannianCoordinateLaplacian

@[expose] public section

/-!
# Intrinsic harmonicity of higher-codimension coordinate functions

The immersion calculation uses a chosen induced Levi--Civita connection,
whereas the literal conformal harmonic space uses Mathlib's intrinsic
Levi--Civita connection.  Their metric compatibility and zero torsion imply
that they agree on the differentiable gradient of every coordinate.  This
file makes that bridge for every ambient linear coordinate in `R^n`.

For a smooth minimal immersion whose conformal geometry carries the induced
metric, membership in the paper's admissible-direction space is therefore
equivalent to the end-growth coefficient condition alone.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionCoordinateIntrinsicHarmonic

open ConformalArticleAsymptoticExtraction
open ConformalGlobalAdmissibleSpace
open ConformalSmoothHarmonicSpace
open ConformalVariableOrderAsymptoticData
open ConformalVariableOrderPunctureAdmissibility
open FinitePunctureConformalHarmonicity
open HigherCodimensionAdmissibleCoordinates
open HigherCodimensionConformalCoordinateHarmonic
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionLeviCivita
open HigherCodimensionImmersionMinimalCoordinates
open HigherCodimensionImmersionPullbackMetric
open RiemannianCoordinateLaplacian

variable {n : ℕ} {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion n (M := M) I}

/-- Geometric minimality implies intrinsic harmonicity for every actual
ambient linear coordinate, with the explicit pullback metric. -/
theorem intrinsicLaplacianOf_linearCoordinate_eq_zero
    (hE : Module.finrank ℝ E = 2)
    (hminimal : IsMinimalImmersion F hE) (a : AmbientN n) (q : M) :
    intrinsicLaplacianOf I (pullbackContMDiffRiemannianMetric F)
      (linearCoordinate F a) q = 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have hgrad := (ContGrad.contMDiff_grad_of_contMDiff_two I
    (linearCoordinate_contMDiff_two F a) q).mdifferentiableAt one_ne_zero
  have hagree := inducedLeviConnection_agree_at F
    (RiemannianLeviCivita.connection (M := M) I)
    (RiemannianLeviCivita.connection_metric (M := M) I)
    (RiemannianLeviCivita.connection_torsion_eq_zero (M := M) I) hgrad
  have hzero := laplacian_linearCoordinate_eq_zero_of_minimal
    F hE hminimal a q
  unfold intrinsicLaplacianOf CovariantHessian.laplacian CovariantHessian.hessian
  rw [← hagree]
  simpa only [CovariantHessian.laplacian, CovariantHessian.hessian] using hzero

/-- A globally smooth immersion has globally smooth ambient linear
coordinates. -/
theorem linearCoordinate_contMDiff_top
    (hSmooth : ContMDiff I 𝓘(ℝ, AmbientN n) ∞ F.toFun) (a : AmbientN n) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (linearCoordinate F a) :=
  (ambientLinearFunctional a).contMDiff.comp hSmooth

section LiteralArticleSpace

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- For a smooth minimal immersion and the same induced metric, admissibility
of `ell_a` is exactly the paper's endwise coefficient/growth condition.  In
particular no extra harmonicity premise is hidden in the definition of `X`.
-/
theorem mem_admissibleDirections_iff_hasCoefficients
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hminimal : IsMinimalImmersion F (by simp))
    (hSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, AmbientN n) ∞ F.toFun)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (a : AmbientN n) :
    a ∈ AdmissibleDirections F order G ↔
      ∃ c : Coefficients J order,
        HasCoefficients order R (chartReadings p (linearCoordinate F a)) c := by
  rw [mem_admissibleDirections_iff,
    mem_paperHarmonicSpace_iff]
  constructor
  · rintro ⟨_, _, hc⟩
    exact hc
  · intro hc
    refine ⟨linearCoordinate_contMDiff_top hSmooth a, ?_, hc⟩
    intro q
    rw [hmetric]
    exact intrinsicLaplacianOf_linearCoordinate_eq_zero
      (F := F) (by simp) hminimal a q

end LiteralArticleSpace

end SteklovLean.HigherCodimensionCoordinateIntrinsicHarmonic

/-! Axiom audit. -/

/-- info: 'SteklovLean.HigherCodimensionCoordinateIntrinsicHarmonic.intrinsicLaplacianOf_linearCoordinate_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateIntrinsicHarmonic.intrinsicLaplacianOf_linearCoordinate_eq_zero

/-- info: 'SteklovLean.HigherCodimensionCoordinateIntrinsicHarmonic.mem_admissibleDirections_iff_hasCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateIntrinsicHarmonic.mem_admissibleDirections_iff_hasCoefficients
