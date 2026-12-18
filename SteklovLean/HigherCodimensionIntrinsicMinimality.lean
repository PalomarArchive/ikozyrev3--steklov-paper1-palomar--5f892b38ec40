module

public import SteklovLean.HigherCodimensionImmersionMinimalCoordinates
public import SteklovLean.RiemannianCoordinateLaplacian

@[expose] public section

/-! # Intrinsic harmonic coordinates characterize actual minimal immersions

Levi--Civita uniqueness identifies the canonical explicit-metric Laplacian
with the independently chosen induced connection. The actual mean-curvature
identity then proves the converse in every Euclidean ambient dimension.
-/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped Manifold ContDiff
namespace SteklovLean.HigherCodimensionIntrinsicMinimality
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionLeviCivita HigherCodimensionImmersionMinimalCoordinates
open HigherCodimensionMinimalCoordinateTrace RiemannianCoordinateLaplacian
variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- Canonical and induced Laplacians agree on every C² scalar, including at boundary points. -/
theorem intrinsicLaplacian_eq_induced (F : C2Immersion n (M := M) I)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M => TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    intrinsicLaplacianOf I g f p =
      CovariantHessian.laplacian I (inducedLeviConnection F) f p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M => TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M => TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  change CovariantHessian.laplacian I (RiemannianLeviCivita.connection I) f p = _
  unfold CovariantHessian.laplacian CovariantHessian.hessian
  rw [RiemannianLeviCivita.connection_agree_at I (inducedLeviConnection F)
    (inducedLeviConnection_metric F) (inducedLeviConnection_torsion_eq_zero F)
    ((ContGrad.contMDiff_grad_of_contMDiff_two I hf p).mdifferentiableAt one_ne_zero)]

/-- No minimality premise is needed: harmonicity of all actual coordinates forces H=0. -/
theorem pointwiseMinimalAt_iff_coordinates_harmonic
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2) (p : M) :
    PointwiseMinimalAt F hE p ↔ ∀ i : Fin n,
      intrinsicLaplacianOf I (pullbackContMDiffRiemannianMetric F)
        (C2Immersion.immersionCoordinate F i) p = 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M => TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  constructor
  · intro hm i
    rw [intrinsicLaplacian_eq_induced F (C2Immersion.immersionCoordinate_contMDiff_two F i)]
    exact coordinateLaplacian_eq_zero_of_pointwiseMinimalAt F hE i p hm
  · intro hh
    change pointwiseMeanCurvature F hE p = 0
    ext i
    have hi := hh i
    rw [intrinsicLaplacian_eq_induced F (C2Immersion.immersionCoordinate_contMDiff_two F i),
      coordinateLaplacian_eq_two_inner_pointwiseMeanCurvature F hE i p] at hi
    have hz : inner ℝ (ambientStandardVector i) (pointwiseMeanCurvature F hE p) = 0 :=
      (mul_eq_zero.mp hi).resolve_left (by norm_num)
    have he := ambientCoordinate_eq_inner_standardVector i (pointwiseMeanCurvature F hE p)
    simpa [ambientCoordinate] using he.trans hz

end SteklovLean.HigherCodimensionIntrinsicMinimality

/-- info: 'SteklovLean.HigherCodimensionIntrinsicMinimality.intrinsicLaplacian_eq_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionIntrinsicMinimality.intrinsicLaplacian_eq_induced

/-- info: 'SteklovLean.HigherCodimensionIntrinsicMinimality.pointwiseMinimalAt_iff_coordinates_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionIntrinsicMinimality.pointwiseMinimalAt_iff_coordinates_harmonic
