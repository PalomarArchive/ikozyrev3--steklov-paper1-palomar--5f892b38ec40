module

public import SteklovLean.CompatibleConformalWeakEquation
public import SteklovLean.EuclideanWeakHarmonic

@[expose] public section

/-! # The original harmonic kernel in genuine Euclidean test coordinates

The actual constructed minimal conformal chart is followed by the proved
linear Euclidean identification, preserving the original scalar, weak covector,
local L2 data and harmonic identities with the actual target volume measure.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators ENNReal Matrix Laplacian
namespace SteklovLean.CompatibleEuclideanWeakHarmonic
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ImmersionChartFlux ClosableManifold CompatibleWeakFlux
open MinimalCoordinateChartFlux MinimalConjugateMetric LocalWeakDivergenceTransport
open LocalWeakChainRule CompatibleInteriorCanonicalReadings WeakDeriv
open EuclideanWeakHarmonic

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "o" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I) (c : M)

/-- The full original harmonic kernel has a Euclidean local L2 weak graph,
the gradient-test identity and the scalar identity with Mathlib's actual
Euclidean Laplacian. The chart is selected before the harmonic input. -/
theorem exists_local_euclidean_weak_harmonic (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ a : Fin 3, ∃ v : E → ℝ, ∃ e : OpenPartialHomeomorph E (ℝ × ℝ),
      z ∈ e.source ∧ e.source ⊆ chartU I c ∧
      (∀ w, e w = (chartRep I c (F.immersionCoordinate a) w, v w)) ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      (∀ w ∈ e.source,
        (e w).1 = F.immersionCoordinate a ((extChartAt I c).symm w) ∧
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) w) w ∧
        (∀ j : Fin 2, fderiv ℝ e w (b j) =
          (derivativeMatrix F b c a v w 0 j, derivativeMatrix F b c a v w 1 j)) ∧
        0 < (derivativeMatrix F b c a v w).det ∧
        (derivativeMatrix F b c a v w).det⁻¹ •
          (derivativeMatrix F b c a v w * fluxMatrix F b c ((extChartAt I c).symm w) *
            (derivativeMatrix F b c a v w).transpose) = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x = 0 →
        ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
          (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = x ∧
          let s := chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn
          let d := first I μ b F rho δ hE C c u
          let se : P → ℝ := (s ∘ e.symm) ∘ fromPair.symm
          let de : P → P → ℝ := fun w ↦ inverseFirst b e d (fromPair.symm w) ∘ fromPair.symm
          (∀ w : P, HasWeakLineDerivAtOnLocallyL2 volume se (de w) w (fromPair '' e.target)) ∧
          (∀ φ : P → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ fromPair '' e.target →
            Integrable (fun y ↦ ∑ i, de (o i) y * fderiv ℝ φ y (o i)) ∧
            (∫ y, ∑ i, de (o i) y * fderiv ℝ φ y (o i)) = 0) ∧
          ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ fromPair '' e.target →
            Integrable (fun y ↦ se y * (Δ φ) y) ∧ (∫ y, se y * (Δ φ) y) = 0 := by
  intro g instMetric instContinuous
  obtain ⟨a, v, e, hze, hsub, hread, hce, hci, hp, H⟩ :=
    CompatibleConformalWeakEquation.exists_local_weak_harmonic
      I μ b F rho δ hE C c hrho hpos hminimal hz
  refine ⟨a, v, e, hze, hsub, hread, hce, hci, hp, ?_⟩
  intro x hxzero
  obtain ⟨u, hu, hw, hh⟩ := H x hxzero
  exact ⟨u, hu, EuclideanWeakHarmonic.weak_graph_and_laplacian e.open_target hw hh⟩

end SteklovLean.CompatibleEuclideanWeakHarmonic

/-- info: 'SteklovLean.CompatibleEuclideanWeakHarmonic.exists_local_euclidean_weak_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleEuclideanWeakHarmonic.exists_local_euclidean_weak_harmonic
