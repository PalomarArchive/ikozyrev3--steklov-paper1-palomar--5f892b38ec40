module

public import SteklovLean.CompatibleEuclideanWeakHarmonic
public import SteklovLean.EuclideanWeakHarmonic
public import SteklovLean.LocalWeakHarmonicAnalytic

@[expose] public section

/-! # Analytic local readings of the original completed harmonic kernel

The minimal immersion constructs the conformal chart before the harmonic input.
Its actual weak scalar has a local smooth harmonic and analytic representative,
with unique continuation on preconnected subsets of the reading neighborhood.
Boundary transfer and propagation between different chart neighborhoods remain separate.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators ENNReal Matrix Laplacian
namespace SteklovLean.CompatibleHarmonicLocalAnalytic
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

/-- The original completed harmonic kernel constructs analytic local readings
in genuine minimal conformal coordinates, with local unique continuation. -/
theorem exists_local_analytic (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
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
          let se : P → ℝ := (s ∘ e.symm) ∘ fromPair.symm
          ∀ y ∈ fromPair '' e.target,
            ∃ V : Set P, IsOpen V ∧ y ∈ V ∧ V ⊆ fromPair '' e.target ∧ ∃ r : P → ℝ,
              se =ᵐ[volume.restrict V] r ∧ ContDiffOn ℝ ∞ r V ∧
              InnerProductSpace.HarmonicOnNhd r V ∧ AnalyticOnNhd ℝ r V ∧
              ∀ S ⊆ V, IsPreconnected S → ∀ w ∈ S, r =ᶠ[𝓝 w] 0 → EqOn r 0 S := by
  intro g instMetric instContinuous
  obtain ⟨a, v, e, hze, hsub, hread, hce, hci, hp, H⟩ :=
    CompatibleEuclideanWeakHarmonic.exists_local_euclidean_weak_harmonic
      I μ b F rho δ hE C c hrho hpos hminimal hz
  refine ⟨a, v, e, hze, hsub, hread, hce, hci, hp, ?_⟩
  intro x hxzero
  obtain ⟨u, hu, hw, hh, _⟩ := H x hxzero
  refine ⟨u, hu, ?_⟩
  dsimp only
  intro y hy
  exact LocalWeakHarmonicAnalytic.exists_local_rep o
    (fromPair.toHomeomorph.isOpenMap _ e.open_target)
    (fun i ↦ hw (o i)) (fun φ hφ hφc hφU ↦ (hh φ hφ hφc hφU).2) hy

end SteklovLean.CompatibleHarmonicLocalAnalytic

/-- info: 'SteklovLean.CompatibleHarmonicLocalAnalytic.exists_local_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicLocalAnalytic.exists_local_analytic
