module

public import SteklovLean.CompatibleHarmonicCutoffH2
public import SteklovLean.HarmonicLocalC1

@[expose] public section

/-! # Local C1 representatives of the original completed harmonic kernel

The original representative and its weak covector are retained through both
coordinate changes. Every compact smooth cutoff has genuine L2 first and
Laplacian distribution readings and H3 membership derived from harmonicity.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators ENNReal Matrix Laplacian LineDeriv SchwartzMap
namespace SteklovLean.CompatibleHarmonicLocalC1
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ImmersionChartFlux ClosableManifold CompatibleWeakFlux
open MinimalCoordinateChartFlux MinimalConjugateMetric LocalWeakDivergenceTransport
open LocalWeakChainRule CompatibleInteriorCanonicalReadings WeakDeriv
open EuclideanWeakHarmonic CompactWeakSchwartz TemperedDistribution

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

abbrev LocalRepresentatives (z : E) : Prop :=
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
          (∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ fromPair '' e.target →
            Integrable (fun y ↦ se y * (Δ φ) y) ∧ (∫ y, se y * (Δ φ) y) = 0) ∧
          (∀ ψ : P → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ fromPair '' e.target →
            ∃ hf : MemLp (fun y ↦ ψ y * se y) 2 (volume : Measure P),
              ∃ hp : ∀ i, MemLp (LocalWeakSecondCutoff.first ψ se (de (o i)) (o i)) 2 volume,
                ∃ hq : MemLp (WeakHarmonicCutoff.source ψ se (fun i ↦ de (o i)) o) 2 volume,
                  (∀ i, ∂_{o i} (complexDistribution hf) = complexDistribution (hp i)) ∧
                  Δ (complexDistribution hf) = complexDistribution hq ∧
                  MemSobolev 2 2 (complexDistribution hf) ∧
                  MemSobolev 3 2 (complexDistribution hf) ∧
                  ∃ r : P → ℝ, ContDiff ℝ 1 r ∧ (fun y ↦ ψ y * se y) =ᵐ[volume] r) ∧
          ∀ y ∈ fromPair '' e.target,
            ∃ V : Set P, IsOpen V ∧ y ∈ V ∧ V ⊆ fromPair '' e.target ∧
              ∃ r : P → ℝ, ContDiff ℝ 1 r ∧ se =ᵐ[volume.restrict V] r

/-- The original full harmonic kernel admits compact localizations with the
actual weak first and Laplace distribution readings, H2/H3 gains and real
C1 representatives in the genuine Euclidean chart with scalar a.e. equality.
No Sobolev or distributional equation is assumed for the localized scalar. -/
theorem exists_local_representatives (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    LocalRepresentatives I μ b F rho δ hE C c z := by
  unfold LocalRepresentatives
  intro g instMetric instContinuous
  obtain ⟨a, v, e, hze, hsub, hread, hce, hci, hp, H⟩ :=
    CompatibleHarmonicCutoffH2.exists_local_cutoff_h2
      I μ b F rho δ hE C c hrho hpos hminimal hz
  refine ⟨a, v, e, hze, hsub, hread, hce, hci, hp, ?_⟩
  intro x hxzero
  obtain ⟨u, hu, hw, hg, hs, hcut⟩ := H x hxzero
  dsimp only at hw hg hs hcut ⊢
  refine ⟨u, hu, hw, hg, hs, ?_, ?_⟩
  · intro ψ hψ hψc hψU
    obtain ⟨hf, hfirst, hq, hd, hΔ, h2⟩ := hcut ψ hψ hψc hψU
    have h3 := HarmonicCutoffH3.cutoff_h3 o (fromPair.toHomeomorph.isOpenMap _ e.open_target)
      (fun i ↦ hw (o i)) (fun φ hφ hφc hφU ↦ (hg φ hφ hφc hφU).2) hψ hψc hψU hf
    refine ⟨hf, hfirst, hq, hd, hΔ, h2, h3, ?_⟩
    exact CompactSobolevC1Representative.exists_contDiff_ae
      finrank_euclideanSpace_fin hf h3
  · intro y hy
    exact HarmonicLocalC1.exists_local_rep o (fromPair.toHomeomorph.isOpenMap _ e.open_target)
      (fun i ↦ hw (o i)) (fun φ hφ hφc hφU ↦ (hg φ hφ hφc hφU).2) hy

end SteklovLean.CompatibleHarmonicLocalC1

/-- info: 'SteklovLean.CompatibleHarmonicLocalC1.exists_local_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicLocalC1.exists_local_representatives
