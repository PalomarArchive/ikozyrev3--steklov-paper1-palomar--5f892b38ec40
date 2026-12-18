module

public import SteklovLean.FullChartPhysicalMeasureGreen
public import SteklovLean.CompatibleWeakRepresentativeGradient

@[expose] public section

/-! # One original weak representative for every local physical Green identity
Any representative of the same completed input gives the same physical energy.
The supported test and its old gradient vanish outside the old chart source,
so both volume integrals use the unrestricted original Riemannian measure.
Test support is still local; a global partition and end flux remain separate.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartCommonRepresentativeGreen
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartCompactBoundaryCompatibility AffineHaarWeakTransport
open ImmersionPullbackMetric FullChartGlobalBoundaryMeasure FullChartGlobalL2Traces

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "X" => Domain e μ C F rho δ hE
local notation "ν" => boundaryMeasure e C F hboundary
local notation "κ" => ENNReal.toReal (haarFactor μ volume (coordinateFrame e))

set_option maxHeartbeats 400000 in
/-- Every representative of the given old completed input works in every
boundary patch. All integrals and integrabilities use unrestricted physical
measures, with the original operators and exact Haar factor. -/
theorem representative_green :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (V N : X →L[ℝ] BoundaryL2 e C F hboundary),
      Reads e μ C F rho δ hE hrho hpos hboundary V N →
      ∀ (x : X) (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
        (u : X) = x →
        let rm := Pointwise.riemannianMeasure I μ b
        let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
          CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
        ∀ (P : Patch I C) (f : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) 1 f → tsupport f ⊆ P.core →
          Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
            (ContGrad.grad I f p)) rm ∧
          Integrable (fun p ↦ lap p * f p) rm ∧
          Integrable (fun p ↦ (N x : M → ℝ) p * f p) (ν) ∧
          (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) ∂rm) =
            κ * (∫ p, (N x : M → ℝ) p * f p ∂ν) - ∫ p, lap p * f p ∂rm := by
  intro g instMetric instContinuous V N hreads x u hu rm lap P f hf hfS
  obtain ⟨v, hv, H⟩ := FullChartPhysicalMeasureGreen.completed_green
    e μ C F rho δ hE hrho hpos hboundary V N hreads P x
  have hi := H f hf hfS
  have hg := CompatibleWeakRepresentativeGradient.gradient_eq_ae_of_coe_eq
    I μ b C F rho δ hE hrho.measurable hpos v u (hv.trans hu.symm)
  have he : (fun p ↦ (InvariantWeakW22T.raw I μ b v.1).gradient p (ContGrad.grad I f p)) =ᵐ[rm]
      (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p)) := by
    filter_upwards [hg] with p hp
    rw [hp]
  have hfs : tsupport f ⊆ (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source := by
    simpa only [extChartAt_source] using hfS.trans P.core_subset_source
  have hEz : ∀ p, p ∉ (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source →
      (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) = 0 := by
    intro p hp
    rw [ContGrad.grad_eq_zero_of_notMem_tsupport I (fun hs ↦ hp (hfs hs)), map_zero]
  have hLz : ∀ p, p ∉ (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source →
      lap p * f p = 0 := by
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (fun hs ↦ hp (hfs hs)), mul_zero]
  have hEi := hi.1.congr (ae_restrict_of_ae he)
  have hEint := (setIntegral_eq_integral_of_forall_compl_eq_zero hEz).symm.trans
    (integral_congr_ae (ae_restrict_of_ae he.symm))
  have hLint := setIntegral_eq_integral_of_forall_compl_eq_zero hLz (μ := rm)
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero hEi hEz,
    IntegrableOn.integrable_of_forall_notMem_eq_zero hi.2.1 hLz, hi.2.2.1, ?_⟩
  exact hEint.trans (hi.2.2.2.trans
    (congrArg (fun q : ℝ ↦ κ * (∫ p, (N x : M → ℝ) p * f p ∂ν) - q) hLint))

/-- Geometry supplies the old global traces, and one original compatible
representative is chosen for each completed input before all patches and tests. -/
theorem exists_operators_green :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ (V N : X →L[ℝ] BoundaryL2 e C F hboundary),
      Reads e μ C F rho δ hE hrho hpos hboundary V N ∧
      ∀ x : X,
        let rm := Pointwise.riemannianMeasure I μ b
        let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
          CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
        ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
          (u : X) = x ∧
          ∀ (P : Patch I C) (f : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) 1 f → tsupport f ⊆ P.core →
            Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
              (ContGrad.grad I f p)) rm ∧
            Integrable (fun p ↦ lap p * f p) rm ∧
            Integrable (fun p ↦ (N x : M → ℝ) p * f p) (ν) ∧
            (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) ∂rm) =
              κ * (∫ p, (N x : M → ℝ) p * f p ∂ν) - ∫ p, lap p * f p ∂rm := by
  intro g instMetric instContinuous
  obtain ⟨V, N, _, _, _, hreads⟩ := FullChartGlobalL2Traces.exists_global_operators
    e μ C F rho δ hE hrho hpos hboundary
  refine ⟨V, N, hreads, ?_⟩
  intro x rm lap
  obtain ⟨u, hu⟩ := CompatibleWeakLaplacian.exists_representative
    I μ b F rho δ hE hrho hpos (C.fullAtlas I) x
  exact ⟨u, hu, representative_green e μ C F rho δ hE hrho hpos hboundary V N hreads x u hu⟩

end SteklovLean.FullChartCommonRepresentativeGreen

/-- info: 'SteklovLean.FullChartCommonRepresentativeGreen.representative_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCommonRepresentativeGreen.representative_green

/-- info: 'SteklovLean.FullChartCommonRepresentativeGreen.exists_operators_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCommonRepresentativeGreen.exists_operators_green
