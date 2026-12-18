module

public import SteklovLean.FullChartPhysicalTestGreen
public import SteklovLean.FullChartPhysicalAreaIntegration
public import SteklovLean.FullChartPhysicalBoundaryPair

@[expose] public section

/-! # Local weak Green entirely in the original physical measures
The energy and Laplacian are integrated in the old Riemannian measure on M.
The boundary term uses the old global conormal and canonical boundary length.
The exact Haar multiplier is explicit. Test support is still confined to one
patch core; global partition and original end-flux limits remain to be proved.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartPhysicalMeasureGreen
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
/-- The physical Green identity for any of the old uniquely determined
global traces. Its only trace hypothesis is the already constructed reading
property, and every integrability statement is proved. -/
theorem completed_green :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (V N : X →L[ℝ] BoundaryL2 e C F hboundary),
      Reads e μ C F rho δ hE hrho hpos hboundary V N →
      ∀ (P : Patch I C) (x : X),
        let rm := (Pointwise.riemannianMeasure I μ b).restrict
          (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source
        let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
          CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
        ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
          (u : X) = x ∧
          ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 f → tsupport f ⊆ P.core →
            Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
              (ContGrad.grad I f p)) rm ∧
            Integrable (fun p ↦ lap p * f p) rm ∧
            Integrable (fun p ↦ (N x : M → ℝ) p * f p) (ν) ∧
            (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) ∂rm) =
              κ * (∫ p, (N x : M → ℝ) p * f p ∂ν) - ∫ p, lap p * f p ∂rm := by
  intro g instMetric instContinuous V N hreads P x rm lap
  obtain ⟨u, hu, H⟩ := FullChartPhysicalTestGreen.completed_green e μ C F rho δ hE hrho hpos P x
  refine ⟨u, hu, ?_⟩
  intro f hf hfS
  have hi := H f hf hfS
  have hb := FullChartPhysicalBoundaryPair.integral_pair_eq_buffer e C F hboundary P
    (N x) (conormalLine e μ C F rho δ hE hrho hpos P x) (hreads P x).2 hf.continuous hfS
  have hEi := (FullChartPhysicalAreaIntegration.integrable_riemannian_iff
    e P.modelPoint (C.centres P.chartIndex) F μ
      (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p))).mpr hi.1
  have hLi := (FullChartPhysicalAreaIntegration.integrable_riemannian_iff
    e P.modelPoint (C.centres P.chartIndex) F μ (fun p ↦ lap p * f p)).mpr hi.2.1
  have hEint := FullChartPhysicalAreaIntegration.integral_riemannian
    e P.modelPoint (C.centres P.chartIndex) F μ
      (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p))
  have hLint := FullChartPhysicalAreaIntegration.integral_riemannian
    e P.modelPoint (C.centres P.chartIndex) F μ (fun p ↦ lap p * f p)
  refine ⟨hEi, hLi, hb.1, ?_⟩
  exact hEint.trans ((congrArg (fun q : ℝ ↦ κ * q) hi.2.2.2).trans
    ((mul_sub _ _ _).trans (congrArg₂ (fun q r : ℝ ↦ q - r)
      (congrArg (fun q : ℝ ↦ κ * q) hb.2.symm) hLint.symm)))

/-- Geometry supplies one pair of the original global trace operators
before every patch, weak input and physical test. The final result assumes
neither trace readings nor Green identities as analytic input. -/
theorem exists_operators_green :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ (V N : X →L[ℝ] BoundaryL2 e C F hboundary),
      Reads e μ C F rho δ hE hrho hpos hboundary V N ∧
      ∀ (P : Patch I C) (x : X),
        let rm := (Pointwise.riemannianMeasure I μ b).restrict
          (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source
        let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
          CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
        ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
          (u : X) = x ∧
          ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 f → tsupport f ⊆ P.core →
            Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
              (ContGrad.grad I f p)) rm ∧
            Integrable (fun p ↦ lap p * f p) rm ∧
            Integrable (fun p ↦ (N x : M → ℝ) p * f p) (ν) ∧
            (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) ∂rm) =
              κ * (∫ p, (N x : M → ℝ) p * f p ∂ν) - ∫ p, lap p * f p ∂rm := by
  intro g instMetric instContinuous
  obtain ⟨V, N, _, _, _, hreads⟩ := FullChartGlobalL2Traces.exists_global_operators
    e μ C F rho δ hE hrho hpos hboundary
  exact ⟨V, N, hreads, completed_green e μ C F rho δ hE hrho hpos hboundary V N hreads⟩

end SteklovLean.FullChartPhysicalMeasureGreen

/-- info: 'SteklovLean.FullChartPhysicalMeasureGreen.completed_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalMeasureGreen.completed_green

/-- info: 'SteklovLean.FullChartPhysicalMeasureGreen.exists_operators_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalMeasureGreen.exists_operators_green
