module

public import SteklovLean.FullChartAreaLengthGreen
public import SteklovLean.FullChartCorePhysicalTest
public import SteklovLean.ImmersionCovectorEnergy

@[expose] public section

/-! # Local weak Green for actual physical C1 test functions
The coordinate test is constructed from the physical function. Its energy
is the original covector acting on the already defined intrinsic gradient.
Area and length are the proved induced measures in the original chart.
Global partition and original end-flux identities remain separate obligations.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.FullChartPhysicalTestGreen
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartCompactBoundaryCompatibility AffineHaarWeakTransport
open FullChartCoreDomain FullChartBoundaryParameter HalfSpaceW22Extension
open HalfSpaceW22SeamClosure HalfSpaceWithinGreen CompatibleWeakFlux
open ImmersionPullbackMetric ImmersionChartFlux CompatibleInteriorCanonicalReadings
open FullChartCenteredAreaMeasure FullChartCoreAreaPair FullChartBoundaryBuffer
open FullChartBoundaryLengthMeasure FullChartCorePhysicalTest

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
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "c" => C.centres P.chartIndex
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
local notation "X" => Domain e μ C F rho δ hE
local notation "pt" => point e P.modelPoint c
local notation "A" => areaMeasure e P.modelPoint c F
local notation "S" => boundaryParameters e P.modelPoint P.buffer
local notation "nu" => conormalLine e μ C F rho δ hE hrho hpos P

/-- Exact physical derivative readings identify the old coordinate energy
with the original weak covector evaluated on the original Riesz gradient. -/
theorem energy_eq :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) (f : M → ℝ)
      (φ : CoordinatePlane → ℝ),
      (∀ y ∈ planeTarget e P.modelPoint c, ∀ i : Fin 2, withinPartial φ i y =
        ChartDirectionalDerivative.D I b c i f ((extChartAt I c).symm ((T).symm y))) →
      ∀ y ∈ planeTarget e P.modelPoint c,
        energyDensity e C P F (first I μ b F rho δ hE C c u) φ y =
          (InvariantWeakW22T.raw I μ b u.1).gradient (pt y) (ContGrad.grad I f (pt y)) := by
  intro g instMetric instContinuous u f φ hd y hy
  have ht := inverse_mem_target e P.modelPoint c hy
  have hp : (extChartAt I c).symm ((T).symm y) ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target ht
  have h := ImmersionCovectorEnergy.covector_grad_eq F b c _ hp
    ((InvariantWeakW22T.raw I μ b u.1).gradient ((extChartAt I c).symm ((T).symm y))) f
  rw [energyDensity, point_eq_inverse e P.modelPoint c hy]
  simp_rw [hd y hy]
  simpa only [first] using h.symm

/-- Every original weak input satisfies local Green against every physical
C1 function supported in the old core. All three actual pairings are integrable;
no coordinate test or derivative identity is required as an input. -/
theorem completed_green :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : X,
      let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
      ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
        (u : X) = x ∧
        ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 f → tsupport f ⊆ P.core →
          Integrable (fun y ↦ (InvariantWeakW22T.raw I μ b u.1).gradient (pt y)
            (ContGrad.grad I f (pt y))) A ∧
          Integrable (fun y ↦ lap (pt y) * f (pt y)) A ∧
          Integrable (fun t ↦ nu x t * f (physicalPoint e P.modelPoint c t))
            (lengthMeasure e P.modelPoint c F S) ∧
          (∫ y, (InvariantWeakW22T.raw I μ b u.1).gradient (pt y)
            (ContGrad.grad I f (pt y)) ∂A) =
            (∫ t, nu x t * f (physicalPoint e P.modelPoint c t)
              ∂lengthMeasure e P.modelPoint c F S) -
              ∫ y, lap (pt y) * f (pt y) ∂A := by
  intro g instMetric instContinuous x lap
  obtain ⟨u, hu, H⟩ := FullChartAreaLengthGreen.completed_green e μ C F rho δ hE hrho hpos P x
  refine ⟨u, hu, ?_⟩
  intro f hf hfS
  obtain ⟨φ, hφ, hφc, hφD, hφeq, hφd⟩ := exists_test e C P hf hfS
  have hi := H φ hφ hφc hφD
  have hD : ∀ᵐ y ∂A, y ∈ planeTarget e P.modelPoint c :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (measurableSet_planeTarget e P.modelPoint c))
  have henergy : energyDensity e C P F (first I μ b F rho δ hE C c u) φ =ᵐ[A]
      (fun y ↦ (InvariantWeakW22T.raw I μ b u.1).gradient (pt y) (ContGrad.grad I f (pt y))) := by
    filter_upwards [hD] with y hy
    exact energy_eq e μ C F rho δ hE P u f φ hφd y hy
  have hbulk : (fun y ↦ lap (pt y) * φ y) =ᵐ[A] (fun y ↦ lap (pt y) * f (pt y)) := by
    filter_upwards [hD] with y hy
    rw [hφeq hy, point_eq_inverse e P.modelPoint c hy]
    rfl
  have hS : MeasurableSet S := (isCompact_boundaryParameters e P.modelPoint P.compact_buffer).measurableSet
  have hSD := boundaryParameters_subset_domain e P.modelPoint c P.buffer_subset_target
  have hlen : ∀ᵐ t ∂lengthMeasure e P.modelPoint c F S, t ∈ S :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hS)
  have hboundary : (fun t ↦ nu x t * φ (boundaryPoint t)) =ᵐ[lengthMeasure e P.modelPoint c F S]
      (fun t ↦ nu x t * f (physicalPoint e P.modelPoint c t)) := by
    filter_upwards [hlen] with t ht
    have hy : boundaryPoint t ∈ planeTarget e P.modelPoint c := by
      refine ⟨linePoint e P.modelPoint t, hSD ht, ?_⟩
      rw [linePoint_eq_inverse_affine, Homeomorph.apply_symm_apply]
    rw [hφeq hy]
    simp only [FullChartPhysicalScalarPullback.read, physicalPoint, linePoint_eq_inverse_affine]
  refine ⟨hi.1.congr henergy, hi.2.1.congr hbulk, hi.2.2.1.congr hboundary, ?_⟩
  rw [← integral_congr_ae henergy, ← integral_congr_ae hbulk, ← integral_congr_ae hboundary]
  exact hi.2.2.2

end SteklovLean.FullChartPhysicalTestGreen

/-- info: 'SteklovLean.FullChartPhysicalTestGreen.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalTestGreen.energy_eq

/-- info: 'SteklovLean.FullChartPhysicalTestGreen.completed_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalTestGreen.completed_green
