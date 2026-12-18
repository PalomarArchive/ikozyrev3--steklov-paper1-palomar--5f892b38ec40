module

public import SteklovLean.FullChartCoreFlux
public import SteklovLean.ImmersionWeakFluxTrace
public import SteklovLean.CompatibleWeakLaplacian

@[expose] public section

/-! # The old completed Laplacian in the actual boundary-chart core
The metric is the genuine pullback of the original immersion. The weak
divergence theorem identifies the old chart jet bulk with the old intrinsic
Hessian trace, and weighted almost-everywhere transport identifies that trace
with the unchanged completed Laplacian. The representative is supplied by
the proved completeness of the original compatible weak space.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.FullChartCoreLaplacian
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartCompactBoundaryCompatibility AffineHaarWeakTransport
open FullChartC1FluxCoefficients FullChartCoreDomain FullChartAffineCoreJet FullChartCoreFlux
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open CompatibleWeakFlux ImmersionPullbackMetric ImmersionChartFlux IntrinsicHessianTrace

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
local notation "J" => coordinateJet e μ C F rho δ hE hrho hpos
  P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint
local notation "a" => coefficient e C P F

/-- On the actual core, the old localized bulk is precisely the area-weighted
original intrinsic Hessian trace of the same weak representative. -/
theorem bulk_coe_core :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
      ∀ᵐ y ∂volume, y ∈ domain e C P → y ∈ openUpperHalfPlane →
        (∑ i, ∑ j, (a i j y * (J (u : X)).2.2 j i y +
          withinPartial (a i j) i y * (J (u : X)).2.1 j y)) =
          area F b c ((extChartAt I c).symm ((T).symm y)) *
            weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b u.1)
              ((extChartAt I c).symm ((T).symm y)) := by
  intro g instMetric instContinuous u
  filter_upwards [flux_coe_core e μ C F rho δ hE hrho hpos P u] with y hy hyD hyU
  exact (hy hyD hyU).2.trans
    (ImmersionWeakFluxTrace.sum_fluxDerivative_eq_area_trace I F b μ rho δ hE C c
      (inverse_mem_chartU e C P hyD hyU) u)

/-- One genuine representative of each completed element identifies all flux
rows and the entire bulk with the original completed Laplacian on the core.
The almost-everywhere transport uses the original weighted measure and the
actual affine Haar factor; neither is assumed to be volume preserving. -/
theorem completed_core :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let jet := J
    let lap := CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I)
    ∀ x : X, ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
      (u : X) = x ∧
      ∀ᵐ y ∂volume, y ∈ domain e C P → y ∈ openUpperHalfPlane →
        (∀ i, (∑ j, a i j y * (jet x).2.1 j y) =
          flux I μ b F rho δ hE C c u i ((T).symm y)) ∧
        (∑ i, ∑ j, (a i j y * (jet x).2.2 j i y +
          withinPartial (a i j) i y * (jet x).2.1 j y)) =
          area F b c ((extChartAt I c).symm ((T).symm y)) *
            ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
              lap x) : M → ℝ) ((extChartAt I c).symm ((T).symm y)) := by
  intro g instMetric instContinuous jet lap x
  obtain ⟨u, hu⟩ := CompatibleWeakLaplacian.exists_representative
    I μ b F rho δ hE hrho hpos (C.fullAtlas I) x
  refine ⟨u, hu, ?_⟩
  subst x
  have hflux := flux_coe_core e μ C F rho δ hE hrho hpos P u
  have hbulk := bulk_coe_core e μ C F rho δ hE hrho hpos P u
  have hlapRaw := CompatibleWeakLaplacian.completedLaplacianToW02_coe_ae
    I μ b F rho δ hE (C.fullAtlas I) u
  have hlap := BoundaryWeakScalarClasses.ae_chart_of_ae_weighted I μ b c hrho.measurable hpos
    (2 * (δ + 2)) hlapRaw
  have htransport := ae_inverse μ volume (coordinateFrame e) (-coordinateFrame e P.modelPoint) hlap
  filter_upwards [hflux, hbulk, htransport] with y hy hb hl hyD hyU
  refine ⟨(hy hyD hyU).1, (hb hyD hyU).trans ?_⟩
  exact congrArg (fun t : ℝ ↦ area F b c ((extChartAt I c).symm ((T).symm y)) * t)
    (hl (inverse_mem_chartU e C P hyD hyU).1).symm

end SteklovLean.FullChartCoreLaplacian

/-- info: 'SteklovLean.FullChartCoreLaplacian.bulk_coe_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreLaplacian.bulk_coe_core

/-- info: 'SteklovLean.FullChartCoreLaplacian.completed_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreLaplacian.completed_core
