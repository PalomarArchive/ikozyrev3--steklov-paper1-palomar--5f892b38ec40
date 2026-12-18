module

public import SteklovLean.FullChartAffineCoreJet
public import SteklovLean.FullChartCoreDomain
public import SteklovLean.CompatibleWeakFlux
public import SteklovLean.FullChartCompactBoundaryCompatibility

@[expose] public section

/-! # Original weak metric flux on the unit domain of a boundary chart
The old transported jet is read through one actual compatible representative.
The original cutoff has germ one on this open domain, so all Leibniz
corrections disappear and the coefficient-weighted bulk is the genuine weak
flux divergence. No derivative identification is assumed.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.FullChartCoreFlux
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartCompactBoundaryCompatibility AffineHaarWeakTransport
open FullChartC1FluxCoefficients FullChartCoreDomain FullChartAffineCoreJet
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open CompatibleInteriorCanonicalReadings CompatibleWeakFlux

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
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

/-- All three old jet readings agree with the original canonical weak readings
on the physical interior of the unit domain. -/
theorem coordinateJet_coe_core
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) (i j : Fin 2) :
    ∀ᵐ y ∂volume, y ∈ domain e C P → y ∈ openUpperHalfPlane →
      (J (u : X)).1 y = (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I c).symm ((T).symm y)) ∧
      (J (u : X)).2.1 i y = first I μ b F rho δ hE C c u i ((T).symm y) ∧
      (J (u : X)).2.2 i j y = second I μ b F rho δ hE C c u i j ((T).symm y) := by
  have H := transportedJet_coe_on_one I μ b C F rho δ hE hrho hpos P.chartIndex
    P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
    volume (coordinateFrame e) (-coordinateFrame e P.modelPoint) u i j
  filter_upwards [H] with y hy hyD hyU
  exact hy (inverse_mem_chartU e C P hyD hyU)
    (inverse_mem_buffer e C P hyD (show y ∈ upperHalfPlane from (show 0 < y 0 from hyU).le))
    ((mem_domain_iff e C P).mp hyD)

/-- The entire old metric flux row and bulk divergence are the original
canonical ones, for a single representative and almost every core point. -/
theorem flux_coe_core
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    ∀ᵐ y ∂volume, y ∈ domain e C P → y ∈ openUpperHalfPlane →
      (∀ i, (∑ j, a i j y * (J (u : X)).2.1 j y) =
        flux I μ b F rho δ hE C c u i ((T).symm y)) ∧
      (∑ i, ∑ j, (a i j y * (J (u : X)).2.2 j i y +
        withinPartial (a i j) i y * (J (u : X)).2.1 j y)) =
        ∑ i, fluxDerivative I μ b F rho δ hE C c u i ((T).symm y) := by
  have H : ∀ᵐ y ∂volume, ∀ i j : Fin 2, y ∈ domain e C P → y ∈ openUpperHalfPlane →
      (J (u : X)).1 y = (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I c).symm ((T).symm y)) ∧
      (J (u : X)).2.1 i y = first I μ b F rho δ hE C c u i ((T).symm y) ∧
      (J (u : X)).2.2 i j y = second I μ b F rho δ hE C c u i j ((T).symm y) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      coordinateJet_coe_core e μ C F rho δ hE hrho hpos P u i j
  filter_upwards [H] with y hy hyD hyU
  constructor
  · intro i
    unfold flux
    apply Finset.sum_congr rfl
    intro j _
    rw [coefficient_eq e C P F hyD, (hy j i hyD hyU).2.1]
  · unfold fluxDerivative
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [coefficient_eq e C P F hyD, withinPartial_coefficient e C P F hyD hyU,
      (hy j i hyD hyU).2.1, (hy j i hyD hyU).2.2]
    ring

end SteklovLean.FullChartCoreFlux

/-- info: 'SteklovLean.FullChartCoreFlux.coordinateJet_coe_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreFlux.coordinateJet_coe_core

/-- info: 'SteklovLean.FullChartCoreFlux.flux_coe_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreFlux.flux_coe_core
