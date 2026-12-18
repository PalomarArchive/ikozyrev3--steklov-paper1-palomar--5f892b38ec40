module

public import SteklovLean.FullChartC1FluxCoefficients
public import SteklovLean.HalfSpaceC1FluxGreen
public import SteklovLean.FullChartNormalFlux

@[expose] public section

/-! # C1 metric flux Green for every original completed boundary-chart jet
The old geometric chart constructs the weak jet and both boundary traces.
The coefficient is the actual area-weighted inverse metric with the original
patch cutoff. The resulting normal row is the old physical normal flux with
that explicit cutoff. Localizing factors and their derivative corrections are
retained; no global Green or end-flux conclusion is asserted here.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.FullChartC1FluxGreen
open ImmersionCoordinates ImmersionChartFlux ImmersionFluxDerivatives
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartBoundaryParameter
open FullChartFiniteBoundaryCover FullChartCompactBoundaryCompatibility
open FullChartBoundaryTraceOperator FullChartBoundaryGreen FullChartC1FluxCoefficients
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen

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

local notation "X" => Domain e μ C F rho δ hE
local notation "a" => coefficient e C P F
local notation "J" => coordinateJet e μ C F rho δ hE hrho hpos
  P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint
local notation "G" => fun x ↦ coordinateGreen e μ C F rho δ hE hrho hpos
  P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint
  x P.support_interior P.modelPoint_mem_frontier
local notation "N" => FullChartNormalFlux.normalFlux e μ C F rho δ hE hrho hpos P

/-- The normal row in the new formula is the unchanged physical flux,
multiplied by the explicit old patch cutoff, almost everywhere on the line. -/
theorem normal_row (x : X) :
    (fun t ↦ ∑ j, a 0 j (boundaryPoint t) * (G x).firstTrace j t) =ᵐ[volume]
      (fun t ↦ -(P.cutoff (linePoint e P.modelPoint t) * N x t)) := by
  have ht (j : Fin 2) := coordinateFirstTrace_coe_ae e μ C F rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
    P.modelPoint x P.support_interior P.modelPoint_mem_frontier j
  filter_upwards [ht 0, ht 1] with t ht0 ht1
  simp only [Fin.sum_univ_two, coefficient_boundary, ← ht0, ← ht1,
    fluxCoeff, FullChartNormalFlux.normalFlux, firstTrace]
  ring

variable {φ : CoordinatePlane → ℝ}

/-- Bulk and physical normal-flux pairings are integrable for every original
completed input; all jet slots and traces are constructed by the old chart. -/
theorem integrable_pairings (x : X) (hφ : ContDiffOn ℝ 1 φ upperHalfPlane)
    (hφc : HasCompactSupport φ) :
    Integrable (fun y ↦ ∑ i, ∑ j, a i j y * (J x).2.1 j y * withinPartial φ i y)
      (volume.restrict upperHalfPlane) ∧
      Integrable (fun y ↦ ∑ i, ∑ j,
        (a i j y * (J x).2.2 j i y + withinPartial (a i j) i y * (J x).2.1 j y) * φ y)
        (volume.restrict upperHalfPlane) ∧
      Integrable (fun t ↦ P.cutoff (linePoint e P.modelPoint t) * N x t * φ (boundaryPoint t))
        volume := by
  have H := HalfSpaceC1FluxGreen.flux_pairings (G x) (contDiffOn_coefficient e C P F) hφ hφc
  refine ⟨H.1, H.2.1, H.2.2.neg.congr ?_⟩
  filter_upwards [normal_row e μ C F rho δ hE hrho hpos P x] with t ht
  simp only [← Finset.sum_mul, ht, neg_mul, neg_neg, Pi.neg_apply]

/-- Genuine boundary-chart Green with C1 actual metric coefficients and the
already constructed physical normal flux, for every original completed input. -/
theorem green (x : X) (hφ : ContDiffOn ℝ 1 φ upperHalfPlane)
    (hφc : HasCompactSupport φ) :
    (∫ y, ∑ i, ∑ j, a i j y * (J x).2.1 j y * withinPartial φ i y
      ∂(volume.restrict upperHalfPlane)) =
      (∫ t, P.cutoff (linePoint e P.modelPoint t) * N x t * φ (boundaryPoint t)) -
        ∫ y, ∑ i, ∑ j,
          (a i j y * (J x).2.2 j i y + withinPartial (a i j) i y * (J x).2.1 j y) * φ y
          ∂(volume.restrict upperHalfPlane) := by
  have H := HalfSpaceC1FluxGreen.flux_green (G x) (contDiffOn_coefficient e C P F) hφ hφc
  have he : (∫ t, ∑ j, a 0 j (boundaryPoint t) * (G x).firstTrace j t * φ (boundaryPoint t)) =
      -(∫ t, P.cutoff (linePoint e P.modelPoint t) * N x t * φ (boundaryPoint t)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [normal_row e μ C F rho δ hE hrho hpos P x] with t ht
    simp only [← Finset.sum_mul, ht, neg_mul]
  rw [he, neg_neg] at H
  exact H

end SteklovLean.FullChartC1FluxGreen

/-- info: 'SteklovLean.FullChartC1FluxGreen.normal_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartC1FluxGreen.normal_row

/-- info: 'SteklovLean.FullChartC1FluxGreen.integrable_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartC1FluxGreen.integrable_pairings

/-- info: 'SteklovLean.FullChartC1FluxGreen.green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartC1FluxGreen.green
