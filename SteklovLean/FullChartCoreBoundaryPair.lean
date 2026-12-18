module

public import SteklovLean.FullChartNormalFlux
public import SteklovLean.FullChartCoreDomain
public import SteklovLean.HalfSpaceWithinGreen

@[expose] public section

/-! # The literal local Green test paired with original boundary length
Compact test support in the old unit domain forces its boundary restriction
inside the original valid buffer. Both flux and conormal pairings are integrable.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.FullChartCoreBoundaryPair
open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryBuffer
open FullChartFiniteBoundaryCover FullChartCompactBoundaryCompatibility
open FullChartCoreDomain FullChartBoundaryLengthMeasure BoundaryInteriorAtlas
open ImmersionCoordinates HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

local notation "z" => P.modelPoint
local notation "c" => C.centres P.chartIndex
local notation "S" => boundaryParameters e z P.buffer
local notation "X" => Domain e μ C F rho δ hE
local notation "N" => FullChartNormalFlux.normalFlux e μ C F rho δ hE hrho hpos P
local notation "nu" => conormalLine e μ C F rho δ hE hrho hpos P

/-- The literal boundary test is zero outside the original geometric buffer. -/
theorem boundary_test_zero {φ : CoordinatePlane → ℝ} (hφD : tsupport φ ⊆ domain e C P)
    {t : ℝ} (ht : t ∉ S) : φ (boundaryPoint t) = 0 := by
  by_contra hn
  have hd := hφD (subset_tsupport φ (mem_support.mpr hn))
  have hU : boundaryPoint t ∈ upperHalfPlane := by
    change 0 ≤ boundaryPoint t 0
    simp [boundaryPoint]
  have hb := inverse_mem_buffer e C P hd hU
  apply ht
  change linePoint e z t ∈ P.buffer
  rw [linePoint_eq_inverse_affine]
  exact hb

/-- For every original completed input, the full line flux integral of a
compact C1-within test is precisely its conormal integral with original
induced boundary length. Integrability of both sides is proved. -/
theorem integrable_pair_eq_length (x : X) {φ : CoordinatePlane → ℝ}
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ domain e C P) :
    Integrable (fun t ↦ N x t * φ (boundaryPoint t)) volume ∧
      Integrable (fun t ↦ nu x t * φ (boundaryPoint t)) (lengthMeasure e z c F S) ∧
      (∫ t, N x t * φ (boundaryPoint t)) =
        ∫ t, nu x t * φ (boundaryPoint t) ∂lengthMeasure e z c F S := by
  have hS := isCompact_boundaryParameters e z P.compact_buffer
  have hSD := boundaryParameters_subset_domain e z c P.buffer_subset_target
  have hv := memLp_boundary hφ.continuousOn hφc 2
  let v : Lp ℝ 2 (volume : Measure ℝ) := hv.toLp (fun t ↦ φ (boundaryPoint t))
  have he : (v : ℝ → ℝ) =ᵐ[volume] fun t ↦ φ (boundaryPoint t) := hv.coeFn_toLp
  have heS := ae_restrict_of_ae (s := S) he
  have heL : (v : ℝ → ℝ) =ᵐ[lengthMeasure e z c F S] fun t ↦ φ (boundaryPoint t) :=
    (ae_lengthMeasure_iff e z c F P.modelPoint_mem_frontier hS.measurableSet hSD _).mpr heS
  have hN : (fun t ↦ v t * N x t) =ᵐ[volume.restrict S]
      (fun t ↦ N x t * φ (boundaryPoint t)) := by
    filter_upwards [heS] with t ht
    rw [ht, mul_comm]
  have hL : (fun t ↦ v t * nu x t) =ᵐ[lengthMeasure e z c F S]
      (fun t ↦ nu x t * φ (boundaryPoint t)) := by
    filter_upwards [heL] with t ht
    rw [ht, mul_comm]
  have hi := FullChartNormalFlux.integrable_pair e μ C F rho δ hE hrho hpos P hS hSD x v
  have hzero : ∀ t, t ∉ S → N x t * φ (boundaryPoint t) = 0 := by
    intro t ht
    rw [boundary_test_zero e C P hφD ht, mul_zero]
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero (hi.1.congr hN) hzero,
    hi.2.congr hL, ?_⟩
  have hp := FullChartNormalFlux.integral_pair_eq_length e μ C F rho δ hE hrho hpos P hS hSD x v
  rw [integral_congr_ae hN, integral_congr_ae hL,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero] at hp
  exact hp

end SteklovLean.FullChartCoreBoundaryPair

/-- info: 'SteklovLean.FullChartCoreBoundaryPair.boundary_test_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreBoundaryPair.boundary_test_zero

/-- info: 'SteklovLean.FullChartCoreBoundaryPair.integrable_pair_eq_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreBoundaryPair.integrable_pair_eq_length
