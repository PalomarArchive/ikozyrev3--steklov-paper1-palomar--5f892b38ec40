module

public import SteklovLean.FullChartCoreLaplacian
public import SteklovLean.FullChartC1FluxGreen

@[expose] public section

/-! # Local boundary Green with the original completed Laplacian
Compact C1-within tests are supported in the actual open unit domain of the
original boundary patch. All cutoff factors disappear from the formula.
The bulk is the unchanged completed Laplacian and the boundary term is the
unchanged physical normal flux. This remains a local boundary-chart theorem;
global assembly and the asymptotic end flux are not asserted.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.FullChartCoreGreen
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartCompactBoundaryCompatibility AffineHaarWeakTransport
open FullChartC1FluxCoefficients FullChartCoreDomain FullChartBoundaryParameter
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open CompatibleWeakFlux ImmersionPullbackMetric ImmersionChartFlux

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
local notation "N" => FullChartNormalFlux.normalFlux e μ C F rho δ hE hrho hpos P

/-- The original boundary cutoff drops out against every test supported in
the unit domain, for any literal boundary function. -/
theorem boundary_pair {φ : CoordinatePlane → ℝ} (hφD : tsupport φ ⊆ domain e C P)
    (f : ℝ → ℝ) :
    (fun t ↦ P.cutoff (linePoint e P.modelPoint t) * f t * φ (boundaryPoint t)) =
      (fun t ↦ f t * φ (boundaryPoint t)) := by
  funext t
  by_cases hz : φ (boundaryPoint t) = 0
  · simp only [hz, mul_zero]
  · have hd := hφD (subset_tsupport φ (mem_support.mpr hz))
    have hone : P.cutoff ((T).symm (boundaryPoint t)) = 1 :=
      ((mem_domain_iff e C P).mp hd).self_of_nhds
    rw [linePoint_eq_inverse_affine, hone, one_mul]

/-- Every completed input has one actual weak representative satisfying
local Green for every compact C1-within test in the original unit domain.
All three pairings are integrable. The normal flux and the Laplacian are the
previously constructed physical operators, with the original outward sign. -/
theorem completed_green :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : X, ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
      (u : X) = x ∧
      ∀ φ : CoordinatePlane → ℝ, ContDiffOn ℝ 1 φ upperHalfPlane →
        HasCompactSupport φ → tsupport φ ⊆ domain e C P →
        Integrable (fun y ↦ ∑ i, flux I μ b F rho δ hE C c u i ((T).symm y) *
          withinPartial φ i y) (volume.restrict upperHalfPlane) ∧
        Integrable (fun y ↦ area F b c ((extChartAt I c).symm ((T).symm y)) *
          ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
            CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x) : M → ℝ) ((extChartAt I c).symm ((T).symm y)) * φ y) (volume.restrict upperHalfPlane) ∧
        Integrable (fun t ↦ N x t * φ (boundaryPoint t)) volume ∧
        (∫ y, ∑ i, flux I μ b F rho δ hE C c u i ((T).symm y) * withinPartial φ i y
          ∂(volume.restrict upperHalfPlane)) =
          (∫ t, N x t * φ (boundaryPoint t)) -
          ∫ y, area F b c ((extChartAt I c).symm ((T).symm y)) *
            ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
            CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x) : M → ℝ) ((extChartAt I c).symm ((T).symm y)) * φ y
              ∂(volume.restrict upperHalfPlane) := by
  intro g instMetric instContinuous x
  obtain ⟨u, hu, H⟩ := FullChartCoreLaplacian.completed_core e μ C F rho δ hE hrho hpos P x
  refine ⟨u, hu, ?_⟩
  intro φ hφ hφc hφD
  have hup : ∀ᵐ y ∂(volume.restrict upperHalfPlane), y ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  have hflux :
      (fun y ↦ ∑ i, ∑ j, a i j y * (J x).2.1 j y * withinPartial φ i y) =ᵐ[
        volume.restrict upperHalfPlane]
      (fun y ↦ ∑ i, flux I μ b F rho δ hE C c u i ((T).symm y) * withinPartial φ i y) := by
    filter_upwards [ae_restrict_of_ae H, hup] with y hy hyU
    by_cases hyD : y ∈ domain e C P
    · simp only [← Finset.sum_mul, (hy hyD hyU).1]
    · have he : φ =ᶠ[𝓝 y] fun _ ↦ 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun ht ↦ hyD (hφD ht))
      have hd (i : Fin 2) : withinPartial φ i y = 0 := by
        simp [withinPartial, he.fderivWithin_eq_of_nhds]
      simp only [hd, mul_zero, Finset.sum_const_zero]
  have hbulk :
      (fun y ↦ ∑ i, ∑ j,
        (a i j y * (J x).2.2 j i y + withinPartial (a i j) i y * (J x).2.1 j y) * φ y)
        =ᵐ[volume.restrict upperHalfPlane]
      (fun y ↦ area F b c ((extChartAt I c).symm ((T).symm y)) *
        ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
            CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x) : M → ℝ) ((extChartAt I c).symm ((T).symm y)) * φ y) := by
    filter_upwards [ae_restrict_of_ae H, hup] with y hy hyU
    by_cases hyD : y ∈ domain e C P
    · simp only [← Finset.sum_mul, (hy hyD hyU).2]
    · have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hyD (hφD ht))
      simp only [hz, mul_zero, Finset.sum_const_zero]
  have hi := FullChartC1FluxGreen.integrable_pairings e μ C F rho δ hE hrho hpos P x hφ hφc
  have hb := boundary_pair e C P hφD (N x)
  refine ⟨hi.1.congr hflux, hi.2.1.congr hbulk, ?_, ?_⟩
  · simpa only [hb] using hi.2.2
  · have hg := FullChartC1FluxGreen.green e μ C F rho δ hE hrho hpos P x hφ hφc
    rw [integral_congr_ae hflux, integral_congr_ae hbulk, hb] at hg
    exact hg

end SteklovLean.FullChartCoreGreen

/-- info: 'SteklovLean.FullChartCoreGreen.boundary_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreGreen.boundary_pair

/-- info: 'SteklovLean.FullChartCoreGreen.completed_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreGreen.completed_green
