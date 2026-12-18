module

public import SteklovLean.FullChartCommonRepresentativeGreen
public import SteklovLean.FullChartFinitePhysicalTests

@[expose] public section

/-! # Physical Green assembled across a finite family of original boundary charts
An actual smooth partition localizes every C1 test whose support is covered
by the prescribed open patch regions. One original weak representative works
in all charts; the reconstructed test and the old gradient give exact finite
energy addition. The entire surface, interior charts and end limits are not
claimed to be covered by a finite boundary-chart family.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.FullChartFinitePartitionGreen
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

set_option maxHeartbeats 500000 in
/-- The actual partition and all local Green identities are constructed
from the physical support cover. Every original weak representative works;
no partition, energy cancellation or integrability is assumed. -/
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
        ∀ (r : ℕ) (P : Fin r → Patch I C) (f : M → ℝ),
          ContMDiff I 𝓘(ℝ, ℝ) 1 f → (∀ p ∈ tsupport f, ∃ i, p ∈ (P i).region) →
          Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
            (ContGrad.grad I f p)) rm ∧
          Integrable (fun p ↦ lap p * f p) rm ∧
          Integrable (fun p ↦ (N x : M → ℝ) p * f p) (ν) ∧
          (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) ∂rm) =
            κ * (∫ p, (N x : M → ℝ) p * f p ∂ν) - ∫ p, lap p * f p ∂rm := by
  intro g instMetric instContinuous V N hreads x u hu rm lap r P f hf hcover
  classical
  obtain ⟨ψ, hψ, hsum⟩ := FullChartFinitePhysicalTests.exists_localized_tests I C P hf hcover
  have hi (i : Fin r) := FullChartCommonRepresentativeGreen.representative_green
    e μ C F rho δ hE hrho hpos hboundary V N hreads x u hu (P i) (ψ i) (hψ i).1 (hψ i).2
  let en : Fin r → M → ℝ := fun i p ↦
    (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I (ψ i) p)
  let lp : Fin r → M → ℝ := fun i p ↦ lap p * ψ i p
  let bd : Fin r → M → ℝ := fun i p ↦ (N x : M → ℝ) p * ψ i p
  have hfun : (∑ i, ψ i) = f := by
    funext p
    simpa only [Finset.sum_apply] using hsum p
  have hgrad (p : M) : ContGrad.grad I f p = ∑ i, ContGrad.grad I (ψ i) p := by
    rw [← hfun]
    exact FullChartFinitePhysicalTests.grad_sum I Finset.univ ψ
      (fun i ↦ (hψ i).1.mdifferentiable one_ne_zero) p
  have hEn : (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p)) =
      (fun p ↦ ∑ i, en i p) := by
    funext p
    rw [hgrad p, map_sum]
  have hLp : (fun p ↦ lap p * f p) = (fun p ↦ ∑ i, lp i p) := by
    funext p
    rw [← hsum p, Finset.mul_sum]
  have hBd : (fun p ↦ (N x : M → ℝ) p * f p) = (fun p ↦ ∑ i, bd i p) := by
    funext p
    rw [← hsum p, Finset.mul_sum]
  have hEi : Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
      (ContGrad.grad I f p)) rm := by
    rw [hEn]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ (hi i).1)
  have hLi : Integrable (fun p ↦ lap p * f p) rm := by
    rw [hLp]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ (hi i).2.1)
  have hBi : Integrable (fun p ↦ (N x : M → ℝ) p * f p) (ν) := by
    rw [hBd]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ (hi i).2.2.1)
  have hLint : (∫ p, lap p * f p ∂rm) = ∑ i, ∫ p, lp i p ∂rm := by
    rw [hLp, integral_finsetSum Finset.univ (fun i _ ↦ (hi i).2.1)]
  have hBint : (∫ p, (N x : M → ℝ) p * f p ∂ν) = ∑ i, ∫ p, bd i p ∂ν := by
    rw [hBd, integral_finsetSum Finset.univ (fun i _ ↦ (hi i).2.2.1)]
  refine ⟨hEi, hLi, hBi, ?_⟩
  calc
    _ = ∑ i, ∫ p, en i p ∂rm := by
      rw [hEn, integral_finsetSum Finset.univ (fun i _ ↦ (hi i).1)]
    _ = ∑ i, (κ * (∫ p, bd i p ∂ν) - ∫ p, lp i p ∂rm) :=
      Finset.sum_congr rfl (fun i _ ↦ (hi i).2.2.2)
    _ = κ * (∑ i, ∫ p, bd i p ∂ν) - ∑ i, ∫ p, lp i p ∂rm := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = _ := congrArg₂ (fun q s : ℝ ↦ κ * q - s) hBint.symm hLint.symm

/-- Geometry supplies the original global traces and a representative for
each weak input before every finite boundary-chart family and supported C1
test. This is a finite physical assembly, not an end-flux assertion. -/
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
          ∀ (r : ℕ) (P : Fin r → Patch I C) (f : M → ℝ),
            ContMDiff I 𝓘(ℝ, ℝ) 1 f → (∀ p ∈ tsupport f, ∃ i, p ∈ (P i).region) →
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

/-- The compact boundary supplies one relatively compact open physical
neighborhood before any weak input or test. Green holds for every C1 test
supported there, with no cover, partition or trace reading as input. -/
theorem exists_boundary_neighborhood_green :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ U : Set M, IsOpen U ∧ (I).boundary M ⊆ U ∧ IsCompact (closure U) ∧
      ∃ (V N : X →L[ℝ] BoundaryL2 e C F hboundary),
        Reads e μ C F rho δ hE hrho hpos hboundary V N ∧
        ∀ x : X,
          let rm := Pointwise.riemannianMeasure I μ b
          let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
            CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
          ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
            (u : X) = x ∧
            ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 f → tsupport f ⊆ U →
              Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
                (ContGrad.grad I f p)) rm ∧
              Integrable (fun p ↦ lap p * f p) rm ∧
              Integrable (fun p ↦ (N x : M → ℝ) p * f p) (ν) ∧
              (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) ∂rm) =
                κ * (∫ p, (N x : M → ℝ) p * f p ∂ν) - ∫ p, lap p * f p ∂rm := by
  intro g instMetric instContinuous
  obtain ⟨r, P, hcover⟩ := exists_finite_cover I C hboundary
  let U : Set M := ⋃ i, (P i).region
  have hK : IsCompact (⋃ i, (P i).core) := isCompact_iUnion (fun i ↦ (P i).compact_core)
  have hUK : U ⊆ ⋃ i, (P i).core := iUnion_mono (fun i ↦ (P i).region_subset_core)
  obtain ⟨V, N, hreads, H⟩ := exists_operators_green e μ C F rho δ hE hrho hpos hboundary
  refine ⟨U, isOpen_iUnion (fun i ↦ (P i).open_region),
    (fun p hp ↦ mem_iUnion.mpr (hcover p hp)),
    hK.of_isClosed_subset isClosed_closure (closure_minimal hUK hK.isClosed), V, N, hreads, ?_⟩
  intro x rm lap
  obtain ⟨u, hu, Hx⟩ := H x
  refine ⟨u, hu, ?_⟩
  intro f hf hfU
  exact Hx r P f hf (fun p hp ↦ mem_iUnion.mp (hfU hp))

end SteklovLean.FullChartFinitePartitionGreen

/-- info: 'SteklovLean.FullChartFinitePartitionGreen.representative_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFinitePartitionGreen.representative_green

/-- info: 'SteklovLean.FullChartFinitePartitionGreen.exists_operators_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFinitePartitionGreen.exists_operators_green

/-- info: 'SteklovLean.FullChartFinitePartitionGreen.exists_boundary_neighborhood_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFinitePartitionGreen.exists_boundary_neighborhood_green
