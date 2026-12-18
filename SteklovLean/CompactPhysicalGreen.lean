module

public import SteklovLean.InteriorCompactPhysicalGreen
public import SteklovLean.FullChartFinitePartitionGreen

@[expose] public section

/-! # Physical Green for all compact C1 tests on the whole surface
The constructed boundary cutoff and interior partition cover every compact
physical test. The original full weak input, Laplacian, global conormal and
physical measures are unchanged. Weak test pairs and original end-flux limits
are subsequent obligations; neither is assumed or claimed here.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.CompactPhysicalGreen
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

set_option maxHeartbeats 600000 in
/-- Geometry constructs the old global operators. One original weak
representative per completed input works for every compact C1 physical test
on M, with all three integrabilities and the exact original Haar factor. -/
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
          ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 f → HasCompactSupport f →
            Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p)) rm ∧
            Integrable (fun p ↦ lap p * f p) rm ∧
            Integrable (fun p ↦ (N x : M → ℝ) p * f p) (ν) ∧
            (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) ∂rm) =
              κ * (∫ p, (N x : M → ℝ) p * f p ∂ν) - ∫ p, lap p * f p ∂rm := by
  intro g instMetric instContinuous
  obtain ⟨U, hU, hBU, _, V, N, hreads, hgreen⟩ :=
    FullChartFinitePartitionGreen.exists_boundary_neighborhood_green e μ C F rho δ hE hrho hpos hboundary
  obtain ⟨χ, _, _, _, _, hχone, hsplit⟩ :=
    PhysicalCompactTestPartition.exists_boundary_interior_split I hboundary hU hBU
  have hbdy : ∀ᵐ p ∂ν, p ∈ (I).boundary M := by
    rw [← (boundaryMeasure_spec e C F hboundary).2.1]
    exact ae_restrict_mem (((I).isClosed_boundary (n := ∞) (by simp)).measurableSet)
  refine ⟨V, N, hreads, ?_⟩
  intro x rm lap
  obtain ⟨u, hu, hx⟩ := hgreen x
  refine ⟨u, hu, ?_⟩
  intro f hf hfc
  obtain ⟨hfB, _, hfBU, hfJ, hfJc, hfJI, hsum⟩ := hsplit f hf hfc
  let fB : M → ℝ := fun p ↦ χ p * f p
  let fJ : M → ℝ := fun p ↦ (1 - χ p) * f p
  have hB := hx fB hfB hfBU
  have hJ := InteriorCompactPhysicalGreen.representative_green I μ b F rho δ hE C hrho hpos
    x u hu fJ hfJ hfJc hfJI
  have hfun : (fun p ↦ fB p + fJ p) = f := funext hsum
  have hgrad (p : M) : ContGrad.grad I f p = ContGrad.grad I fB p + ContGrad.grad I fJ p := by
    exact (congrArg (fun q : M → ℝ ↦ ContGrad.grad I q p) hfun).symm.trans
      (ContGrad.grad_add I (hfB.mdifferentiable one_ne_zero) (hfJ.mdifferentiable one_ne_zero) p)
  have hEn : (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p)) =
      (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I fB p) +
        (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I fJ p)) := by
    funext p
    exact (congrArg ((InvariantWeakW22T.raw I μ b u.1).gradient p) (hgrad p)).trans
      (map_add _ _ _)
  have hLp : (fun p ↦ lap p * f p) = (fun p ↦ lap p * fB p + lap p * fJ p) := by
    funext p
    exact (congrArg (fun t : ℝ ↦ lap p * t) (hsum p).symm).trans (mul_add _ _ _)
  have hBd : (fun p ↦ (N x : M → ℝ) p * fB p) =ᵐ[ν] (fun p ↦ (N x : M → ℝ) p * f p) := by
    filter_upwards [hbdy] with p hp
    have hone := (eventually_nhdsSet_iff_forall.mp hχone p hp).self_of_nhds
    dsimp only [fB]
    exact congrArg (fun t : ℝ ↦ (N x : M → ℝ) p * t)
      ((congrArg (fun t : ℝ ↦ t * f p) hone).trans (one_mul (f p)))
  have hEi : Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p)) rm := by
    exact (hB.1.add hJ.1).congr (Eventually.of_forall (fun p ↦ (congrFun hEn p).symm))
  have hLi : Integrable (fun p ↦ lap p * f p) rm := by
    exact (hB.2.1.add hJ.2.1).congr (Eventually.of_forall (fun p ↦ (congrFun hLp p).symm))
  have hLint : (∫ p, lap p * f p ∂rm) = (∫ p, lap p * fB p ∂rm) + ∫ p, lap p * fJ p ∂rm := by
    exact (congrArg (fun q : M → ℝ ↦ ∫ p, q p ∂rm) hLp).trans (integral_add hB.2.1 hJ.2.1)
  refine ⟨hEi, hLi, hB.2.2.1.congr hBd, ?_⟩
  calc
    _ = (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I fB p) ∂rm) +
        ∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I fJ p) ∂rm := by
      exact (congrArg (fun q : M → ℝ ↦ ∫ p, q p ∂rm) hEn).trans (integral_add hB.1 hJ.1)
    _ = (κ * (∫ p, (N x : M → ℝ) p * fB p ∂ν) - ∫ p, lap p * fB p ∂rm) +
        -(∫ p, lap p * fJ p ∂rm) := congrArg₂ (fun q t : ℝ ↦ q + t) hB.2.2.2 hJ.2.2
    _ = κ * (∫ p, (N x : M → ℝ) p * fB p ∂ν) -
        ((∫ p, lap p * fB p ∂rm) + ∫ p, lap p * fJ p ∂rm) := by ring
    _ = _ := congrArg₂ (fun q t : ℝ ↦ κ * q - t) (integral_congr_ae hBd) hLint.symm

end SteklovLean.CompactPhysicalGreen

/-- info: 'SteklovLean.CompactPhysicalGreen.exists_operators_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactPhysicalGreen.exists_operators_green
