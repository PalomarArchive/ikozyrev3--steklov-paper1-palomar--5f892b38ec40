module

public import SteklovLean.RiemannianBoundaryRobinEstimate
public import SteklovLean.RiemannianBoundaryL2Control
public import SteklovLean.RiemannianPairChartIntegral
public import SteklovLean.BoundaryRectangleNeighborhood
public import SteklovLean.OriginalCompactEnergy

@[expose] public section

/-! # Physical boundary energy control without a zero trace

Every physical boundary point has a compact neighbourhood whose scalar L2
mass is bounded by the intrinsic total gradient energy and actual global
boundary L2 mass. The geometry and constant are fixed before the scalar.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianBoundaryRobinEnergy

open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive PairChartAreaMeasure
open RiemannianPairChartMeasure
open RiemannianChartArea AffineHaarWeakTransport
open BoundaryInteriorAtlas RiemannianGlobalBoundaryMeasure FullChartBoundaryParameter

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- A genuine boundary neighbourhood is controlled by gradient energy plus
the actual global boundary L2 mass; the scalar need not vanish at the boundary. -/
theorem exists_neighbourhood (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (c : M) (hc : c ∈ (I).boundary M) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b
    let ν := boundaryMeasure e C g hb
    ∃ B : Set M, IsCompact B ∧ c ∈ interior B ∧ ∃ K > 0,
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f → HasCompactSupport f →
        (∫ x in B, (f x)^2 ∂μ) ≤
          K * ((∫ x, ‖ContGrad.grad I f x‖^2 ∂μ) + ∫ x, (f x)^2 ∂ν) := by
  intro instMetric instContinuous μ ν
  obtain ⟨s, hs, a, ha, b₀, hb₀, ht, hP⟩ :=
    RiemannianBoundaryRobinEstimate.exists_weighted_rectangle e c hc
  let p := (fromPair e).symm (extChartAt I c c)
  let K := (Icc 0 s).prod (Icc (p.2-s) (p.2+s))
  let q := fun z : ℝ × ℝ ↦ (extChartAt I c).symm (fromPair e z)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKT : K ⊆ planeTarget e c := by
    intro z hz
    refine ⟨fromPair e z, ht z hz, ?_⟩
    simp only [affine_apply, ContinuousLinearEquiv.symm_apply_apply, add_zero]
  have hread (φ : M → ℝ) (hφ : Continuous φ) :
      (∫ x in point e c '' K, φ x ∂μ) =
        ∫ z in K, area I b c (q z) * φ (q z) := by
    rw [RiemannianPairChartIntegral.integral_compact e c hK hKT φ hφ]
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    change area I b c (point e c z) * φ (point e c z) = _
    rw [point_eq_fromPair e c (hKT hz)]
  have hzero : (0 : E) ∈ frontier (range I) := by
    have hefr : frontier (e '' range (𝓡∂ 2)) = e '' frontier (range (𝓡∂ 2)) :=
      (e.toHomeomorph.image_frontier _).symm
    rw [ModelWithCorners.transContinuousLinearEquiv_range, hefr]
    exact ⟨0, by simp [frontier_range_modelWithCornersEuclideanHalfSpace], by simp⟩
  have hline (t : ℝ) : linePoint e (0 : E) t = fromPair e (0,t) := by
    simp [linePoint, fromPair, BasisPairJacobian.toPair_symm_apply]
  have hdom : Icc (p.2-s) (p.2+s) ⊆ parameterDomain e (0 : E) c := by
    intro t ht'
    change linePoint e (0 : E) t ∈ (extChartAt I c).target
    rw [hline]
    exact ht (0,t) ⟨⟨le_rfl,hs.le⟩,ht'⟩
  obtain ⟨d, hd, htrace⟩ := RiemannianBoundaryL2Control.exists_bound e C g hb
    (0 : E) c hzero isCompact_Icc hdom
  have hpoint (t : ℝ) : physicalPoint e (0 : E) c t = q (0,t) := by
    simp only [physicalPoint, hline, q]
  refine ⟨point e c '' K,
    hK.image_of_continuousOn ((continuousOn_point e c).mono hKT),
    mem_interior_iff_mem_nhds.mpr
      (BoundaryRectangleNeighborhood.image_mem_nhds e c hc hs hKT),
    a + b₀*d, by positivity, ?_⟩
  intro f hf hsupp
  have hgrad : Continuous (fun x ↦ ‖ContGrad.grad I f x‖^2) := by
    simp only [ContGrad.norm_grad]
    exact (ContGrad.continuous_dfNorm_of_contMDiff I (hf.of_le (by norm_num))).pow 2
  have hlocal : (∫ x in point e c '' K, (f x)^2 ∂μ) ≤
      a * (∫ x in point e c '' K, ‖ContGrad.grad I f x‖^2 ∂μ) +
        b₀ * ∫ t in Icc (p.2-s) (p.2+s), (f (q (0,t)))^2 := by
    rw [hread (fun x ↦ (f x)^2) (hf.continuous.pow 2), hread _ hgrad]
    exact hP f hf
  have hgradient : (∫ x in point e c '' K, ‖ContGrad.grad I f x‖^2 ∂μ) ≤
      ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ :=
    setIntegral_le_integral (OriginalCompactEnergy.integrable_energy I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e) (hf.of_le (by norm_num)) hsupp)
      (Eventually.of_forall (fun x ↦ sq_nonneg _))
  have hboundary := htrace f hf.continuous
  simp only [hpoint] at hboundary
  have hbound := hlocal.trans (add_le_add
    (mul_le_mul_of_nonneg_left hgradient ha.le)
    (mul_le_mul_of_nonneg_left hboundary hb₀.le))
  have he : 0 ≤ ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hv : 0 ≤ ∫ x, (f x)^2 ∂ν := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hcross₁ := mul_nonneg ha.le hv
  have hcross₂ := mul_nonneg (mul_nonneg hb₀.le hd.le) he
  nlinarith only [hbound, hcross₁, hcross₂]

end SteklovLean.RiemannianBoundaryRobinEnergy

/-- info: 'SteklovLean.RiemannianBoundaryRobinEnergy.exists_neighbourhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryRobinEnergy.exists_neighbourhood
