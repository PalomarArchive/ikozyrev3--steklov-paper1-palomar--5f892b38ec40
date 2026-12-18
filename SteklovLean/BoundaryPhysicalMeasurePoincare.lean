module

public import SteklovLean.PairChartAreaIntegral
public import SteklovLean.BoundaryRectangleNeighborhood
public import SteklovLean.BoundaryChartPhysicalPoincare

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.BoundaryPhysicalMeasurePoincare
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive PairChartAreaMeasure
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric AffineHaarWeakTransport
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- The local boundary estimate now uses the original global Riemannian
measure restricted to the same compact physical region in both integrals. -/
theorem exists_rectangle (F : C2Immersion (M := M) I) (c : M)
    (hc : c ∈ (I).boundary M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let p := (fromPair e).symm (extChartAt I c c)
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b
    ∃ s > 0, ∃ C > 0,
      let K := (Icc 0 s).prod (Icc (p.2-s) (p.2+s))
      K ⊆ planeTarget e c ∧ IsCompact (point e c '' K) ∧
      c ∈ interior (point e c '' K) ∧
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f →
        (∀ x ∈ (I).boundary M, f x = 0) →
        (∫ x in point e c '' K, (f x)^2 ∂μ) ≤
          C * ∫ x in point e c '' K, ‖ContGrad.grad I f x‖^2 ∂μ := by
  intro g instMetric instContinuous p μ
  obtain ⟨s, hs, C, hC, ht, hP⟩ := BoundaryChartPhysicalPoincare.exists_rectangle e F c hc
  let K := (Icc 0 s).prod (Icc (p.2-s) (p.2+s))
  let q := fun z : ℝ × ℝ ↦ (extChartAt I c).symm (fromPair e z)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKT : K ⊆ planeTarget e c := by
    intro z hz
    refine ⟨fromPair e z, ht z hz, ?_⟩
    simp only [affine_apply, ContinuousLinearEquiv.symm_apply_apply, add_zero]
  have hread (φ : M → ℝ) (hφ : Continuous φ) :
      (∫ x in point e c '' K, φ x ∂μ) =
        ∫ z in K, area F b c (q z) * φ (q z) := by
    rw [PairChartAreaIntegral.integral_compact e c F hK hKT φ hφ]
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    change area F b c (point e c z) * φ (point e c z) = _
    rw [point_eq_fromPair e c (hKT hz)]
  refine ⟨s, hs, C, hC, hKT,
    hK.image_of_continuousOn ((continuousOn_point e c).mono hKT),
    mem_interior_iff_mem_nhds.mpr
      (BoundaryRectangleNeighborhood.image_mem_nhds e c hc hs hKT), ?_⟩
  intro f hf hzero
  have hgrad : Continuous (fun x ↦ ‖ContGrad.grad I f x‖^2) := by
    simp only [ContGrad.norm_grad]
    exact (ContGrad.continuous_dfNorm_of_contMDiff I (hf.of_le (by norm_num))).pow 2
  rw [hread (fun x ↦ (f x)^2) (hf.continuous.pow 2), hread _ hgrad]
  exact hP f hf hzero

end SteklovLean.BoundaryPhysicalMeasurePoincare

/-- info: 'SteklovLean.BoundaryPhysicalMeasurePoincare.exists_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPhysicalMeasurePoincare.exists_rectangle
