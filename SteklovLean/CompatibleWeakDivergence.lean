module

public import SteklovLean.ImmersionWeakFluxTrace
public import SteklovLean.CompatibleWeakLaplacian

@[expose] public section

/-! # The original completed weak Laplacian in divergence form
The actual metric coefficients multiply the original weak covector. Its weak
divergence is the already constructed Laplacian, with the original chart area
density. All compact C1 test pairings are integrable. The representative on
the full completion is obtained from the proved completeness of the weak graph.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators ENNReal
namespace SteklovLean.CompatibleWeakDivergence
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ImmersionChartFlux IntrinsicHessianTrace ClosableManifold
open CompatibleWeakFlux

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)

/-- Every original weak representative satisfies the genuine divergence identity for compact C1 tests. -/
theorem weak_divergence (c : M) (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ chartU I c) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
      Integrable (fun z ↦ ∑ i, flux I μ b F rho δ hE C c u i z * fderiv ℝ φ z (b i)) μ ∧
      Integrable (fun z ↦ area F b c ((extChartAt I c).symm z) *
        weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b u.1)
          ((extChartAt I c).symm z) * φ z) μ ∧
      (∫ z, ∑ i, flux I μ b F rho δ hE C c u i z * fderiv ℝ φ z (b i) ∂μ) =
        -(∫ z, area F b c ((extChartAt I c).symm z) *
          weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b u.1)
            ((extChartAt I c).symm z) * φ z ∂μ) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro u
  have hi := integrable_pairings I μ b F rho δ hE C c u hrho hpos hφ hφc hφU
  have he : (fun z ↦ (∑ i, fluxDerivative I μ b F rho δ hE C c u i z) * φ z) =ᵐ[μ]
      (fun z ↦ area F b c ((extChartAt I c).symm z) *
        weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b u.1)
          ((extChartAt I c).symm z) * φ z) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ chartU I c
    · exact congrArg (fun t : ℝ ↦ t * φ z)
        (ImmersionWeakFluxTrace.sum_fluxDerivative_eq_area_trace I F b μ rho δ hE C c hz u)
    · have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hz (hφU ht))
      exact (mul_eq_zero_of_right _ hzero).trans (mul_eq_zero_of_right _ hzero).symm
  refine ⟨hi.1, hi.2.congr he, ?_⟩
  exact (integral_flux I μ b F rho δ hE C c u hrho hpos hφ hφc hφU).trans
    (congrArg Neg.neg (integral_congr_ae he))

/-- One genuine representative of each completed element works in every chart and for every
compact C1 test. The right side is the old completed Laplacian's actual weighted L2 class. -/
theorem completed_divergence (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
      ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
        (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = x ∧
        ∀ (c : M) (φ : E → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ chartU I c →
          Integrable (fun z ↦ ∑ i, flux I μ b F rho δ hE C c u i z * fderiv ℝ φ z (b i)) μ ∧
          Integrable (fun z ↦ area F b c ((extChartAt I c).symm z) *
            ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
              CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x) : M → ℝ)
              ((extChartAt I c).symm z) * φ z) μ ∧
          (∫ z, ∑ i, flux I μ b F rho δ hE C c u i z * fderiv ℝ φ z (b i) ∂μ) =
            -(∫ z, area F b c ((extChartAt I c).symm z) *
              ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
                CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x) : M → ℝ)
                ((extChartAt I c).symm z) * φ z ∂μ) := by
  intro g instMetric instContinuous x
  obtain ⟨u, hu⟩ := CompatibleWeakLaplacian.exists_representative
    I μ b F rho δ hE hrho hpos (C.fullAtlas I) x
  refine ⟨u, hu, ?_⟩
  intro c φ hφ hφc hφU
  have H := weak_divergence I μ b F rho δ hE C c hrho.measurable hpos hφ hφc hφU u
  have hlapRaw := CompatibleWeakLaplacian.completedLaplacianToW02_coe_ae
    I μ b F rho δ hE (C.fullAtlas I) u
  have hlapX : ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
      CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x) : M → ℝ)
      =ᵐ[MS.mu0 I μ b rho (δ + 2)]
      weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b u.1) := by
    simpa only [hu] using hlapRaw
  have hlap := BoundaryWeakScalarClasses.ae_chart_of_ae_weighted I μ b c hrho.measurable hpos
    (2 * (δ + 2)) hlapX
  have he : (fun z ↦ area F b c ((extChartAt I c).symm z) *
      ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I)
          x) : M → ℝ)
          ((extChartAt I c).symm z) * φ z) =ᵐ[μ]
      (fun z ↦ area F b c ((extChartAt I c).symm z) *
        weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b u.1)
          ((extChartAt I c).symm z) * φ z) := by
    filter_upwards [hlap] with z hz
    by_cases hzU : z ∈ chartU I c
    · exact congrArg (fun t : ℝ ↦ area F b c ((extChartAt I c).symm z) * t * φ z) (hz hzU.1)
    · have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hzU (hφU ht))
      exact (mul_eq_zero_of_right _ hzero).trans (mul_eq_zero_of_right _ hzero).symm
  refine ⟨H.1, H.2.1.congr he.symm, ?_⟩
  exact H.2.2.trans (congrArg Neg.neg (integral_congr_ae he).symm)

end SteklovLean.CompatibleWeakDivergence

/-- info: 'SteklovLean.CompatibleWeakDivergence.weak_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakDivergence.weak_divergence

/-- info: 'SteklovLean.CompatibleWeakDivergence.completed_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakDivergence.completed_divergence
