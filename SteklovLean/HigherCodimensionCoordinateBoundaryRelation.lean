module

public import SteklovLean.HigherCodimensionCoordinateIntrinsicHarmonic
public import SteklovLean.ConformalSmoothNormalTrace

@[expose] public section

/-!
# The physical boundary relation for higher-codimension coordinates

The exterior free-boundary calculation and the conformal Green formula used
two independently developed conormal constructions.  This file identifies
them from equality of their metric tensors.  It then transports the genuine
geometric equation `d_nu ell_a = -ell_a` to the exact
`normalDerivativeRaw` used by the article's boundary flux.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionCoordinateBoundaryRelation

open ConformalArticleAsymptoticExtraction
open ConformalSmoothNormalTrace
open FinitePunctureConformalHarmonicity
open FullChartAffineWeakJet
open HigherCodimensionConformalCoordinateHarmonic
open HigherCodimensionImmersionChartConormal
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry

variable {n : ℕ} {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 2 M]

/-- The chart-formula conormal of an explicitly supplied metric equals the
immersion conormal when the metric is the actual first fundamental form. -/
theorem riemannianConormal_eq_immersionConormal
    [RiemannianBundle (fun q : M ↦ TangentSpace I q)]
    (F : C2Immersion n (M := M) I) (b : Module.Basis (Fin 2) ℝ E)
    (c p : M) (hp : p ∈ (chartAt H c).source)
    (hinner : ∀ (v w : TangentSpace I p),
      inner ℝ v w = firstFundamentalForm F p v w) :
    RiemannianChartConormal.conormal I b c p = conormal F b c p := by
  have hgram (i j : Fin 2) : chartGram I b c p i j =
      metricCoeff F b c i j p := by
    rw [chartGram_apply]
    rw [hinner]
    unfold metricCoeff firstFundamentalForm axis chartFrameFib
    rw [chartFrame_eq_symmL I hp]
    rfl
  unfold RiemannianChartConormal.conormal
  unfold RiemannianChartConormal.normalScale
  unfold RiemannianChartConormal.normalEnergy
  unfold RiemannianChartConormal.rawConormal
  unfold RiemannianChartConormal.correction
  simp_rw [hgram]
  unfold conormal normalScale normalEnergy rawConormal correction
  rfl

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Equality of the conformal article metric and the immersion pullback
metric identifies their literal normal derivatives. -/
theorem normalDerivativeRaw_eq_inducedConormal
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (hmetric : metricAtOne g = pullbackContMDiffRiemannianMetric F)
    (f : M → ℝ) (q : M) :
    normalDerivativeRaw (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ Model2) g f q =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f q
        (conormal F (halfSpaceBasis (ContinuousLinearEquiv.refl ℝ Model2)) q q) := by
  unfold normalDerivativeRaw
  letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g.toRiemannianMetric⟩
  have hinner (v w : TangentSpace (𝓡∂ 2) q) :
      inner ℝ v w = firstFundamentalForm F q v w := by
    have hm := congrArg
      (fun h : ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2
          (fun x : M ↦ TangentSpace (𝓡∂ 2) x) ↦ h.inner q v w) hmetric
    change g.inner q v w = _ at hm
    change g.inner q v w = _
    simpa only [pullbackContMDiffRiemannianMetric,
      firstFundamentalForm, pullbackInner_apply] using hm
  rw [riemannianConormal_eq_immersionConormal F
    (halfSpaceBasis (ContinuousLinearEquiv.refl ℝ Model2)) q q
    (mem_chart_source (EuclideanHalfSpace 2) q) hinner]
  rfl

/-- The exterior sphere geometry gives the exact physical Robin equation for
every ambient direction.  The equation is stated with the same
`normalDerivativeRaw` that occurs in the global Green identity. -/
theorem normalDerivativeRaw_linearCoordinate_eq_neg
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (hmetric : metricAtOne g = pullbackContMDiffRiemannianMetric F)
    (hfree : ∀ p, p ∈ (𝓡∂ 2).boundary M →
      IntrinsicExteriorFreeBoundaryPointData F p)
    (hout : ∀ p (hp : p ∈ (𝓡∂ 2).boundary M),
      (hfree p hp).outwardConormal =
        conormal F
          (halfSpaceBasis (ContinuousLinearEquiv.refl ℝ Model2)) p p)
    (a : AmbientN n) (p : M) (hp : p ∈ (𝓡∂ 2).boundary M) :
    normalDerivativeRaw (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ Model2)
        g (linearCoordinate F a) p = -linearCoordinate F a p := by
  rw [normalDerivativeRaw_eq_inducedConormal F g hmetric]
  rw [← hout p hp]
  exact conormal_linearCoordinate_eq_neg F p (hfree p hp) a

end SteklovLean.HigherCodimensionCoordinateBoundaryRelation

/-! Axiom audit. -/

/-- info: 'SteklovLean.HigherCodimensionCoordinateBoundaryRelation.riemannianConormal_eq_immersionConormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateBoundaryRelation.riemannianConormal_eq_immersionConormal

/-- info: 'SteklovLean.HigherCodimensionCoordinateBoundaryRelation.normalDerivativeRaw_eq_inducedConormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateBoundaryRelation.normalDerivativeRaw_eq_inducedConormal

/-- info: 'SteklovLean.HigherCodimensionCoordinateBoundaryRelation.normalDerivativeRaw_linearCoordinate_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateBoundaryRelation.normalDerivativeRaw_linearCoordinate_eq_neg
