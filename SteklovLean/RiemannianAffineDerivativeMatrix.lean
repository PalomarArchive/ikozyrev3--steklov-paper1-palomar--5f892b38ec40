module

public import SteklovLean.RiemannianSmallBeltramiSolution
public import SteklovLean.AffineNormalizedChartPullback
public import SteklovLean.NormalizedAffineMetricCovariance

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv
namespace SteklovLean.RiemannianAffineDerivativeMatrix
open ClosableManifold RiemannianBeltramiCoefficient BeltramiL2Resolvent
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (b : Basis (Fin 2) ℝ E) (c : M)



open RiemannianSmallBeltramiSolution

/-- The actual normalizer matrix in the ORIGINAL basis and complex1/i basis. -/
theorem normalizer_matrix (x : E)
    (h00 : RiemannianHarmonicConformalChart.coefficient I b c x 0 0 ≠ 0) :
    LinearMap.toMatrix b Complex.basisOneI (normalizer I b c x h00).toLinearMap =
      ConjugateMetricMatrix.boundaryNormalizer (RiemannianHarmonicConformalChart.coefficient I b c x) := by
  ext i j
  have H := normalizer_coordinates I b c x h00 (b j)
  fin_cases i <;> fin_cases j <;>
    simp_all [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,
      ConjugateMetricMatrix.boundaryNormalizer,ConjugateMetricMatrix.conjugateRows]

/-- The composite matrix in covariance is the matrix of the TRUE derivative
of the actual pulled-back chart, not a separately chosen formal jet. -/
theorem derivative_matrix (x y : E)
    (h00 : RiemannianHarmonicConformalChart.coefficient I b c x 0 0 ≠ 0)
    (t : ℝ) (ht : t ≠ 0) (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (he : DifferentiableAt ℝ e (t⁻¹ • normalizer I b c x h00 (y-x))) :
    LinearMap.toMatrix b (Basis.finTwoProd ℝ)
      (fderiv ℝ (AffineNormalizedChartPullback.pullback (normalizer I b c x h00) x t ht e) y).toLinearMap =
    NormalizedAffineMetricCovariance.compositeMatrix
      (LinearMap.toMatrix Complex.basisOneI (Basis.finTwoProd ℝ)
        (fderiv ℝ e (t⁻¹ • normalizer I b c x h00 (y-x))).toLinearMap)
      (ConjugateMetricMatrix.boundaryNormalizer (RiemannianHarmonicConformalChart.coefficient I b c x)) t := by
  rw [(AffineNormalizedChartPullback.pullback_hasFDerivAt
    (normalizer I b c x h00) x y t ht e _ he.hasFDerivAt).fderiv]
  change LinearMap.toMatrix b (Basis.finTwoProd ℝ)
    ((fderiv ℝ e (t⁻¹ • normalizer I b c x h00 (y-x))).toLinearMap.comp
      (t⁻¹ • (normalizer I b c x h00).toLinearMap)) = _
  rw [LinearMap.toMatrix_comp b Complex.basisOneI (Basis.finTwoProd ℝ)]
  simp only [map_smul,normalizer_matrix,Matrix.mul_smul,
    NormalizedAffineMetricCovariance.compositeMatrix]

end SteklovLean.RiemannianAffineDerivativeMatrix
/-- info: 'SteklovLean.RiemannianAffineDerivativeMatrix.normalizer_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianAffineDerivativeMatrix.normalizer_matrix
/-- info: 'SteklovLean.RiemannianAffineDerivativeMatrix.derivative_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianAffineDerivativeMatrix.derivative_matrix
