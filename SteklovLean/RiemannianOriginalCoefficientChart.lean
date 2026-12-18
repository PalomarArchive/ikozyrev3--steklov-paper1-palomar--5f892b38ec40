module

public import SteklovLean.RiemannianNormalizedConformalChart
public import SteklovLean.RiemannianAffineDerivativeMatrix

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.RiemannianOriginalCoefficientChart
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



open RiemannianSmallBeltramiSolution TemperedDistribution


open RiemannianNoncriticalMetricEquation


/-- Actual original-model chart with the exact ORIGINAL variable coefficient
transformed to identity by its TRUE differential. -/
theorem exists_original_coefficient_chart {x : E} (hx : x ∈ ClosableManifold.chartU I c)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ f : OpenPartialHomeomorph E (ℝ × ℝ),
      x ∈ f.source ∧ f.source ⊆ ClosableManifold.chartU I c ∧
      ContDiffOn ℝ ∞ f f.source ∧ ContDiffOn ℝ ∞ f.symm f.target ∧
      ∀ y ∈ f.source,
        let D := LinearMap.toMatrix b (Basis.finTwoProd ℝ) (fderiv ℝ f y).toLinearMap
        0 < D.det ∧ D.det⁻¹ •
          (D * RiemannianHarmonicConformalChart.coefficient I b c y * D.transpose) = 1 := by
  obtain ⟨h00,t,m,h,g,U,χ,w,u,ht,htρ,hmc,hbound,hh,hsolve,hUo,h0U,hchart,hmatch,
    hχc,hχU,hw,huC,haeu,hdu,hdupos,hduNe,hp,hsmooth,heq,hu,hdiv,
    r,v,e,hr,hsub,hze,heball,he,hce,hci,hread⟩ :=
    RiemannianNormalizedConformalChart.exists_normalized_conformal_chart I b c hx hρ
  let L := normalizer I b c x h00
  let S := AffineNormalizedChartPullback.affine L x t ht.ne'
  let f := AffineNormalizedChartPullback.pullback L x t ht.ne' e
  have hfs : f.source = S ⁻¹' e.source := AffineNormalizedChartPullback.source_eq L x t ht.ne' e
  have hxf : x ∈ f.source := by
    rw [hfs]
    simpa [S,AffineNormalizedChartPullback.affine_apply] using hze
  have hinv (y : E) : x+L.symm (t • S y)=y := S.symm_apply_apply y
  have hsource : f.source ⊆ ClosableManifold.chartU I c := by
    intro y hy
    have hym : S y ∈ e.source := by rwa [hfs] at hy
    have H := hchart _ (hsub (heball hym))
    change x+L.symm (t • S y) ∈ ClosableManifold.chartU I c at H
    rwa [hinv] at H
  obtain ⟨hf,hfi⟩ := AffineNormalizedChartPullback.smooth L x t ht.ne' e hce hci
  refine ⟨f,hxf,hsource,hf,hfi,?_⟩
  intro y hy
  have hym : S y ∈ e.source := by rwa [hfs] at hy
  have hed := (hce.contDiffAt (e.open_source.mem_nhds hym)).differentiableAt (by simp)
  let J := LinearMap.toMatrix Complex.basisOneI (Basis.finTwoProd ℝ) (fderiv ℝ e (S y)).toLinearMap
  have hJ : J = DivergenceHarmonicConformalChart.pairMatrix Complex.basisOneI u v (S y) := by
    ext i j
    have H := (hread (S y) hym).2.1 j
    fin_cases i
    · simpa [J,LinearMap.toMatrix_apply] using congrArg (fun p : ℝ × ℝ ↦ p.1) H
    · simpa [J,LinearMap.toMatrix_apply] using congrArg (fun p : ℝ × ℝ ↦ p.2) H
  have hJpos : 0 < J.det := by rw [hJ]; exact (hread (S y) hym).2.2.1
  have hnorm : J.det⁻¹ • (J * matrix I b c x h00 t (S y) * J.transpose)=1 := by
    rw [hJ]
    exact (hread (S y) hym).2.2.2
  have hmat : matrix I b c x h00 t (S y) =
      ConjugateMetricMatrix.boundaryNormalizedMatrix
        (RiemannianHarmonicConformalChart.coefficient I b c x)
        (RiemannianHarmonicConformalChart.coefficient I b c y) := by
    change ConjugateMetricMatrix.boundaryNormalizedMatrix _
      (RiemannianHarmonicConformalChart.coefficient I b c (x+L.symm (t • S y))) = _
    rw [hinv]
  rw [hmat] at hnorm
  have hdmat := RiemannianAffineDerivativeMatrix.derivative_matrix I b c x y h00 t ht.ne' e hed
  change LinearMap.toMatrix b (Basis.finTwoProd ℝ) (fderiv ℝ f y).toLinearMap =
    NormalizedAffineMetricCovariance.compositeMatrix J
      (ConjugateMetricMatrix.boundaryNormalizer (RiemannianHarmonicConformalChart.coefficient I b c x)) t at hdmat
  dsimp only
  rw [hdmat]
  constructor
  · rw [NormalizedAffineMetricCovariance.determinant,ConjugateMetricMatrix.det_boundaryNormalizer]
    have hxsource : (extChartAt I c).symm x ∈ (chartAt H c).source := by
      simpa only [extChartAt_source] using
        (extChartAt I c).map_target (ClosableManifold.chartU_subset_target I c hx)
    have h00pos := (RiemannianChartFlux.flux_posDef I b c _ hxsource).diag_pos (i := (0 : Fin 2))
    exact mul_pos (pow_pos (inv_pos.mpr ht) 2) (mul_pos hJpos h00pos)
  · exact NormalizedAffineMetricCovariance.transfer _ _ J t h00 hJpos.ne' ht.ne' hnorm

end SteklovLean.RiemannianOriginalCoefficientChart
/-- info: 'SteklovLean.RiemannianOriginalCoefficientChart.exists_original_coefficient_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianOriginalCoefficientChart.exists_original_coefficient_chart
