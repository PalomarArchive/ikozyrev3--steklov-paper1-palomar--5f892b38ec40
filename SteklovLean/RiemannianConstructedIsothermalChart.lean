module

public import SteklovLean.RiemannianOriginalCoefficientChart
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.RiemannianConstructedIsothermalChart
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



open RiemannianChartArea

/-- The conformal factor is determined by the ACTUAL chart differential
and original Riemannian area density, with no metric prescribed anew. -/
def factor (f : E → ℝ × ℝ) (y : E) : ℝ :=
  (LinearMap.toMatrix b (Basis.finTwoProd ℝ) (fderiv ℝ f y).toLinearMap).det /
    area I b c ((extChartAt I c).symm y)

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/- The conformal factor defined from the actual chart Jacobian and original
area density is continuous on the open source of the constructed chart. -/
theorem factor_continuousOn (f : OpenPartialHomeomorph E (ℝ × ℝ))
    (hsub : f.source ⊆ ClosableManifold.chartU I c)
    (hf : ContDiffOn ℝ ∞ f f.source) :
    ContinuousOn (factor I b c f) f.source := by
  have hdf : ContinuousOn (fun y => fderiv ℝ f y) f.source :=
    hf.continuousOn_fderiv_of_isOpen f.open_source (by norm_num)
  have hrepr (i : Fin 2) : Continuous
      (fun y : ℝ × ℝ => (Basis.finTwoProd ℝ).repr y i) := by
    fin_cases i
    · simpa [Basis.coe_finTwoProd_repr] using continuous_fst
    · simpa [Basis.coe_finTwoProd_repr] using continuous_snd
  have hentry (i j : Fin 2) : ContinuousOn
      (fun y => (Basis.finTwoProd ℝ).repr ((fderiv ℝ f y) (b j)) i) f.source := by
    exact (hrepr i).continuousOn.comp (hdf.clm_apply continuousOn_const)
      (fun _ _ => Set.mem_univ _)
  have hmatrix : ContinuousOn
      (fun y => LinearMap.toMatrix b (Basis.finTwoProd ℝ)
        (fderiv ℝ f y).toLinearMap) f.source := by
    apply continuousOn_pi.2
    intro i
    apply continuousOn_pi.2
    intro j
    exact (hentry i j).congr fun y => by simp [LinearMap.toMatrix_apply]
  have hmatrixRestrict : Continuous
      (fun y : f.source => LinearMap.toMatrix b (Basis.finTwoProd ℝ)
        (fderiv ℝ f y.1).toLinearMap) :=
    continuousOn_iff_continuous_domRestrict.mp hmatrix
  have hdet : ContinuousOn
      (fun y => (LinearMap.toMatrix b (Basis.finTwoProd ℝ)
        (fderiv ℝ f y).toLinearMap).det) f.source := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hmatrixRestrict.matrix_det
  have hsource : f.source ⊆ (extChartAt I c).target :=
    hsub.trans (ClosableManifold.chartU_subset_target I c)
  have harea : ContinuousOn
      (fun y => area I b c ((extChartAt I c).symm y)) f.source := by
    apply (continuousOn_area I b c).comp
    · exact (continuousOn_extChartAt_symm c).mono hsource
    · intro y hy
      simpa only [extChartAt_source] using (extChartAt I c).map_target (hsource hy)
  exact hdet.div harea (fun y hy =>
    (area_pos I b c ((extChartAt I c).symm y)
      (by simpa only [extChartAt_source] using (extChartAt I c).map_target (hsource hy))).ne')

/-- Construct an actual smooth isothermal chart for the GIVEN intrinsic
metric, with exact forward and inverse ALL-vector identities. -/
theorem exists_isothermal_chart {x : E} (hx : x ∈ ClosableManifold.chartU I c) :
    ∃ f : OpenPartialHomeomorph E (ℝ × ℝ),
      x ∈ f.source ∧ f.source ⊆ ClosableManifold.chartU I c ∧
      ContDiffOn ℝ ∞ f f.source ∧ ContDiffOn ℝ ∞ f.symm f.target ∧
      (∀ y ∈ f.source, 0 < factor I b c f y ∧
        MinimalConformalMetricFactor.pairForm (fderiv ℝ f y) =
          factor I b c f y • chartMetric I c ((extChartAt I c).symm y)) ∧
      (∀ z ∈ f.target, ∀ ξ η : ℝ × ℝ,
        chartMetric I c ((extChartAt I c).symm (f.symm z))
          (fderiv ℝ f.symm z ξ) (fderiv ℝ f.symm z η) =
          (factor I b c f (f.symm z))⁻¹ * (ξ.1*η.1+ξ.2*η.2)) ∧
      (∀ y ∈ f.source,
        0 < (LinearMap.toMatrix b (Basis.finTwoProd ℝ)
          (fderiv ℝ f y).toLinearMap).det) := by
  obtain ⟨f,hxf,hsub,hf,hfi,hread⟩ :=
    RiemannianOriginalCoefficientChart.exists_original_coefficient_chart I b c hx (by norm_num : (0:ℝ)<1)
  have hfac (y : E) (hy : y ∈ f.source) : 0 < factor I b c f y := by
    apply div_pos (hread y hy).1
    apply area_pos I b c
    simpa only [extChartAt_source] using (extChartAt I c).map_target
      (ClosableManifold.chartU_subset_target I c (hsub hy))
  have hform (y : E) (hy : y ∈ f.source) :
      MinimalConformalMetricFactor.pairForm (fderiv ℝ f y) =
        factor I b c f y • chartMetric I c ((extChartAt I c).symm y) := by
    let D := LinearMap.toMatrix b (Basis.finTwoProd ℝ) (fderiv ℝ f y).toLinearMap
    have hD (j : Fin 2) : fderiv ℝ f y (b j) = (D 0 j,D 1 j) := by
      simp only [D,LinearMap.toMatrix_apply,Basis.coe_finTwoProd_repr]
      rfl
    exact RiemannianHarmonicConformalChart.derivative_form I b c (hsub hy) _ D hD
      (hread y hy).1 (hread y hy).2
  refine ⟨f,hxf,hsub,hf,hfi,fun y hy ↦ ⟨hfac y hy,hform y hy⟩,?_⟩
  constructor
  · intro z hz ξ η
    exact MinimalConformalInverseMetric.inverse_form f hf hfi
      (fun y ↦ chartMetric I c ((extChartAt I c).symm y)) (factor I b c f)
      hfac hform hz ξ η
  · intro y hy
    exact (hread y hy).1

end SteklovLean.RiemannianConstructedIsothermalChart
/-- info: 'SteklovLean.RiemannianConstructedIsothermalChart.exists_isothermal_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianConstructedIsothermalChart.exists_isothermal_chart
