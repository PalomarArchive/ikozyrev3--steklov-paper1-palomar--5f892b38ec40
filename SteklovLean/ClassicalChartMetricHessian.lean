module

public import SteklovLean.C2ChartScalarDerivatives
public import SteklovLean.MetricHessianDirectional
public import SteklovLean.InducedCorrectedHessianBundle
public import SteklovLean.WeakCorrectedHessianGluing

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SteklovLean.ClassicalChartMetricHessian
open ClosableManifold ClassicalWeakChartDerivative InducedLeviChristoffelTransition
open ImmersionCoordinates ImmersionPullbackMetric ImmersionLeviCivita

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- The corrected ordered chart derivative is the actual metric Hessian.
The order is explicit: differentiate first in v, then in w, obtaining
the inner product of Hess r(w) with v. The connection is the constructed Levi connection. -/
theorem component (F : C2Immersion (M := M) I) (c : M)
    {S : Set M} (hS : IsOpen S) {r : M → ℝ}
    (hr : ContMDiffOn I 𝓘(ℝ, ℝ) 2 r S) (p : M)
    (hp : p ∈ (chartAt H c).source) (hpS : p ∈ S)
    (hy : extChartAt I c p ∈ chartU I c) (v w : E) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I c r) y v) (extChartAt I c p) w -
      fderiv ℝ (chartRep I c r) (extChartAt I c p) (inducedLeviChristoffel F c p v w) =
      inner ℝ (CovariantHessian.hessian I (inducedLeviConnection F) r p
        (chartConstantField (I := I) c w p)) (chartConstantField (I := I) c v p) := by
  intro g instMetric
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have hg := (LocalMetricGradient.grad_contMDiffAt I hS hr hpS).mdifferentiableAt one_ne_zero
  rw [MetricHessianDirectional.inner_hessian_eq I (inducedLeviConnection F)
    (inducedLeviConnection_metric F) r
    (chartConstantField (I := I) c w) (chartConstantField (I := I) c v) p
    (chartConstantField_mdifferentiableAt c p w hp)
    (chartConstantField_mdifferentiableAt c p v hp) hg,
    C2ChartScalarDerivatives.second I c hS hr p hp hpS hy w v]
  congr 1
  have hps : p ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hp
  have hleft := (extChartAt I c).left_inv hps
  have hyS : extChartAt I c p ∈ modelDomain I c S :=
    ⟨hy, by change (extChartAt I c).symm (extChartAt I c p) ∈ S; rwa [hleft]⟩
  rw [InducedCorrectedHessianBundle.inducedLeviChristoffel_symm F c p hp v w]
  have hd := fderiv_chartRep_reading I c hS (hr.of_le (by norm_num)) hyS
    (inducedLeviChristoffel F c p w v)
  rw [hleft] at hd
  rw [hd]
  apply congrArg (fun X : TangentSpace I p ↦ mvfderiv I r p X)
  change chartFrame I c p (chartChristoffel (inducedLeviConnection F) c p w v) = _
  rw [chartChristoffel_apply_eq_connection _ c p w v hp, chartFrame_eq_symmL I hp]
  erw [(trivializationAt E (TangentSpace I (M := M)) c).symmL_continuousLinearMapAt hp]
  congr 1
  exact (DFunLike.congr_fun (chartFrame_eq_symmL I hp) w).symm

/-- The exact classical tensor used in the original weak-Hessian reconstruction
has the genuine metric Hessian readings in the actual chart basis. -/
theorem reconstructed_component (F : C2Immersion (M := M) I)
    (b : Module.Basis (Fin 2) ℝ E) (c : M)
    {S : Set M} (hS : IsOpen S) {r : M → ℝ}
    (hr : ContMDiffOn I 𝓘(ℝ, ℝ) 2 r S) (p : M)
    (hp : p ∈ (chartAt H c).source) (hpS : p ∈ S)
    (hy : extChartAt I c p ∈ chartU I c) (i j : Fin 2) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    WeakCorrectedHessianGluing.localCorrectedHessianFromChart F b c
      (fun k y ↦ fderiv ℝ (chartRep I c r) y (b k))
      (fun k l y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I c r) z (b k)) y (b l)) p
      (chartConstantField (I := I) c (b i) p) (chartConstantField (I := I) c (b j) p) =
      inner ℝ (CovariantHessian.hessian I (inducedLeviConnection F) r p
        (chartConstantField (I := I) c (b j) p)) (chartConstantField (I := I) c (b i) p) := by
  intro g instMetric
  have hfirst : WeakCotangentTransition.basisCovector b
      (fun k ↦ fderiv ℝ (chartRep I c r) (extChartAt I c p) (b k)) =
      fderiv ℝ (chartRep I c r) (extChartAt I c p) := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro k
    simp
  have hcoords (v : E) :
      (trivializationAt E (TangentSpace I (M := M)) c).continuousLinearMapAt ℝ p
        (chartConstantField (I := I) c v p) = v := by
    rw [(trivializationAt E (TangentSpace I (M := M)) c).continuousLinearMapAt_apply_of_mem ℝ hp]
    exact trivializationCoords_chartConstantField c p v hp
  unfold WeakCorrectedHessianGluing.localCorrectedHessianFromChart
    WeakCorrectedHessianGluing.localCorrectedHessian
  rw [InducedCorrectedHessianBundle.chartCovariantTwoTensor_apply, hcoords, hcoords]
  dsimp only
  rw [hfirst, CovariantHessianTransition.correctedChartHessian_apply,
    WeakCorrectedHessianTransition.basisBilinear_apply_basis]
  exact component F c hS hr p hp hpS hy (b i) (b j)

end SteklovLean.ClassicalChartMetricHessian

/-- info: 'SteklovLean.ClassicalChartMetricHessian.component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalChartMetricHessian.component

/-- info: 'SteklovLean.ClassicalChartMetricHessian.reconstructed_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalChartMetricHessian.reconstructed_component
