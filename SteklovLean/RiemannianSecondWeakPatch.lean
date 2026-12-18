module

public import SteklovLean.RiemannianModelSecondWeak
public import SteklovLean.BoundaryInteriorAtlas

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianSecondWeakPatch
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

/-- The intrinsic local second weak data produce an actual open physical
neighbourhood and model readings suitable for compatibility-derived gluing. -/
theorem on_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (extChartAt I c c) r ⊆ ClosableManifold.chartU I c)
    (J : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (HJ : ∀ i k, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 volume
      ((ClosableManifold.chartRep I c f) ∘ (BasisPairJacobian.toPair b).symm)
      (RiemannianInteriorEnergyEstimate.raw_first I b c G i) (J i k)
      (BasisPairJacobian.toPair b (b i)) (BasisPairJacobian.toPair b (b k))
      (BasisPairJacobian.toPair b '' Metric.closedBall (extChartAt I c c) r)) :
    let S := Metric.ball (extChartAt I c c) r
    let U := (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' S
    IsOpen U ∧ c ∈ U ∧ U ⊆ I.interior M ∧
      (∀ p ∈ U, p ∈ (chartAt H c).source ∧ extChartAt I c p ∈ S ∧
        extChartAt I c p ∈ interior (range I)) ∧
      ∀ i k, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ (ClosableManifold.chartRep I c f)
        (InvariantFieldChartLimits.gradientFieldChartReading I b c G i)
        (J i k ∘ BasisPairJacobian.toPair b) (b i) (b k) S := by
  intro S U
  have hS : S ⊆ ClosableManifold.chartU I c := Metric.ball_subset_closedBall.trans hball
  refine ⟨(continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c)
    Metric.isOpen_ball, ⟨mem_extChartAt_source c, Metric.mem_ball_self hr⟩, ?_, ?_, ?_⟩
  · intro p hp
    exact (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I c p hp.1).mp (hS hp.2)
  · intro p hp
    exact ⟨by simpa only [extChartAt_source] using hp.1, hp.2, (hS hp.2).2⟩
  · intro i k
    exact (RiemannianModelSecondWeak.on_region I b c μ i k (HJ i k)).restrict Metric.ball_subset_closedBall

end SteklovLean.RiemannianSecondWeakPatch

/-- info: 'SteklovLean.RiemannianSecondWeakPatch.on_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSecondWeakPatch.on_ball
