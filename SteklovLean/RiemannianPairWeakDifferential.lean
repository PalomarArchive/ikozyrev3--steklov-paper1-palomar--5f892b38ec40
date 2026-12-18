module

public import SteklovLean.RiemannianInteriorEnergyEstimate
public import SteklovLean.LinearWeakHarmonicTransport

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology BigOperators
namespace SteklovLean.RiemannianPairWeakDifferential
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E) (c : M)



/-- The intrinsic scalar and its intrinsic covector readings satisfy the same
first weak graph in pair coordinates, including all compact local L2 slots. -/
theorem on_chart (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hG : WeakFirstChartSemantics.HasWeakDifferential I μ b f G) (i : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      ((ClosableManifold.chartRep I c f) ∘ (BasisPairJacobian.toPair b).symm)
      (RiemannianInteriorEnergyEstimate.raw_first I b c G i)
      (BasisPairJacobian.toPair b (b i))
      (BasisPairJacobian.toPair b '' ClosableManifold.chartU I c) := by
  exact LinearWeakHarmonicTransport.weak_graph μ volume (BasisPairJacobian.toPair b) (hG c i)

end SteklovLean.RiemannianPairWeakDifferential

/-- info: 'SteklovLean.RiemannianPairWeakDifferential.on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairWeakDifferential.on_chart
