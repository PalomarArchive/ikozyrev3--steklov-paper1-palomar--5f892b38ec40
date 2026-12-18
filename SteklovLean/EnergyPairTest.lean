module

public import SteklovLean.EnergyChartTest
public import SteklovLean.PairCoordinateTest

@[expose] public section

noncomputable section
open Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.EnergyPairTest
open ChartBridge ChartPush ClosableManifold DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]

/-- Every compact C2 pair-coordinate test gives a genuine original energy test
with the literal physical values and exact pair partial derivative readings. -/
theorem exists_test (μ : Measure M) (c : M) (b : Module.Basis (Fin 2) ℝ E)
    (φ : (ℝ × ℝ) → ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hU : tsupport φ ⊆ BasisPairJacobian.toPair b '' chartU I c) :
    ∃ v : Test I μ,
      fn I μ v = chartPush I c (φ ∘ BasisPairJacobian.toPair b) ∧
      ∀ y ∈ BasisPairJacobian.toPair b '' chartU I c,
        chartRep I c (fn I μ v) ((BasisPairJacobian.toPair b).symm y) = φ y ∧
        ∀ i : Fin 2, ChartDirectionalDerivative.D I b c i (fn I μ v)
          ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y)) =
          fderiv ℝ φ y (if i = 0 then (1, 0) else (0, 1)) := by
  let v := EnergyChartTest.test I μ c (φ ∘ BasisPairJacobian.toPair b)
    (PairCoordinateTest.regular b hφ) (PairCoordinateTest.compact b hc)
    (PairCoordinateTest.support b hU)
  refine ⟨v, rfl, ?_⟩
  intro y hy
  have hyU : (BasisPairJacobian.toPair b).symm y ∈ chartU I c := by
    obtain ⟨z, hz, rfl⟩ := hy
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
  constructor
  · change chartRep I c (fn I μ (EnergyChartTest.test I μ c _ _ _ _)) _ = _
    rw [EnergyChartTest.reading I μ c _ _ _ _ hyU]
    exact congrArg φ ((BasisPairJacobian.toPair b).apply_symm_apply y)
  · intro i
    change ChartDirectionalDerivative.D I b c i
      (fn I μ (EnergyChartTest.test I μ c _ _ _ _)) _ = _
    rw [EnergyChartTest.derivative I μ c _ _ _ _ b i hyU]
    exact PairCoordinateTest.derivative b hφ y i

end SteklovLean.EnergyPairTest

/-- info: 'SteklovLean.EnergyPairTest.exists_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyPairTest.exists_test
