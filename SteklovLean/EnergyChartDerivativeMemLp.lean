module

public import SteklovLean.ClassicalChartWeakDerivative
public import SteklovLean.DirichletEnergySeminorm

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.EnergyChartDerivativeMemLp
open ClosableManifold RiemannianGradient
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Actual within-chart derivatives are continuous on the full chart target,
including its physical boundary, by their continuous frame representation. -/
theorem continuousOn (c : M) (i : Fin 2) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    ContinuousOn (fun y ↦ fderivWithin ℝ (f ∘ (extChartAt I c).symm) (range I) y (b i))
      (extChartAt I c).target := by
  have hcg := ContGrad.hasContGrad_of_contMDiff I (hf.of_le (by norm_num))
  have hbase : MapsTo (extChartAt I c).symm (extChartAt I c).target
      (trivializationAt E (TangentSpace I (M := M)) c).baseSet := by
    intro y hy
    change (extChartAt I c).symm y ∈ (chartAt H c).source
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy
  have hc := (continuousOn_component_manifold I c b i hcg).comp (continuousOn_extChartAt_symm c) hbase
  exact hc.congr fun y hy ↦ fderivWithin_chart_eq_component I c b i hcg.1 hy

/-- Original derivatives have finite Haar L2 norm on every compact subset of
the full chart target; no finite derivative norm is supplied as a hypothesis. -/
theorem memLp (c : M) (i : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    MemLp (fun y ↦ fderivWithin ℝ (f ∘ (extChartAt I c).symm) (range I) y (b i)) 2 (μ.restrict K) := by
  have hc := (continuousOn I b c i hf).mono hKT
  apply (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable hK.measurableSet)).2
  exact (hc.norm.pow 2).integrableOn_compact hK

/-- The actual dense energy tests satisfy the derivative L2 input of the
localized boundary convergence theorem on every compact chart buffer. -/
theorem test (ν : Measure M) (c : M) (i : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) (u : DirichletEnergySeminorm.Test I ν) :
    MemLp (fun y ↦ fderivWithin ℝ (DirichletEnergySeminorm.fn I ν u ∘ (extChartAt I c).symm)
      (range I) y (b i)) 2 (μ.restrict K) :=
  memLp I μ b c i hK hKT (show ↥(DirichletEnergyTests.tests I) from u).property.1

end SteklovLean.EnergyChartDerivativeMemLp

/-- info: 'SteklovLean.EnergyChartDerivativeMemLp.continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyChartDerivativeMemLp.continuousOn

/-- info: 'SteklovLean.EnergyChartDerivativeMemLp.memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyChartDerivativeMemLp.memLp

/-- info: 'SteklovLean.EnergyChartDerivativeMemLp.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyChartDerivativeMemLp.test
