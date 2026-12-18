module

public import SteklovLean.RobinEnergyCompletion
public import SteklovLean.RobinEnergyDifferentialLimit
public import Mathlib.Topology.Sequences
public import SteklovLean.WeakW12FieldLimits

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergyCompletionDifferential
open RobinEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Every completion element is approximated by actual tests whose intrinsic
differentials converge in L2 to a finite-energy covector field. -/
theorem exists_approximation (w : RobinEnergyCompletion.Space I μ ν) :
    ∃ (u : ℕ → Test I μ ν) (G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ),
      Tendsto (fun n ↦ (u n : RobinEnergyCompletion.Space I μ ν)) atTop (𝓝 w) ∧
      MemLp (fun x ↦ ‖G x‖) 2 μ ∧
      (∀ n, MemLp (fun x ↦ ‖mvfderiv I (fn I μ ν (u n)) x - G x‖) 2 μ) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖mvfderiv I (fn I μ ν (u n)) x - G x‖) 2 μ).toReal)
        atTop (𝓝 0) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (RobinEnergyCompletion.dense_tests I μ ν w)
  choose u hu using hv
  have hcoe : Tendsto (fun n ↦ (u n : RobinEnergyCompletion.Space I μ ν)) atTop (𝓝 w) :=
    hlim.congr (fun n ↦ (hu n).symm)
  have hc : CauchySeq u := by
    have h := hcoe.cauchySeq
    rw [Metric.cauchySeq_iff] at h ⊢
    simpa only [UniformSpace.Completion.dist_eq] using h
  obtain ⟨a, G, ha, hG, hmem, hdiff, ht⟩ := RobinEnergyDifferentialLimit.exists_limit I μ ν hc
  exact ⟨u, G, hcoe, hmem, hdiff, ht⟩

end SteklovLean.RobinEnergyCompletionDifferential

/-- info: 'SteklovLean.RobinEnergyCompletionDifferential.exists_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompletionDifferential.exists_approximation
