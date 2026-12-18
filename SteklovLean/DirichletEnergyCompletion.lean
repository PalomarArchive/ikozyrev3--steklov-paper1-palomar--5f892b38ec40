module

public import SteklovLean.DirichletEnergySeminorm

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.DirichletEnergyCompletion
open DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Completion in the homogeneous energy uniformity of the separate test type. -/
abbrev Space := UniformSpace.Completion (Test I μ)

theorem parallelogram (u v : Space I μ) :
    ‖u+v‖*‖u+v‖ + ‖u-v‖*‖u-v‖ = 2*(‖u‖*‖u‖ + ‖v‖*‖v‖) := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [← UniformSpace.Completion.coe_add, ← UniformSpace.Completion.coe_sub,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact DirichletEnergySeminorm.parallelogram I μ a b

instance instInnerProductSpace : InnerProductSpace ℝ (Space I μ) := InnerProductSpace.ofNorm ℝ (parallelogram I μ)

/-- The dense original tests retain exactly their physical energy in the completion. -/
theorem norm_coe_sq (u : Test I μ) :
    ‖(u : Space I μ)‖^2 = ∫ x, ‖ContGrad.grad I (fn I μ u) x‖^2 ∂μ := by
  rw [UniformSpace.Completion.norm_coe]
  exact DirichletEnergySeminorm.norm_sq I μ u

theorem dense_tests : DenseRange (fun u : Test I μ ↦ (u : Space I μ)) :=
  UniformSpace.Completion.denseRange_coe

theorem complete : CompleteSpace (Space I μ) := inferInstance

end SteklovLean.DirichletEnergyCompletion

/-- info: 'SteklovLean.DirichletEnergyCompletion.Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergyCompletion.Space

/-- info: 'SteklovLean.DirichletEnergyCompletion.parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergyCompletion.parallelogram

/-- info: 'SteklovLean.DirichletEnergyCompletion.instInnerProductSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergyCompletion.instInnerProductSpace

/-- info: 'SteklovLean.DirichletEnergyCompletion.norm_coe_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergyCompletion.norm_coe_sq

/-- info: 'SteklovLean.DirichletEnergyCompletion.dense_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergyCompletion.dense_tests

/-- info: 'SteklovLean.DirichletEnergyCompletion.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergyCompletion.complete
