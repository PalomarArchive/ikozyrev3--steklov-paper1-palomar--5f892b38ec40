module

public import SteklovLean.RobinEnergySeminorm
public import SteklovLean.EnergyL2Pairing

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergyCompletion
open RobinEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Completion in the gradient-plus-boundary energy uniformity of the separate test type. -/
abbrev Space := UniformSpace.Completion (Test I μ ν)

theorem parallelogram (u v : Space I μ ν) :
    ‖u+v‖*‖u+v‖ + ‖u-v‖*‖u-v‖ = 2*(‖u‖*‖u‖ + ‖v‖*‖v‖) := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [← UniformSpace.Completion.coe_add, ← UniformSpace.Completion.coe_sub,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact RobinEnergySeminorm.parallelogram I μ ν a b

instance instInnerProductSpace : InnerProductSpace ℝ (Space I μ ν) := InnerProductSpace.ofNorm ℝ (parallelogram I μ ν)

/-- The dense original tests retain exactly their physical energy in the completion. -/
theorem norm_coe_sq (u : Test I μ ν) :
    ‖(u : Space I μ ν)‖^2 =
      (∫ x, ‖ContGrad.grad I (fn I μ ν u) x‖^2 ∂μ) + ∫ x, (fn I μ ν u x)^2 ∂ν := by
  rw [UniformSpace.Completion.norm_coe]
  exact RobinEnergySeminorm.norm_sq I μ ν u

theorem dense_tests : DenseRange (fun u : Test I μ ν ↦ (u : Space I μ ν)) :=
  UniformSpace.Completion.denseRange_coe

theorem complete : CompleteSpace (Space I μ ν) := inferInstance

/-- Continuous extension of the actual boundary values of the dense tests. -/
def boundary : Space I μ ν →L[ℝ] Lp ℝ 2 ν :=
  ((RobinEnergySeminorm.trace I μ ν).mkContinuous 1
    (fun u ↦ by simpa only [one_mul] using norm_trace_le I μ ν u)).fromCompletion

theorem boundary_coe (u : Test I μ ν) : boundary I μ ν u = RobinEnergySeminorm.trace I μ ν u :=
  ContinuousLinearMap.fromCompletion_apply_coe _ u

theorem boundary_coe_ae (u : Test I μ ν) : boundary I μ ν u =ᵐ[ν] fn I μ ν u := by
  rw [boundary_coe]
  exact trace_ae I μ ν u

theorem norm_boundary_le (u : Space I μ ν) : ‖boundary I μ ν u‖ ≤ ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih u =>
    rw [boundary_coe, UniformSpace.Completion.norm_coe]
    exact norm_trace_le I μ ν u

/-- Every actual L2 boundary load has a unique vector in the Robin energy
completion. Identification of its weak differential and its conormal equation
is a subsequent geometric step, not a hypothesis of this construction. -/
theorem exists_unique_boundary_load (ρ : M → ℝ) (hρ : MemLp ρ 2 ν) :
    ∃! u : Space I μ ν, ∀ v : Space I μ ν,
      inner ℝ u v = ∫ x, ρ x * (boundary I μ ν v : M → ℝ) x ∂ν :=
  EnergyL2Pairing.exists_unique ν (boundary I μ ν) ρ hρ

end SteklovLean.RobinEnergyCompletion


/-- info: 'SteklovLean.RobinEnergyCompletion.Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompletion.Space

/-- info: 'SteklovLean.RobinEnergyCompletion.parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompletion.parallelogram

/-- info: 'SteklovLean.RobinEnergyCompletion.instInnerProductSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompletion.instInnerProductSpace

/-- info: 'SteklovLean.RobinEnergyCompletion.norm_coe_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompletion.norm_coe_sq

/-- info: 'SteklovLean.RobinEnergyCompletion.dense_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompletion.dense_tests

/-- info: 'SteklovLean.RobinEnergyCompletion.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompletion.complete

/-- info: 'SteklovLean.RobinEnergyCompletion.boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompletion.boundary

/-- info: 'SteklovLean.RobinEnergyCompletion.boundary_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompletion.boundary_coe

/-- info: 'SteklovLean.RobinEnergyCompletion.boundary_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompletion.boundary_coe_ae

/-- info: 'SteklovLean.RobinEnergyCompletion.norm_boundary_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompletion.norm_boundary_le

/-- info: 'SteklovLean.RobinEnergyCompletion.exists_unique_boundary_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompletion.exists_unique_boundary_load
