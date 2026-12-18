module

public import SteklovLean.DirichletEnergyCompletion
public import SteklovLean.RobinEnergyCompletion
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.DirichletToRobinEnergy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- Forgetting the zero boundary condition retains the literal scalar test. -/
def testMap : DirichletEnergySeminorm.Test I μ →ₗ[ℝ] RobinEnergySeminorm.Test I μ ν where
  toFun u := ⟨DirichletEnergySeminorm.fn I μ u,
    DirichletEnergySeminorm.regular I μ u, DirichletEnergySeminorm.compact I μ u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fn_testMap (u : DirichletEnergySeminorm.Test I μ) :
    RobinEnergySeminorm.fn I μ ν (testMap I μ ν u) = DirichletEnergySeminorm.fn I μ u := rfl

variable (hν : ∀ᵐ p ∂ν, p ∈ (I).boundary M)

include hν

/-- The actual boundary measure annihilates every original zero-boundary test. -/
theorem test_zero_ae (u : DirichletEnergySeminorm.Test I μ) :
    DirichletEnergySeminorm.fn I μ u =ᵐ[ν] 0 := by
  filter_upwards [hν] with p hp
  exact (show ↥(DirichletEnergyTests.tests I) from u).property.2.2 p hp

/-- On these same tests the Robin norm is precisely the old Dirichlet norm. -/
theorem norm_testMap (u : DirichletEnergySeminorm.Test I μ) :
    ‖testMap I μ ν u‖ = ‖u‖ := by
  have hz : (∫ p, (DirichletEnergySeminorm.fn I μ u p)^2 ∂ν) = 0 := by
    calc
      _ = ∫ _ : M, (0 : ℝ) ∂ν := integral_congr_ae (by
        filter_upwards [test_zero_ae I μ ν hν u] with p hp
        simp only [Pi.zero_apply] at hp
        rw [hp, zero_pow (by decide : 2 ≠ 0)])
      _ = 0 := integral_zero _ _
  have hs : ‖testMap I μ ν u‖^2 = ‖u‖^2 := by
    rw [RobinEnergySeminorm.norm_sq, fn_testMap, hz, add_zero,
      DirichletEnergySeminorm.norm_sq]
  nlinarith [norm_nonneg (testMap I μ ν u), norm_nonneg u]

/-- The canonical isometric inclusion of the old energy completion in the
Robin completion. No new scalar representative or weak solution is selected. -/
def inclusion : DirichletEnergyCompletion.Space I μ →L[ℝ] RobinEnergyCompletion.Space I μ ν :=
  ((UniformSpace.Completion.toComplL : RobinEnergySeminorm.Test I μ ν →L[ℝ]
      RobinEnergyCompletion.Space I μ ν).comp
    ((testMap I μ ν).mkContinuous 1 (fun u ↦ by
      simpa only [one_mul] using (norm_testMap I μ ν hν u).le))).fromCompletion

theorem inclusion_coe (u : DirichletEnergySeminorm.Test I μ) :
    inclusion I μ ν hν (u : DirichletEnergyCompletion.Space I μ) =
      (testMap I μ ν u : RobinEnergyCompletion.Space I μ ν) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ u

theorem norm_inclusion (w : DirichletEnergyCompletion.Space I μ) :
    ‖inclusion I μ ν hν w‖ = ‖w‖ := by
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u => rw [inclusion_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, norm_testMap I μ ν hν]

def isometry : DirichletEnergyCompletion.Space I μ →ₗᵢ[ℝ] RobinEnergyCompletion.Space I μ ν where
  toLinearMap := (inclusion I μ ν hν).toLinearMap
  norm_map' := norm_inclusion I μ ν hν

theorem inclusion_injective : Function.Injective (inclusion I μ ν hν) :=
  (isometry I μ ν hν).injective

theorem isClosed_range : IsClosed (range (inclusion I μ ν hν)) :=
  (isometry I μ ν hν).isometry.isClosedEmbedding.isClosed_range

/-- The old Dirichlet completion really has zero Robin boundary reading. -/
theorem boundary_inclusion (w : DirichletEnergyCompletion.Space I μ) :
    RobinEnergyCompletion.boundary I μ ν (inclusion I μ ν hν w) = 0 := by
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_const
  | ih u =>
    rw [inclusion_coe]
    apply Lp.ext
    filter_upwards [RobinEnergyCompletion.boundary_coe_ae I μ ν (testMap I μ ν u),
      test_zero_ae I μ ν hν u, Lp.coeFn_zero ℝ 2 ν] with p hp hz hzero
    exact hp.trans (hz.trans hzero.symm)

/-- The adjoint retracts the included Dirichlet completion exactly. -/
theorem adjoint_inclusion (w : DirichletEnergyCompletion.Space I μ) :
    (inclusion I μ ν hν).adjoint (inclusion I μ ν hν w) = w := by
  have h := (inclusion I μ ν hν).norm_map_iff_adjoint_comp_self.mp
    (norm_inclusion I μ ν hν)
  exact congrArg (fun T : DirichletEnergyCompletion.Space I μ →L[ℝ]
    DirichletEnergyCompletion.Space I μ ↦ T w) h

end SteklovLean.DirichletToRobinEnergy

/-- info: 'SteklovLean.DirichletToRobinEnergy.testMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletToRobinEnergy.testMap

/-- info: 'SteklovLean.DirichletToRobinEnergy.fn_testMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletToRobinEnergy.fn_testMap

/-- info: 'SteklovLean.DirichletToRobinEnergy.test_zero_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletToRobinEnergy.test_zero_ae

/-- info: 'SteklovLean.DirichletToRobinEnergy.norm_testMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletToRobinEnergy.norm_testMap

/-- info: 'SteklovLean.DirichletToRobinEnergy.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletToRobinEnergy.inclusion

/-- info: 'SteklovLean.DirichletToRobinEnergy.inclusion_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletToRobinEnergy.inclusion_coe

/-- info: 'SteklovLean.DirichletToRobinEnergy.norm_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletToRobinEnergy.norm_inclusion

/-- info: 'SteklovLean.DirichletToRobinEnergy.isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletToRobinEnergy.isometry

/-- info: 'SteklovLean.DirichletToRobinEnergy.inclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletToRobinEnergy.inclusion_injective

/-- info: 'SteklovLean.DirichletToRobinEnergy.isClosed_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletToRobinEnergy.isClosed_range

/-- info: 'SteklovLean.DirichletToRobinEnergy.boundary_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletToRobinEnergy.boundary_inclusion

/-- info: 'SteklovLean.DirichletToRobinEnergy.adjoint_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletToRobinEnergy.adjoint_inclusion
