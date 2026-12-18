module

public import SteklovLean.IntrinsicL2NormLimit
public import SteklovLean.DirichletEnergyCompletion
public import SteklovLean.EnergyDifferentialLimit
public import Mathlib.Topology.Sequences
public import SteklovLean.WeakW12FieldLimits

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.EnergyDifferentialNorm
open DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Any intrinsic L2 limit of tests approximating w has exactly the energy
norm of w. No norm identification premise is assumed. -/
theorem norm_eq {u : ℕ → Test I μ} {w : DirichletEnergyCompletion.Space I μ}
    (hu : Tendsto (fun n ↦ (u n : DirichletEnergyCompletion.Space I μ)) atTop (𝓝 w))
    (G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hG : MemLp (fun x ↦ ‖G x‖) 2 μ)
    (hd : ∀ n, MemLp (fun x ↦ ‖mvfderiv I (fn I μ (u n)) x - G x‖) 2 μ)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖mvfderiv I (fn I μ (u n)) x - G x‖) 2 μ).toReal)
      atTop (𝓝 0)) :
    ‖w‖ = (eLpNorm (fun x ↦ ‖G x‖) 2 μ).toReal := by
  have h := IntrinsicL2NormLimit.tendsto μ (fun n x ↦ mvfderiv I (fn I μ (u n)) x) G
    (fun n ↦ memLp_df I μ (u n)) hG hd ht
  change Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 _) at h
  have hw := hu.norm
  simp only [UniformSpace.Completion.norm_coe] at hw
  exact tendsto_nhds_unique hw h

/-- The original completion norm squared equals the integral of the squared
intrinsic covector norm for every L2 differential limit. -/
theorem energy_eq {u : ℕ → Test I μ} {w : DirichletEnergyCompletion.Space I μ}
    (hu : Tendsto (fun n ↦ (u n : DirichletEnergyCompletion.Space I μ)) atTop (𝓝 w))
    (G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hG : MemLp (fun x ↦ ‖G x‖) 2 μ)
    (hd : ∀ n, MemLp (fun x ↦ ‖mvfderiv I (fn I μ (u n)) x - G x‖) 2 μ)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖mvfderiv I (fn I μ (u n)) x - G x‖) 2 μ).toReal)
      atTop (𝓝 0)) :
    ‖w‖^2 = ∫ x, ‖G x‖^2 ∂μ := by
  rw [norm_eq I μ hu G hG hd ht]
  exact MS.eLpNorm_toReal_sq hG

end SteklovLean.EnergyDifferentialNorm

/-- info: 'SteklovLean.EnergyDifferentialNorm.norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyDifferentialNorm.norm_eq

/-- info: 'SteklovLean.EnergyDifferentialNorm.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyDifferentialNorm.energy_eq
