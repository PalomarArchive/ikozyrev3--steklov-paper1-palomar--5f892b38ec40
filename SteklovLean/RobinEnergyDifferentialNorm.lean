module

public import SteklovLean.IntrinsicL2NormLimit
public import SteklovLean.RobinEnergyCompletion
public import SteklovLean.RobinEnergyDifferentialLimit
public import Mathlib.Topology.Sequences
public import SteklovLean.WeakW12FieldLimits

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergyDifferentialNorm
open RobinEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The exact norm of the completion retains both the intrinsic differential
energy and the boundary L2 mass. No identification is assumed of the weak trace. -/
theorem energy_eq {u : ℕ → Test I μ ν} {w : RobinEnergyCompletion.Space I μ ν}
    (hu : Tendsto (fun n ↦ (u n : RobinEnergyCompletion.Space I μ ν)) atTop (𝓝 w))
    (G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hG : MemLp (fun x ↦ ‖G x‖) 2 μ)
    (hd : ∀ n, MemLp (fun x ↦ ‖mvfderiv I (fn I μ ν (u n)) x - G x‖) 2 μ)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖mvfderiv I (fn I μ ν (u n)) x - G x‖)
      2 μ).toReal) atTop (𝓝 0)) :
    ‖w‖^2 = (∫ x, ‖G x‖^2 ∂μ) +
      ∫ x, ((RobinEnergyCompletion.boundary I μ ν w : M → ℝ) x)^2 ∂ν := by
  have hn (v : Test I μ ν) : ‖(v : RobinEnergyCompletion.Space I μ ν)‖^2 =
      (eLpNorm (Pointwise.dfNorm I (fn I μ ν v)) 2 μ).toReal^2 +
        ‖RobinEnergyCompletion.boundary I μ ν v‖^2 := by
    rw [RobinEnergyCompletion.norm_coe_sq, RobinEnergyCompletion.boundary_coe]
    change _ + _ = _ + ‖(memLp_trace I μ ν v).toLp (fn I μ ν v)‖^2
    rw [Lp.norm_toLp, MS.eLpNorm_toReal_sq (memLp_trace I μ ν v),
      MS.eLpNorm_toReal_sq (memLp_df I μ ν v)]
    simp only [ContGrad.norm_grad]
  have hg := IntrinsicL2NormLimit.tendsto μ (fun n x ↦ mvfderiv I (fn I μ ν (u n)) x) G
    (fun n ↦ memLp_df I μ ν (u n)) hG hd ht
  have hb := ((RobinEnergyCompletion.boundary I μ ν).continuous.tendsto w).comp hu
  have hs := (hg.pow 2).add (hb.norm.pow 2)
  have hl : Tendsto (fun n ↦ ‖(u n : RobinEnergyCompletion.Space I μ ν)‖^2) atTop
      (𝓝 ((eLpNorm (fun x ↦ ‖G x‖) 2 μ).toReal^2 + ‖RobinEnergyCompletion.boundary I μ ν w‖^2)) :=
    hs.congr (fun n ↦ (hn (u n)).symm)
  have he := tendsto_nhds_unique (hu.norm.pow 2) hl
  rw [MS.eLpNorm_toReal_sq hG, Lp.norm_def,
    MS.eLpNorm_toReal_sq (Lp.memLp (RobinEnergyCompletion.boundary I μ ν w))] at he
  exact he

end SteklovLean.RobinEnergyDifferentialNorm

/-- info: 'SteklovLean.RobinEnergyDifferentialNorm.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyDifferentialNorm.energy_eq
