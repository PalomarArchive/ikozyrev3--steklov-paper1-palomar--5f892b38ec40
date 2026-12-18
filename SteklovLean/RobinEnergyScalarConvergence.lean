module

public import SteklovLean.RobinEnergyTestLocalL2

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergyScalarConvergence
open RobinEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Continuity of a genuine compact reading transfers convergence in energy
to local L2 convergence of the original scalar tests to any scalar representative. -/
theorem tendsto {K : Set M} (hK : IsCompact K)
    (T : RobinEnergyCompletion.Space I μ ν →L[ℝ] Lp ℝ 2 (μ.restrict K))
    (hT : ∀ u : Test I μ ν, T (u : RobinEnergyCompletion.Space I μ ν) =
      RobinEnergyTestLocalL2.reading I μ ν K hK u)
    {u : ℕ → Test I μ ν} {w : RobinEnergyCompletion.Space I μ ν}
    (hu : Tendsto (fun n ↦ (u n : RobinEnergyCompletion.Space I μ ν)) atTop (𝓝 w))
    (f : M → ℝ) (hf : f =ᵐ[μ.restrict K] (T w : M → ℝ)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ fn I μ ν (u n) x - f x) 2 (μ.restrict K)).toReal)
      atTop (𝓝 0) := by
  have ht := (T.continuous.tendsto w).comp hu
  have hd := tendsto_iff_dist_tendsto_zero.mp ht
  apply hd.congr
  intro n
  rw [Lp.dist_def]
  congr 1
  apply eLpNorm_congr_ae
  have hn : (T (u n : RobinEnergyCompletion.Space I μ ν) : M → ℝ) =ᵐ[μ.restrict K]
      fn I μ ν (u n) := by
    rw [hT]
    exact RobinEnergyTestLocalL2.reading_ae I μ ν K hK (u n)
  filter_upwards [hn, hf] with x hx hy
  change (T (u n : RobinEnergyCompletion.Space I μ ν) : M → ℝ) x - (T w : M → ℝ) x = _
  rw [hx, hy]

omit [T2Space M] in
/-- The same approximation converges to the actual completion boundary reading
in global boundary L2, without identifying it with a pointwise restriction. -/
theorem boundary_tendsto {u : ℕ → Test I μ ν} {w : RobinEnergyCompletion.Space I μ ν}
    (hu : Tendsto (fun n ↦ (u n : RobinEnergyCompletion.Space I μ ν)) atTop (𝓝 w)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ fn I μ ν (u n) x -
      (RobinEnergyCompletion.boundary I μ ν w : M → ℝ) x) 2 ν).toReal) atTop (𝓝 0) := by
  have ht := ((RobinEnergyCompletion.boundary I μ ν).continuous.tendsto w).comp hu
  have hd := tendsto_iff_dist_tendsto_zero.mp ht
  apply hd.congr
  intro n
  rw [Lp.dist_def]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [RobinEnergyCompletion.boundary_coe_ae I μ ν (u n)] with x hx
  change (RobinEnergyCompletion.boundary I μ ν (u n) : M → ℝ) x - _ = _
  rw [hx]

end SteklovLean.RobinEnergyScalarConvergence

/-- info: 'SteklovLean.RobinEnergyScalarConvergence.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyScalarConvergence.tendsto

/-- info: 'SteklovLean.RobinEnergyScalarConvergence.boundary_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyScalarConvergence.boundary_tendsto
