module

public import SteklovLean.EnergyTestLocalL2

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.EnergyScalarConvergence
open DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Continuity of a genuine compact reading transfers convergence in energy
to local L2 convergence of the original scalar tests to any scalar representative. -/
theorem tendsto {K : Set M} (hK : IsCompact K)
    (T : DirichletEnergyCompletion.Space I μ →L[ℝ] Lp ℝ 2 (μ.restrict K))
    (hT : ∀ u : Test I μ, T (u : DirichletEnergyCompletion.Space I μ) =
      EnergyTestLocalL2.reading I μ K hK u)
    {u : ℕ → Test I μ} {w : DirichletEnergyCompletion.Space I μ}
    (hu : Tendsto (fun n ↦ (u n : DirichletEnergyCompletion.Space I μ)) atTop (𝓝 w))
    (f : M → ℝ) (hf : f =ᵐ[μ.restrict K] (T w : M → ℝ)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ fn I μ (u n) x - f x) 2 (μ.restrict K)).toReal)
      atTop (𝓝 0) := by
  have ht := (T.continuous.tendsto w).comp hu
  have hd := tendsto_iff_dist_tendsto_zero.mp ht
  apply hd.congr
  intro n
  rw [Lp.dist_def]
  congr 1
  apply eLpNorm_congr_ae
  have hn : (T (u n : DirichletEnergyCompletion.Space I μ) : M → ℝ) =ᵐ[μ.restrict K]
      fn I μ (u n) := by
    rw [hT]
    exact EnergyTestLocalL2.reading_ae I μ K hK (u n)
  filter_upwards [hn, hf] with x hx hy
  change (T (u n : DirichletEnergyCompletion.Space I μ) : M → ℝ) x - (T w : M → ℝ) x = _
  rw [hx, hy]

end SteklovLean.EnergyScalarConvergence

/-- info: 'SteklovLean.EnergyScalarConvergence.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyScalarConvergence.tendsto
