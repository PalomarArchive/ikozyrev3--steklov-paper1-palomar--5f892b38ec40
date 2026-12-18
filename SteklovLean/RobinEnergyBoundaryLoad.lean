module

public import SteklovLean.RobinEnergyCompletion

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergyBoundaryLoad
open RobinEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The boundary load determines a unique energy vector already by pairing with
the original, unrestricted C2 tests. Its energy norm is at most the L2 load norm. -/
theorem exists_unique_test_load (ρ : M → ℝ) (hρ : MemLp ρ 2 ν) :
    ∃ w : RobinEnergyCompletion.Space I μ ν,
      (∀ v : Test I μ ν, inner ℝ w (v : RobinEnergyCompletion.Space I μ ν) =
        ∫ x, ρ x * fn I μ ν v x ∂ν) ∧
      (∀ z : RobinEnergyCompletion.Space I μ ν,
        (∀ v : Test I μ ν, inner ℝ z (v : RobinEnergyCompletion.Space I μ ν) =
          ∫ x, ρ x * fn I μ ν v x ∂ν) → z = w) ∧
      ‖w‖ ≤ ‖hρ.toLp ρ‖ ∧
      ‖w‖^2 = ∫ x, ρ x * (RobinEnergyCompletion.boundary I μ ν w : M → ℝ) x ∂ν := by
  obtain ⟨w,hw,_⟩ := RobinEnergyCompletion.exists_unique_boundary_load I μ ν ρ hρ
  have htest (v : Test I μ ν) : inner ℝ w (v : RobinEnergyCompletion.Space I μ ν) =
      ∫ x, ρ x * fn I μ ν v x ∂ν := by
    rw [hw]
    apply integral_congr_ae
    filter_upwards [RobinEnergyCompletion.boundary_coe_ae I μ ν v] with x hx
    rw [hx]
  refine ⟨w,htest,?_,?_,?_⟩
  · intro z hz
    exact (RobinEnergyCompletion.dense_tests I μ ν).eq_of_inner_left ℝ
      (fun v ↦ (hz v).trans (htest v).symm)
  · have he : ‖w‖^2 = inner ℝ (hρ.toLp ρ) (RobinEnergyCompletion.boundary I μ ν w) := by
      rw [← real_inner_self_eq_norm_sq, hw]
      exact (EnergyL2Pairing.load_eq_integral ν (RobinEnergyCompletion.boundary I μ ν) ρ hρ w).symm
    have hb : ‖w‖^2 ≤ ‖hρ.toLp ρ‖ * ‖w‖ := by
      rw [he]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (RobinEnergyCompletion.norm_boundary_le I μ ν w) (norm_nonneg _))
    by_cases hz : ‖w‖ = 0
    · rw [hz]
      exact norm_nonneg _
    · have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      nlinarith
  · simpa only [real_inner_self_eq_norm_sq] using hw w

end SteklovLean.RobinEnergyBoundaryLoad

/-- info: 'SteklovLean.RobinEnergyBoundaryLoad.exists_unique_test_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyBoundaryLoad.exists_unique_test_load
