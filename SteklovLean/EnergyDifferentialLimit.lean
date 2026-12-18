module

public import SteklovLean.DirichletEnergySeminorm
public import SteklovLean.WeakW12FieldLimits

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.EnergyDifferentialLimit
open DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Differences of actual test differentials have exactly the energy control. -/
theorem norm_sub (u v : Test I μ) (x : M) :
    ‖mvfderiv I (fn I μ u) x - mvfderiv I (fn I μ v) x‖ =
      Pointwise.dfNorm I (fn I μ (u-v)) x := by
  change _ = ‖mvfderiv I (fn I μ u - fn I μ v) x‖
  rw [mvfderiv_sub (((regular I μ u).mdifferentiable (by norm_num)) x)
    (((regular I μ v).mdifferentiable (by norm_num)) x)]

theorem eLpNorm_sub (u v : Test I μ) :
    eLpNorm (fun x ↦ ‖mvfderiv I (fn I μ u) x - mvfderiv I (fn I μ v) x‖) 2 μ =
      ENNReal.ofReal (dist u v) := by
  simp_rw [norm_sub]
  rw [dist_eq_norm]
  change eLpNorm (Pointwise.dfNorm I (fn I μ (u-v))) 2 μ =
    ENNReal.ofReal (eLpNorm (Pointwise.dfNorm I (fn I μ (u-v))) 2 μ).toReal
  exact (ENNReal.ofReal_toReal (memLp_df I μ (u-v)).eLpNorm_ne_top).symm

/-- Energy-Cauchy original tests have an intrinsic covector limit with finite
energy; the entire sequence converges in L2 norm, with an ae convergent subsequence.
The weak derivative identity for the scalar limit is not part of this theorem. -/
theorem exists_limit {u : ℕ → Test I μ} (hu : CauchySeq u) :
    ∃ (a : ℕ → ℕ) (G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ),
      StrictMono a ∧
      (∀ᵐ x ∂μ, Tendsto (fun k ↦ mvfderiv I (fn I μ (u (a k))) x) atTop (𝓝 (G x))) ∧
      MemLp (fun x ↦ ‖G x‖) 2 μ ∧
      (∀ n, MemLp (fun x ↦ ‖mvfderiv I (fn I μ (u n)) x - G x‖) 2 μ) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖mvfderiv I (fn I μ (u n)) x - G x‖) 2 μ).toReal)
        atTop (𝓝 0) := by
  obtain ⟨a, ha, hb⟩ := Metric.exists_subseq_bounded_of_cauchySeq u hu
    (fun k ↦ (1 / 2 : ℝ)^k) (fun k ↦ pow_pos (by norm_num) k)
  let d := fun k x ↦ ‖mvfderiv I (fn I μ (u (a k))) x -
    mvfderiv I (fn I μ (u (a (k+1)))) x‖
  have hmem (m n : ℕ) :
      MemLp (fun x ↦ ‖mvfderiv I (fn I μ (u m)) x - mvfderiv I (fn I μ (u n)) x‖) 2 μ := by
    simp_rw [norm_sub]
    exact memLp_df I μ (u m - u n)
  have hsum : ∑' k, eLpNorm (d k) 2 μ ≠ ⊤ := by
    apply InvariantFieldLimits.tsum_eLpNorm_ne_top_of_half_bounds
    intro k
    rw [eLpNorm_sub]
    apply ENNReal.ofReal_le_ofReal
    have hk := hb k (a (k+1)) (ha.monotone (Nat.le_succ k))
    simpa only [dist_comm] using hk.le
  have hdist (k : ℕ) : ∀ᵐ x ∂μ,
      dist (mvfderiv I (fn I μ (u (a k))) x)
        (mvfderiv I (fn I μ (u (a (k+1)))) x) ≤ d k x := by
    exact Filter.Eventually.of_forall (fun x ↦
      (dist_eq_norm (mvfderiv I (fn I μ (u (a k))) x)
        (mvfderiv I (fn I μ (u (a (k+1)))) x)).le)
  obtain ⟨G, hG⟩ := InvariantFieldLimits.exists_ae_fibre_limit_of_summable_control μ
    (fun k x ↦ mvfderiv I (fn I μ (u (a k))) x) d
    (fun k ↦ (hmem (a k) (a (k+1))).aestronglyMeasurable)
    hdist hsum
  have H := WeakW12FieldLimits.norm_memLp_and_tendsto_of_dependent_cauchy_control μ hu
    (fun n x ↦ mvfderiv I (fn I μ (u n)) x) G ha hG
    (fun n ↦ memLp_df I μ (u n)) hmem (fun m n ↦ (eLpNorm_sub I μ (u m) (u n)).le)
  exact ⟨a, G, ha, hG, H⟩

end SteklovLean.EnergyDifferentialLimit

/-- info: 'SteklovLean.EnergyDifferentialLimit.norm_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyDifferentialLimit.norm_sub

/-- info: 'SteklovLean.EnergyDifferentialLimit.eLpNorm_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyDifferentialLimit.eLpNorm_sub

/-- info: 'SteklovLean.EnergyDifferentialLimit.exists_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyDifferentialLimit.exists_limit
