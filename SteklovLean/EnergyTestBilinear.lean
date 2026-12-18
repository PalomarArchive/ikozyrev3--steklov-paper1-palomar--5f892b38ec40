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
namespace SteklovLean.EnergyTestBilinear
open DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The physical bilinear energy density of two original tests is integrable,
including when the surface has infinite volume. -/
theorem integrable (u v : Test I μ) :
    Integrable (fun x ↦ inner ℝ (ContGrad.grad I (fn I μ u) x)
      (ContGrad.grad I (fn I μ v) x)) μ := by
  have hi (w : Test I μ) : Integrable (fun x ↦ ‖ContGrad.grad I (fn I μ w) x‖^2) μ := by
    simpa only [ContGrad.norm_grad] using (memLp_df I μ w).integrable_sq
  have hs : Integrable (fun x ↦ (‖ContGrad.grad I (fn I μ (u+v)) x‖^2 -
      ‖ContGrad.grad I (fn I μ u) x‖^2 - ‖ContGrad.grad I (fn I μ v) x‖^2) / 2) μ :=
    (((hi (u+v)).sub (hi u)).sub (hi v)).div_const 2
  apply hs.congr
  filter_upwards [] with x
  have ha := ContGrad.grad_add I ((regular I μ u).mdifferentiable (by norm_num))
    ((regular I μ v).mdifferentiable (by norm_num)) x
  change ContGrad.grad I (fn I μ (u+v)) x = _ at ha
  rw [ha, real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  simp only [pow_two]

/-- The completion inner product of original tests is the physical bilinear
Dirichlet integral. This identifies the dense bilinear form, not just its diagonal. -/
theorem inner_coe (u v : Test I μ) :
    inner ℝ (u : DirichletEnergyCompletion.Space I μ)
      (v : DirichletEnergyCompletion.Space I μ) =
      ∫ x, inner ℝ (ContGrad.grad I (fn I μ u) x)
        (ContGrad.grad I (fn I μ v) x) ∂μ := by
  have hi (w : Test I μ) : Integrable (fun x ↦ ‖ContGrad.grad I (fn I μ w) x‖^2) μ := by
    simpa only [ContGrad.norm_grad] using (memLp_df I μ w).integrable_sq
  have ha (x : M) : ContGrad.grad I (fn I μ (u+v)) x =
      ContGrad.grad I (fn I μ u) x + ContGrad.grad I (fn I μ v) x :=
    ContGrad.grad_add I ((regular I μ u).mdifferentiable (by norm_num))
      ((regular I μ v).mdifferentiable (by norm_num)) x
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  simp only [← pow_two, ← UniformSpace.Completion.coe_add,
    DirichletEnergyCompletion.norm_coe_sq]
  have hs : Integrable (fun x ↦ ‖ContGrad.grad I (fn I μ (u+v)) x‖^2 -
      ‖ContGrad.grad I (fn I μ u) x‖^2) μ := (hi (u+v)).sub (hi u)
  rw [← integral_sub (hi (u+v)) (hi u), ← integral_sub hs (hi v), ← integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    rw [ha, real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
    simp only [pow_two]

end SteklovLean.EnergyTestBilinear

/-- info: 'SteklovLean.EnergyTestBilinear.inner_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyTestBilinear.inner_coe

/-- info: 'SteklovLean.EnergyTestBilinear.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyTestBilinear.integrable
