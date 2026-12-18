module

public import SteklovLean.RobinEnergyCompletion

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergyTestBilinear
open RobinEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The physical bilinear energy density of two original tests is integrable,
including when the surface has infinite volume. -/
theorem integrable (u v : Test I μ ν) :
    Integrable (fun x ↦ inner ℝ (ContGrad.grad I (fn I μ ν u) x)
      (ContGrad.grad I (fn I μ ν v) x)) μ := by
  have hi (w : Test I μ ν) : Integrable (fun x ↦ ‖ContGrad.grad I (fn I μ ν w) x‖^2) μ := by
    simpa only [ContGrad.norm_grad] using (memLp_df I μ ν w).integrable_sq
  have hs : Integrable (fun x ↦ (‖ContGrad.grad I (fn I μ ν (u+v)) x‖^2 -
      ‖ContGrad.grad I (fn I μ ν u) x‖^2 - ‖ContGrad.grad I (fn I μ ν v) x‖^2) / 2) μ :=
    (((hi (u+v)).sub (hi u)).sub (hi v)).div_const 2
  apply hs.congr
  filter_upwards [] with x
  have ha := ContGrad.grad_add I ((regular I μ ν u).mdifferentiable (by norm_num))
    ((regular I μ ν v).mdifferentiable (by norm_num)) x
  change ContGrad.grad I (fn I μ ν (u+v)) x = _ at ha
  rw [ha, real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  simp only [pow_two]

/-- On the dense compact C2 tests, the completion inner product is exactly
physical gradient pairing plus the boundary L2 pairing. -/
theorem inner_coe (u v : Test I μ ν) :
    inner ℝ (u : RobinEnergyCompletion.Space I μ ν)
      (v : RobinEnergyCompletion.Space I μ ν) =
      (∫ x, inner ℝ (ContGrad.grad I (fn I μ ν u) x)
        (ContGrad.grad I (fn I μ ν v) x) ∂μ) +
      ∫ x, fn I μ ν u x * fn I μ ν v x ∂ν := by
  have hi (w : Test I μ ν) : Integrable (fun x ↦ ‖ContGrad.grad I (fn I μ ν w) x‖^2) μ := by
    simpa only [ContGrad.norm_grad] using (memLp_df I μ ν w).integrable_sq
  have ha (x : M) : ContGrad.grad I (fn I μ ν (u+v)) x =
      ContGrad.grad I (fn I μ ν u) x + ContGrad.grad I (fn I μ ν v) x :=
    ContGrad.grad_add I ((regular I μ ν u).mdifferentiable (by norm_num))
      ((regular I μ ν v).mdifferentiable (by norm_num)) x
  have hg : (∫ x, inner ℝ (ContGrad.grad I (fn I μ ν u) x)
      (ContGrad.grad I (fn I μ ν v) x) ∂μ) =
      ((∫ x, ‖ContGrad.grad I (fn I μ ν (u+v)) x‖^2 ∂μ) -
       (∫ x, ‖ContGrad.grad I (fn I μ ν u) x‖^2 ∂μ) -
       (∫ x, ‖ContGrad.grad I (fn I μ ν v) x‖^2 ∂μ)) / 2 := by
    have hs : Integrable (fun x ↦ ‖ContGrad.grad I (fn I μ ν (u+v)) x‖^2 -
        ‖ContGrad.grad I (fn I μ ν u) x‖^2) μ := (hi (u+v)).sub (hi u)
    rw [← integral_sub (hi (u+v)) (hi u),
      ← integral_sub hs (hi v), ← integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [ha, real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
      simp only [pow_two]
  have ht (w : Test I μ ν) : Integrable (fun x ↦ (fn I μ ν w x)^2) ν :=
    (memLp_trace I μ ν w).integrable_sq
  have hb : (∫ x, fn I μ ν u x * fn I μ ν v x ∂ν) =
      ((∫ x, (fn I μ ν (u+v) x)^2 ∂ν) - (∫ x, (fn I μ ν u x)^2 ∂ν) -
       (∫ x, (fn I μ ν v x)^2 ∂ν)) / 2 := by
    have hs : Integrable (fun x ↦ (fn I μ ν (u+v) x)^2 - (fn I μ ν u x)^2) ν :=
      (ht (u+v)).sub (ht u)
    rw [← integral_sub (ht (u+v)) (ht u),
      ← integral_sub hs (ht v), ← integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      change fn I μ ν u x * fn I μ ν v x =
        ((fn I μ ν u x + fn I μ ν v x)^2 - (fn I μ ν u x)^2 - (fn I μ ν v x)^2) / 2
      ring
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  simp only [← pow_two, ← UniformSpace.Completion.coe_add, RobinEnergyCompletion.norm_coe_sq]
  rw [hg,hb]
  ring

end SteklovLean.RobinEnergyTestBilinear

/-- info: 'SteklovLean.RobinEnergyTestBilinear.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyTestBilinear.integrable

/-- info: 'SteklovLean.RobinEnergyTestBilinear.inner_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyTestBilinear.inner_coe
