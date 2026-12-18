module

public import SteklovLean.WeakCovectorPairing
public import SteklovLean.CompactWeightedL2
public import SteklovLean.DirichletEnergyCompletion
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-!
# First-order loads on the original Dirichlet energy completion

The load is the actual physical pairing of a finite-energy weak differential
with the gradient of a zero-boundary test. Its bound uses only first derivatives.
Riesz therefore constructs the energy correction without an L2 Laplacian bound.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.EnergyGradientLoad
open DirichletEnergySeminorm WeakFirstChartSemantics

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

local notation "ν" => Pointwise.riemannianMeasure (M := M) I μ b
variable [IsFiniteMeasureOnCompacts (Pointwise.riemannianMeasure (M := M) I μ b)]

variable {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
  (hf : HasWeakDifferential I μ b f G)
  (hG : MemLp (fun p ↦ ‖G p‖) 2 (Pointwise.riemannianMeasure (M := M) I μ b))

include hf hG

/-- The first-order physical load is integrable for every original test. -/
theorem integrable_test (v : Test I ν) :
    Integrable (fun p ↦ G p (ContGrad.grad I (fn I ν v) p)) ν := by
  have hv := WeakW12Classical.hasWeakDifferential_of_contMDiff I μ b
    ((regular I ν v).of_le (by norm_num))
  have hm := WeakCovectorPairing.measurable I μ b hf hv 1
  rw [withDensity_one] at hm
  exact (hG.integrable_mul (memLp_df I ν v)).mono' hm
    (Eventually.of_forall fun p ↦ by
      simpa only [Pi.mul_apply, ContGrad.norm_grad] using
        (G p).le_opNorm (ContGrad.grad I (fn I ν v) p))

/-- Cauchy--Schwarz has constant one in the original energy seminorm. -/
theorem norm_integral_test_le (v : Test I ν) :
    ‖∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν‖ ≤
      (eLpNorm (fun p ↦ ‖G p‖) 2 ν).toReal * ‖v‖ := by
  calc
    _ ≤ ∫ p, ‖G p (ContGrad.grad I (fn I ν v) p)‖ ∂ν :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ p, ‖G p‖ * Pointwise.dfNorm I (fn I ν v) p ∂ν :=
      integral_mono (integrable_test I μ b hf hG v).norm
        (hG.integrable_mul (memLp_df I ν v)) (fun p ↦ by
          simpa only [ContGrad.norm_grad] using (G p).le_opNorm (ContGrad.grad I (fn I ν v) p))
    _ ≤ _ := CompactWeightedL2.integral_mul_le_terms ν hG (memLp_df I ν v)

/-- The load on the original tests, with their homogeneous energy topology. -/
def testLoad : Test I ν →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν
      map_add' := by
        intro u v
        change (∫ p, G p (ContGrad.grad I (fn I ν u + fn I ν v) p) ∂ν) = _
        simp_rw [ContGrad.grad_add I ((regular I ν u).mdifferentiable (by norm_num))
          ((regular I ν v).mdifferentiable (by norm_num)), map_add]
        exact integral_add (integrable_test I μ b hf hG u) (integrable_test I μ b hf hG v)
      map_smul' := by
        intro c v
        change (∫ p, G p (ContGrad.grad I (c • fn I ν v) p) ∂ν) = c * _
        simp_rw [ContGrad.grad_smul I c ((regular I ν v).mdifferentiable (by norm_num)),
          map_smul, smul_eq_mul]
        exact integral_const_mul c _ }
    (eLpNorm (fun p ↦ ‖G p‖) 2 ν).toReal
    (norm_integral_test_le I μ b hf hG)

/-- The same physical load extended from the dense original tests. -/
def load : DirichletEnergyCompletion.Space I ν →L[ℝ] ℝ :=
  (testLoad I μ b hf hG).fromCompletion

theorem load_coe (v : Test I ν) :
    load I μ b hf hG (v : DirichletEnergyCompletion.Space I ν) =
      ∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν :=
  ContinuousLinearMap.fromCompletion_apply_coe (testLoad I μ b hf hG) v

theorem norm_load_apply_le (w : DirichletEnergyCompletion.Space I ν) :
    ‖load I μ b hf hG w‖ ≤ (eLpNorm (fun p ↦ ‖G p‖) 2 ν).toReal * ‖w‖ := by
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih v =>
    rw [load_coe, UniformSpace.Completion.norm_coe]
    exact norm_integral_test_le I μ b hf hG v

theorem norm_load_le :
    ‖load I μ b hf hG‖ ≤ (eLpNorm (fun p ↦ ‖G p‖) 2 ν).toReal :=
  (load I μ b hf hG).opNorm_le_bound ENNReal.toReal_nonneg
    (norm_load_apply_le I μ b hf hG)

/-- Subtracting this zero-boundary energy vector cancels the weak Laplacian
of the input field. The sign is fixed by `correction_pairing`. -/
def correction : DirichletEnergyCompletion.Space I ν :=
  (InnerProductSpace.toDual ℝ (DirichletEnergyCompletion.Space I ν)).symm
    (load I μ b hf hG)

theorem correction_pairing (v : Test I ν) :
    inner ℝ (correction I μ b hf hG) (v : DirichletEnergyCompletion.Space I ν) =
      ∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν := by
  rw [correction, InnerProductSpace.toDual_symm_apply, load_coe]

theorem norm_correction_le :
    ‖correction I μ b hf hG‖ ≤ (eLpNorm (fun p ↦ ‖G p‖) 2 ν).toReal := by
  rw [correction, LinearIsometryEquiv.norm_map]
  exact norm_load_le I μ b hf hG

/-- The equation on the original tests determines the energy correction uniquely. -/
theorem correction_unique (w : DirichletEnergyCompletion.Space I ν)
    (hw : ∀ v : Test I ν, inner ℝ w (v : DirichletEnergyCompletion.Space I ν) =
      ∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν) :
    w = correction I μ b hf hG := by
  apply (InnerProductSpace.toDual ℝ (DirichletEnergyCompletion.Space I ν)).injective
  apply ContinuousLinearMap.ext
  intro z
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v => exact (hw v).trans (correction_pairing I μ b hf hG v).symm

/-- Corrections are stable in the genuine first-order energy. In particular,
energy-Cauchy lifts yield energy-Cauchy corrections without second derivatives. -/
theorem norm_correction_sub_le {f' : M → ℝ}
    {G' : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hf' : HasWeakDifferential I μ b f' G')
    (hG' : MemLp (fun p ↦ ‖G' p‖) 2 ν) :
    ‖correction I μ b hf hG - correction I μ b hf' hG'‖ ≤
      (eLpNorm (fun p ↦ ‖G p - G' p‖) 2 ν).toReal := by
  have hsub : HasWeakDifferential I μ b (f - f') (G - G') := by
    have hn : (-1 : ℝ) • G' = -G' := by
      funext p
      exact neg_one_smul ℝ (G' p)
    simpa only [hn, neg_one_smul, sub_eq_add_neg] using
      hf.add I μ b (hf'.smul I μ b (-1))
  have hm := hsub.norm_measurable I μ b 1
  rw [withDensity_one] at hm
  have hd : MemLp (fun p ↦ ‖(G - G') p‖) 2 ν := by
    apply (hG.add hG').of_le hm
    filter_upwards [] with p
    change ‖‖G p - G' p‖‖ ≤ ‖‖G p‖ + ‖G' p‖‖
    rw [Real.norm_of_nonneg (norm_nonneg (G p - G' p)),
      Real.norm_of_nonneg (add_nonneg (norm_nonneg (G p)) (norm_nonneg (G' p)))]
    exact norm_sub_le (G p) (G' p)
  have he : correction I μ b hf hG - correction I μ b hf' hG' =
      correction I μ b hsub hd := by
    apply correction_unique I μ b hsub hd
    intro v
    rw [inner_sub_left, correction_pairing, correction_pairing,
      ← integral_sub (integrable_test I μ b hf hG v) (integrable_test I μ b hf' hG' v)]
    rfl
  rw [he]
  exact norm_correction_le I μ b hsub hd

end SteklovLean.EnergyGradientLoad

/-- info: 'SteklovLean.EnergyGradientLoad.integrable_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyGradientLoad.integrable_test

/-- info: 'SteklovLean.EnergyGradientLoad.norm_integral_test_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyGradientLoad.norm_integral_test_le

/-- info: 'SteklovLean.EnergyGradientLoad.testLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyGradientLoad.testLoad

/-- info: 'SteklovLean.EnergyGradientLoad.load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyGradientLoad.load

/-- info: 'SteklovLean.EnergyGradientLoad.load_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyGradientLoad.load_coe

/-- info: 'SteklovLean.EnergyGradientLoad.norm_load_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyGradientLoad.norm_load_apply_le

/-- info: 'SteklovLean.EnergyGradientLoad.norm_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyGradientLoad.norm_load_le

/-- info: 'SteklovLean.EnergyGradientLoad.correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyGradientLoad.correction

/-- info: 'SteklovLean.EnergyGradientLoad.correction_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyGradientLoad.correction_pairing

/-- info: 'SteklovLean.EnergyGradientLoad.norm_correction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyGradientLoad.norm_correction_le

/-- info: 'SteklovLean.EnergyGradientLoad.correction_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyGradientLoad.correction_unique

/-- info: 'SteklovLean.EnergyGradientLoad.norm_correction_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyGradientLoad.norm_correction_sub_le
