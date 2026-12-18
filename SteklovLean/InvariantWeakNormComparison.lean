module

public import SteklovLean.InvariantWeakW22

@[expose] public section

/-!
# Comparing the auxiliary graph norm with the paper's quadratic norm

The implemented graph norm is the sum of three L² norms. The paper uses the
square root of the sum of their squares. This module proves the exact energy
formula and both comparison estimates; it does not assert an inner product
instance for the auxiliary sum norm.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.InvariantWeakNormComparison

open GenuineWeakW22 InvariantWeakW22

theorem sqrt_sum_sq_le_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ≤ a + b + c := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

theorem sum_le_sqrt_three_mul_sqrt_sum_sq (a b c : ℝ) :
    a + b + c ≤ Real.sqrt 3 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- A finite real L² slot has exactly the usual integral-square energy. -/
theorem weakLpTerm_sq_eq_integral_sq {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (f : X → ℝ) (hf : MemLp f 2 ν) :
    weakLpTerm f ν ^ 2 = ∫ x, f x ^ 2 ∂ν := by
  calc
    weakLpTerm f ν ^ 2 = ‖hf.toLp f‖ ^ 2 := by rw [Lp.norm_toLp]; rfl
    _ = inner ℝ (hf.toLp f) (hf.toLp f) := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, (hf.toLp f x) ^ 2 ∂ν := by
      rw [L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = ∫ x, f x ^ 2 ∂ν := integral_congr_ae
      (hf.coeFn_toLp.mono (fun _ hx ↦ congrArg (fun a : ℝ ↦ a ^ 2) hx))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The paper's quadratic three-slot norm, evaluated on an actual weak representative. -/
def quadraticWeakNorm {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : InvariantWeakW22T I μ b rho δ hE A) : ℝ :=
  let r := InvariantWeakW22T.raw I μ b u
  Real.sqrt (weakLpTerm r.fn (MS.mu0 I μ b rho δ) ^ 2 +
    weakLpTerm (invariantGradientNorm I r) (MS.mu1 I μ b rho δ) ^ 2 +
    weakLpTerm (invariantHessianNorm I hE r) (MS.mu2 I μ b rho δ) ^ 2)

theorem quadraticWeakNorm_nonneg {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : InvariantWeakW22T I μ b rho δ hE A) :
    0 ≤ quadraticWeakNorm I μ b u := Real.sqrt_nonneg _

/-- Exact energy formula using the original three weighted measures. -/
theorem quadraticWeakNorm_eq_sqrt_integrals
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : InvariantWeakW22T I μ b rho δ hE A) :
    quadraticWeakNorm I μ b u = Real.sqrt
      ((∫ p, (InvariantWeakW22T.raw I μ b u).fn p ^ 2 ∂MS.mu0 I μ b rho δ) +
        (∫ p, invariantGradientNorm I (InvariantWeakW22T.raw I μ b u) p ^ 2 ∂MS.mu1 I μ b rho δ) +
        (∫ p, invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u) p ^ 2 ∂MS.mu2 I μ b rho δ)) := by
  unfold quadraticWeakNorm
  dsimp only
  rw [weakLpTerm_sq_eq_integral_sq _ _ (InvariantWeakW22T.data I μ b u).value_mem,
    weakLpTerm_sq_eq_integral_sq _ _ (InvariantWeakW22T.data I μ b u).gradient_mem,
    weakLpTerm_sq_eq_integral_sq _ _ (InvariantWeakW22T.data I μ b u).hessian_mem]

/-- The quadratic norm is bounded above by the auxiliary sum norm. -/
theorem quadraticWeakNorm_le_norm
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : InvariantWeakW22T I μ b rho δ hE A) :
    quadraticWeakNorm I μ b u ≤ ‖u‖ := by
  rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
  exact sqrt_sum_sq_le_sum (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _)

/-- The auxiliary sum norm is bounded by sqrt(3) times the quadratic norm. -/
theorem norm_le_sqrt_three_mul_quadraticWeakNorm
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : InvariantWeakW22T I μ b rho δ hE A) :
    ‖u‖ ≤ Real.sqrt 3 * quadraticWeakNorm I μ b u := by
  rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
  exact sum_le_sqrt_three_mul_sqrt_sum_sq _ _ _

/-- The quadratic and auxiliary graph norms identify exactly the same null elements. -/
theorem quadraticWeakNorm_eq_zero_iff_norm_eq_zero
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : InvariantWeakW22T I μ b rho δ hE A) :
    quadraticWeakNorm I μ b u = 0 ↔ ‖u‖ = 0 := by
  constructor
  · intro h
    have hb := norm_le_sqrt_three_mul_quadraticWeakNorm I μ b u
    rw [h, mul_zero] at hb
    exact le_antisymm hb (norm_nonneg _)
  · intro h
    have hb := quadraticWeakNorm_le_norm I μ b u
    rw [h] at hb
    exact le_antisymm hb (quadraticWeakNorm_nonneg I μ b u)

/-- The two norm formulas give exactly the same convergence to zero. -/
theorem quadraticWeakNorm_tendsto_zero_iff_norm
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : ℕ → InvariantWeakW22T I μ b rho δ hE A) :
    Tendsto (fun k ↦ quadraticWeakNorm I μ b (u k)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) := by
  constructor
  · intro h
    apply squeeze_zero (fun k ↦ norm_nonneg (u k))
      (fun k ↦ norm_le_sqrt_three_mul_quadraticWeakNorm I μ b (u k))
    simpa only [mul_zero] using tendsto_const_nhds.mul h
  · intro h
    exact squeeze_zero (fun k ↦ quadraticWeakNorm_nonneg I μ b (u k))
      (fun k ↦ quadraticWeakNorm_le_norm I μ b (u k)) h

/-- Convergence of weak representatives agrees with convergence in the
paper's quadratic norm of their difference. -/
theorem tendsto_iff_quadraticWeakNorm_sub_tendsto_zero
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : ℕ → InvariantWeakW22T I μ b rho δ hE A)
    (v : InvariantWeakW22T I μ b rho δ hE A) :
    Tendsto u atTop (𝓝 v) ↔
      Tendsto (fun k ↦ quadraticWeakNorm I μ b (u k - v)) atTop (𝓝 0) := by
  rw [quadraticWeakNorm_tendsto_zero_iff_norm]
  simpa only [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero (f := u) (a := v))

end SteklovLean.InvariantWeakNormComparison

/-- info: 'SteklovLean.InvariantWeakNormComparison.sqrt_sum_sq_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakNormComparison.sqrt_sum_sq_le_sum

/-- info: 'SteklovLean.InvariantWeakNormComparison.sum_le_sqrt_three_mul_sqrt_sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakNormComparison.sum_le_sqrt_three_mul_sqrt_sum_sq

/-- info: 'SteklovLean.InvariantWeakNormComparison.weakLpTerm_sq_eq_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakNormComparison.weakLpTerm_sq_eq_integral_sq

/-- info: 'SteklovLean.InvariantWeakNormComparison.quadraticWeakNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakNormComparison.quadraticWeakNorm

/-- info: 'SteklovLean.InvariantWeakNormComparison.quadraticWeakNorm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakNormComparison.quadraticWeakNorm_nonneg

/-- info: 'SteklovLean.InvariantWeakNormComparison.quadraticWeakNorm_eq_sqrt_integrals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakNormComparison.quadraticWeakNorm_eq_sqrt_integrals

/-- info: 'SteklovLean.InvariantWeakNormComparison.quadraticWeakNorm_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakNormComparison.quadraticWeakNorm_le_norm

/-- info: 'SteklovLean.InvariantWeakNormComparison.norm_le_sqrt_three_mul_quadraticWeakNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakNormComparison.norm_le_sqrt_three_mul_quadraticWeakNorm

/-- info: 'SteklovLean.InvariantWeakNormComparison.quadraticWeakNorm_eq_zero_iff_norm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakNormComparison.quadraticWeakNorm_eq_zero_iff_norm_eq_zero

/-- info: 'SteklovLean.InvariantWeakNormComparison.quadraticWeakNorm_tendsto_zero_iff_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakNormComparison.quadraticWeakNorm_tendsto_zero_iff_norm

/-- info: 'SteklovLean.InvariantWeakNormComparison.tendsto_iff_quadraticWeakNorm_sub_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakNormComparison.tendsto_iff_quadraticWeakNorm_sub_tendsto_zero
