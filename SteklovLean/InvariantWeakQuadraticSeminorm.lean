module

public import SteklovLean.InvariantWeakNormComparison

@[expose] public section

/-!
# The exact quadratic energy is a seminorm with the parallelogram identity

Only the invariant scalar fibre norms are integrated. Pointwise orthonormal
coordinates are used for algebraic identities, without a measurability claim
about the chosen frames or their vector-valued readings.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.InvariantWeakQuadraticSeminorm

open GenuineWeakW22 InvariantWeakW22 InvariantWeakNormComparison

private theorem sqrt_three_sq_triangle (a b c : Fin 3 → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hab : ∀ i, c i ≤ a i + b i) :
    Real.sqrt (∑ i, c i ^ 2) ≤ Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) := by
  let A : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 a
  let B : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 b
  have hn := norm_add_le A B
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at hn
  have hm : (∑ i, c i ^ 2) ≤ ∑ i, (a i + b i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ sq_le_sq₀ (hc i) ((hc i).trans (hab i)) |>.mpr (hab i)
  exact (Real.sqrt_le_sqrt hm).trans hn

private theorem slot_parallelogram {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f g p m : Y → ℝ) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hp : MemLp p 2 ν) (hm : MemLp m 2 ν)
    (h : ∀ y, p y ^ 2 + m y ^ 2 = 2 * (f y ^ 2 + g y ^ 2)) :
    weakLpTerm p ν ^ 2 + weakLpTerm m ν ^ 2 =
      2 * (weakLpTerm f ν ^ 2 + weakLpTerm g ν ^ 2) := by
  have hi {q : Y → ℝ} (hq : MemLp q 2 ν) : Integrable (fun y ↦ q y ^ 2) ν := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  rw [weakLpTerm_sq_eq_integral_sq ν p hp, weakLpTerm_sq_eq_integral_sq ν m hm,
    weakLpTerm_sq_eq_integral_sq ν f hf, weakLpTerm_sq_eq_integral_sq ν g hg,
    ← integral_add (hi hp) (hi hm), ← integral_add (hi hf) (hi hg), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall h)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
  {A : WeakW22Atlas (M := M) I}

/-- Squaring the quadratic norm gives exactly the original three L² energies. -/
theorem quadraticWeakNorm_sq (u : InvariantWeakW22T I μ b rho δ hE A) :
    quadraticWeakNorm I μ b u ^ 2 =
      weakLpTerm (InvariantWeakW22T.raw I μ b u).fn (MS.mu0 I μ b rho δ) ^ 2 +
      weakLpTerm (invariantGradientNorm I (InvariantWeakW22T.raw I μ b u)) (MS.mu1 I μ b rho δ) ^ 2 +
      weakLpTerm (invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u)) (MS.mu2 I μ b rho δ) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The actual quadratic energy satisfies the triangle inequality. -/
theorem quadraticWeakNorm_add_le (u v : InvariantWeakW22T I μ b rho δ hE A) :
    quadraticWeakNorm I μ b (u + v) ≤ quadraticWeakNorm I μ b u + quadraticWeakNorm I μ b v := by
  let slots (w : InvariantWeakW22T I μ b rho δ hE A) : Fin 3 → ℝ :=
    ![weakLpTerm (InvariantWeakW22T.raw I μ b w).fn (MS.mu0 I μ b rho δ),
      weakLpTerm (invariantGradientNorm I (InvariantWeakW22T.raw I μ b w)) (MS.mu1 I μ b rho δ),
      weakLpTerm (invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b w)) (MS.mu2 I μ b rho δ)]
  have hn w i : 0 ≤ slots w i := by
    fin_cases i <;> exact weakLpTerm_nonneg _ _
  have ht i : slots (u + v) i ≤ slots u i + slots v i := by
    fin_cases i
    · exact weakLpTerm_add_le (InvariantWeakW22T.data I μ b u).value_mem
        (InvariantWeakW22T.data I μ b v).value_mem
    · exact weakLpTerm_le_add_of_pointwise
        (InvariantWeakW22T.data I μ b u).gradient_mem (InvariantWeakW22T.data I μ b v).gradient_mem
        (invariantGradientNorm_nonneg I _) (invariantGradientNorm_nonneg I _)
        (invariantGradientNorm_nonneg I _) (invariantGradientNorm_add_le I hE A _ _)
        (by simpa only [InvariantWeakW22T.raw_add] using
          (InvariantWeakW22T.data I μ b (u + v)).gradient_mem.aestronglyMeasurable)
    · exact weakLpTerm_le_add_of_pointwise
        (InvariantWeakW22T.data I μ b u).hessian_mem (InvariantWeakW22T.data I μ b v).hessian_mem
        (invariantHessianNorm_nonneg I hE _) (invariantHessianNorm_nonneg I hE _)
        (invariantHessianNorm_nonneg I hE _) (invariantHessianNorm_add_le I hE A _ _)
        (by simpa only [InvariantWeakW22T.raw_add] using
          (InvariantWeakW22T.data I μ b (u + v)).hessian_mem.aestronglyMeasurable)
  have he (w : InvariantWeakW22T I μ b rho δ hE A) :
      Real.sqrt (∑ i, slots w i ^ 2) = quadraticWeakNorm I μ b w := by
    simp only [slots, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, quadraticWeakNorm]
    congr 1
    ring
  simpa only [he] using sqrt_three_sq_triangle (slots u) (slots v) (slots (u + v)) (hn _) ht

/-- Absolute homogeneity of the exact quadratic norm. -/
theorem quadraticWeakNorm_smul (c : ℝ) (u : InvariantWeakW22T I μ b rho δ hE A) :
    quadraticWeakNorm I μ b (c • u) = |c| * quadraticWeakNorm I μ b u := by
  unfold quadraticWeakNorm
  simp only [InvariantWeakW22T.raw_smul, WeakW22Raw.fn_smul,
    invariantGradientNorm_smul I hE A, invariantHessianNorm_smul I hE A, weakLpTerm_smul]
  change Real.sqrt ((|c| * _) ^ 2 + (weakLpTerm (|c| • _) _) ^ 2 +
    (weakLpTerm (|c| • _) _) ^ 2) = _
  rw [weakLpTerm_smul, weakLpTerm_smul]
  simp only [abs_of_nonneg (abs_nonneg c)]
  rw [show (|c| * weakLpTerm (InvariantWeakW22T.raw I μ b u).fn (MS.mu0 I μ b rho δ)) ^ 2 +
      (|c| * weakLpTerm (invariantGradientNorm I (InvariantWeakW22T.raw I μ b u)) (MS.mu1 I μ b rho δ)) ^ 2 +
      (|c| * weakLpTerm (invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u)) (MS.mu2 I μ b rho δ)) ^ 2 =
      |c| ^ 2 * (weakLpTerm (InvariantWeakW22T.raw I μ b u).fn (MS.mu0 I μ b rho δ) ^ 2 +
        weakLpTerm (invariantGradientNorm I (InvariantWeakW22T.raw I μ b u)) (MS.mu1 I μ b rho δ) ^ 2 +
        weakLpTerm (invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u)) (MS.mu2 I μ b rho δ) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg c)]

/-- The exact quadratic energy defines a real seminorm. -/
def quadraticSeminorm : Seminorm ℝ (InvariantWeakW22T I μ b rho δ hE A) where
  toFun := quadraticWeakNorm I μ b
  map_zero' := by
    apply le_antisymm
    · simpa using quadraticWeakNorm_le_norm I μ b (0 : InvariantWeakW22T I μ b rho δ hE A)
    · exact quadraticWeakNorm_nonneg I μ b _
  add_le' := quadraticWeakNorm_add_le I μ b
  neg' u := by simpa using quadraticWeakNorm_smul I μ b (-1) u
  smul' c u := by simpa only [Real.norm_eq_abs] using quadraticWeakNorm_smul I μ b c u

/-- The original scalar, covector and Hilbert–Schmidt tensor energies obey
the parallelogram identity; no measurable orthonormal frame is required. -/
theorem quadraticWeakNorm_parallelogram (u v : InvariantWeakW22T I μ b rho δ hE A) :
    quadraticWeakNorm I μ b (u + v) ^ 2 + quadraticWeakNorm I μ b (u - v) ^ 2 =
      2 * (quadraticWeakNorm I μ b u ^ 2 + quadraticWeakNorm I μ b v ^ 2) := by
  let r (w : InvariantWeakW22T I μ b rho δ hE A) := InvariantWeakW22T.raw I μ b w
  have h0 := slot_parallelogram (MS.mu0 I μ b rho δ) (r u).fn (r v).fn (r (u + v)).fn (r (u - v)).fn
    (InvariantWeakW22T.data I μ b u).value_mem (InvariantWeakW22T.data I μ b v).value_mem
    (InvariantWeakW22T.data I μ b (u + v)).value_mem (InvariantWeakW22T.data I μ b (u - v)).value_mem
    (fun p ↦ by change ((r u).fn p + (r v).fn p) ^ 2 + ((r u).fn p - (r v).fn p) ^ 2 = _; ring)
  have h1 := slot_parallelogram (MS.mu1 I μ b rho δ)
    (invariantGradientNorm I (r u)) (invariantGradientNorm I (r v))
    (invariantGradientNorm I (r (u + v))) (invariantGradientNorm I (r (u - v)))
    (InvariantWeakW22T.data I μ b u).gradient_mem (InvariantWeakW22T.data I μ b v).gradient_mem
    (InvariantWeakW22T.data I μ b (u + v)).gradient_mem (InvariantWeakW22T.data I μ b (u - v)).gradient_mem
    (fun p ↦ by
      simpa only [r, sub_eq_add_neg, InvariantWeakW22T.raw_add, InvariantWeakW22T.raw_neg,
        invariantGradientNorm_eq_norm_gradientVector I hE A, gradientVector_add, gradientVector_neg,
        Pi.add_apply, Pi.neg_apply] using
          parallelogram_law_with_norm ℝ (gradientVector I hE A (r u) p) (gradientVector I hE A (r v) p))
  have h2 := slot_parallelogram (MS.mu2 I μ b rho δ)
    (invariantHessianNorm I hE (r u)) (invariantHessianNorm I hE (r v))
    (invariantHessianNorm I hE (r (u + v))) (invariantHessianNorm I hE (r (u - v)))
    (InvariantWeakW22T.data I μ b u).hessian_mem (InvariantWeakW22T.data I μ b v).hessian_mem
    (InvariantWeakW22T.data I μ b (u + v)).hessian_mem (InvariantWeakW22T.data I μ b (u - v)).hessian_mem
    (fun p ↦ by
      simpa only [r, sub_eq_add_neg, InvariantWeakW22T.raw_add, InvariantWeakW22T.raw_neg,
        invariantHessianNorm_eq_norm_hessianVector I hE A, hessianVector_add, hessianVector_neg,
        Pi.add_apply, Pi.neg_apply] using
          parallelogram_law_with_norm ℝ (hessianVector I hE A (r u) p) (hessianVector I hE A (r v) p))
  simp only [quadraticWeakNorm_sq]
  dsimp only [r] at h0 h1 h2
  linarith

end SteklovLean.InvariantWeakQuadraticSeminorm

section AxiomCheck

/-- info: 'SteklovLean.InvariantWeakQuadraticSeminorm.quadraticWeakNorm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakQuadraticSeminorm.quadraticWeakNorm_sq

/-- info: 'SteklovLean.InvariantWeakQuadraticSeminorm.quadraticWeakNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakQuadraticSeminorm.quadraticWeakNorm_add_le

/-- info: 'SteklovLean.InvariantWeakQuadraticSeminorm.quadraticWeakNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakQuadraticSeminorm.quadraticWeakNorm_smul

/-- info: 'SteklovLean.InvariantWeakQuadraticSeminorm.quadraticSeminorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakQuadraticSeminorm.quadraticSeminorm

/-- info: 'SteklovLean.InvariantWeakQuadraticSeminorm.quadraticWeakNorm_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakQuadraticSeminorm.quadraticWeakNorm_parallelogram

end AxiomCheck
