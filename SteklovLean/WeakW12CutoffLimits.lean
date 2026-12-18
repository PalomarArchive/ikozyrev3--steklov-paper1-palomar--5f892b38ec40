module

public import SteklovLean.WeakW12WeightedLimits
public import SteklovLean.WeakW12Cutoff

@[expose] public section

/-! # Convergence of controlled cutoffs on the entire original weak space
The actual scalar and full Leibniz covector errors vanish in the original
weighted quadratic norm. Geometric construction of the cutoffs is separate.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12CutoffLimits
open WeakW12Carrier WeakW12Quadratic WeakW12Cutoff WeakW12WeightedLimits GenuineWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  {rho : M → ℝ} {δ : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [IsManifold I ∞ M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The genuine covector error contains both the gradient tail and f dchi. -/
theorem gradient_error_le (f χ : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (p : M) :
    ‖χ p • G p + f p • mvfderiv I χ p - G p‖ ≤
      ‖(χ p - 1) * ‖G p‖‖ + ‖Pointwise.dfNorm I χ p * f p‖ := by
  have he : χ p • G p + f p • mvfderiv I χ p - G p =
      (χ p - 1) • G p + f p • mvfderiv I χ p := by
    ext w
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [he]
  apply (norm_add_le ((χ p - 1) • G p) (f p • mvfderiv I χ p)).trans_eq
  rw [MS.dual_norm_smul I p, MS.dual_norm_smul I p]
  simp only [Pointwise.dfNorm, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg (G p)), abs_of_nonneg (norm_nonneg (mvfderiv I χ p)), mul_comm]

variable (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {χ : ℕ → M → ℝ} (hχ : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ n))
  (hχc : ∀ n, HasCompactSupport (χ n))
  (hχ0 : ∀ n p, 0 ≤ χ n p) (hχ1 : ∀ n p, χ n p ≤ 1)
  (hχlim : ∀ p, Tendsto (fun n ↦ χ n p) atTop (𝓝 1))
  {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n)
  (hdχ : ∀ n p, rho p * Pointwise.dfNorm I (χ n) p ≤ C n)
  (hClim : Tendsto C atTop (𝓝 0))

include hχ0 hχ1 hχlim hC hdχ hClim

/-- Controlled compact smooth cutoffs converge on every full weak input
in its original physical norm, with both weighted error terms justified. -/
theorem tendsto_cutoffRaw_sub (u : Carrier I μ b rho δ) :
    Tendsto (fun n ↦ ‖cutoffRaw I μ b (hχ n) (hχc n) hrho hpos u - u‖) atTop (𝓝 0) := by
  let f := (raw I μ b u).1
  let G := (raw I μ b u).2
  let v := fun n ↦ cutoffRaw I μ b (hχ n) (hχc n) hrho hpos u - u
  have hv := cutoff_tail (fun n ↦ (hχ n).continuous.measurable) hχ0 hχ1 hχlim
    (data I μ b u).value_mem
  have hA := cutoff_tail (fun n ↦ (hχ n).continuous.measurable) hχ0 hχ1 hχlim
    (data I μ b u).gradient_mem
  have hB := tendsto_weighted_mul_zero (SteklovLean.riemannianMeasure I μ b) (2 * δ)
    hrho.measurable hpos
    (fun n ↦ (ContGrad.continuous_dfNorm_of_contMDiff I ((hχ n).of_le (by simp))).measurable)
    hC (fun n p ↦ by
      rw [Real.norm_of_nonneg (Pointwise.dfNorm_nonneg I (χ n) p)]
      exact hdχ n p) hClim (data I μ b u).value_mem
  have hval : Tendsto (fun n ↦ weakLpTerm (raw I μ b (v n)).1 (MS.mu0 I μ b rho δ))
      atTop (𝓝 0) := by
    have he (n : ℕ) : (raw I μ b (v n)).1 = fun p ↦ (χ n p - 1) * f p := by
      funext p
      change χ n p * f p - f p = _
      ring
    simpa only [he] using hv.2
  have hgrad : Tendsto (fun n ↦ weakLpTerm (fun p ↦ ‖(raw I μ b (v n)).2 p‖)
      (MS.mu1 I μ b rho δ)) atTop (𝓝 0) := by
    have hb (n : ℕ) : weakLpTerm (fun p ↦ ‖(raw I μ b (v n)).2 p‖) (MS.mu1 I μ b rho δ) ≤
        weakLpTerm (fun p ↦ (χ n p - 1) * ‖G p‖) (MS.mu1 I μ b rho δ) +
          weakLpTerm (fun p ↦ Pointwise.dfNorm I (χ n) p * f p) (MS.mu1 I μ b rho δ) := by
      have h := InvariantWeakW22.weakLpTerm_le_add_of_pointwise (hA.1 n).norm (hB.1 n).norm
        (fun p ↦ norm_nonneg ((χ n p - 1) * ‖G p‖))
        (fun p ↦ norm_nonneg (Pointwise.dfNorm I (χ n) p * f p))
        (fun p ↦ norm_nonneg ((raw I μ b (v n)).2 p))
        (gradient_error_le I f (χ n) G)
        (data I μ b (v n)).gradient_mem.aestronglyMeasurable
      simpa only [weakLpTerm, eLpNorm_norm _ (hA.1 n).aestronglyMeasurable,
        eLpNorm_norm _ (hB.1 n).aestronglyMeasurable] using h
    apply squeeze_zero (fun _ ↦ weakLpTerm_nonneg _ _) hb
    simpa only [f, G, MS.mu1, add_zero] using hA.2.add hB.2
  have h := ((hval.pow 2).add (hgrad.pow 2)).sqrt
  simpa only [norm_eq_energyNorm, energyNorm, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    add_zero, Real.sqrt_zero] using h

/-- The same actual bounded cutoff operators converge to the identity on
the entire weak quotient; no smooth-core density assumption is involved. -/
theorem tendsto_cutoff (x : WeakW12.Space I μ b rho δ) :
    Tendsto (fun n ↦ cutoff I μ b (hχ n) (hχc n) hrho hpos x) atTop (𝓝 x) := by
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [cutoff_mk, ← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk] using
    tendsto_cutoffRaw_sub I μ b hrho hpos hχ hχc hχ0 hχ1 hχlim hC hdχ hClim u

end SteklovLean.WeakW12CutoffLimits

/-- info: 'SteklovLean.WeakW12CutoffLimits.gradient_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CutoffLimits.gradient_error_le

/-- info: 'SteklovLean.WeakW12CutoffLimits.tendsto_cutoffRaw_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CutoffLimits.tendsto_cutoffRaw_sub

/-- info: 'SteklovLean.WeakW12CutoffLimits.tendsto_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CutoffLimits.tendsto_cutoff
