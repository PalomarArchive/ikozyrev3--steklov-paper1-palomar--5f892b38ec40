module

public import SteklovLean.WeakW12ScalarClasses

@[expose] public section

/-! # Actual scalar and covector limits of first-order weak Cauchy sequences

Limits are constructed in the original weighted scalar L² space and in the
actual varying cotangent fibres. Only real norm controls require measurability.
Weak identities of the limit will be recovered by compact chart transport.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12FieldLimits
open WeakW12Carrier WeakW12Quadratic WeakW12ScalarClasses GenuineWeakW22 InvariantFieldLimits

section DependentLimits
variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- The norm limit theorem works in varying normed fibres as well as a fixed
vector space; no measurable structure on the total bundle is assumed. -/
theorem norm_memLp_and_tendsto_of_dependent_cauchy_control
    {Y : Type*} [PseudoMetricSpace Y] {F : X → Type*} [∀ x, NormedAddCommGroup (F x)]
    {u : ℕ → Y} (hu : CauchySeq u) (f : ℕ → ∀ x, F x) (g : ∀ x, F x)
    {a : ℕ → ℕ} (ha : StrictMono a)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun k ↦ f (a k) x) atTop (𝓝 (g x)))
    (hf : ∀ n, MemLp (fun x ↦ ‖f n x‖) 2 ν)
    (hd : ∀ m n, MemLp (fun x ↦ ‖f m x - f n x‖) 2 ν)
    (hbound : ∀ m n, eLpNorm (fun x ↦ ‖f m x - f n x‖) 2 ν ≤
      ENNReal.ofReal (dist (u m) (u n))) :
    MemLp (fun x ↦ ‖g x‖) 2 ν ∧
      (∀ n, MemLp (fun x ↦ ‖f n x - g x‖) 2 ν) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖f n x - g x‖) 2 ν).toReal) atTop (𝓝 0) := by
  have hl : ∀ n, ∀ᵐ x ∂ν, Tendsto
      (fun k ↦ ‖f n x - f (a k) x‖) atTop (𝓝 ‖f n x - g x‖) :=
    fun n ↦ hlim.mono (fun _ hx ↦ (tendsto_const_nhds.sub hx).norm)
  have hm : ∀ n, AEStronglyMeasurable (fun x ↦ ‖f n x - g x‖) ν :=
    fun n ↦ aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hd n (a k)).aestronglyMeasurable) (hl n)
  obtain ⟨R, _, hR⟩ := cauchySeq_bdd hu
  have hdiff : ∀ n, MemLp (fun x ↦ ‖f n x - g x‖) 2 ν := by
    intro n
    refine memLp_iff.mpr (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := R)))
    apply Lp.eLpNorm_le_of_ae_tendsto
      (Eventually.of_forall (fun k ↦ (hbound n (a k)).trans
        (ENNReal.ofReal_le_ofReal (hR n (a k)).le)))
      (fun k ↦ (hd n (a k)).aestronglyMeasurable) (hm n) (hl n)
  have hg : AEStronglyMeasurable (fun x ↦ ‖g x‖) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hf (a k)).aestronglyMeasurable)
      (hlim.mono (fun _ hx ↦ hx.norm))
  refine ⟨?_, hdiff, ?_⟩
  · apply ((hf 0).add (hdiff 0)).of_le hg
    apply Eventually.of_forall
    intro x
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      ‖g x‖ ≤ ‖f 0 x‖ + ‖g x - f 0 x‖ := norm_le_insert' _ _
      _ = ‖f 0 x‖ + ‖f 0 x - g x‖ := by rw [norm_sub_rev]
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hB : eLpNorm (fun x ↦ ‖f n x - g x‖) 2 ν ≤ ENNReal.ofReal (ε / 2) := by
      apply Lp.eLpNorm_le_of_ae_tendsto _ (fun k ↦ (hd n (a k)).aestronglyMeasurable) (hm n) (hl n)
      filter_upwards [ha.tendsto_atTop.eventually (eventually_ge_atTop N)] with k hk
      exact (hbound n (a k)).trans (ENNReal.ofReal_le_ofReal (hN n hn (a k) hk).le)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    rw [ENNReal.toReal_ofReal (half_pos hε).le] at hreal
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using
      hreal.trans_lt (half_lt_self hε)

end DependentLimits

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {rho : M → ℝ} {δ : ℝ}

/-- The exact first-order energy controls the entire intrinsic covector slot. -/
theorem gradient_term_le_norm (u : Carrier I μ b rho δ) :
    weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ) ≤ ‖u‖ := by
  rw [norm_eq_energyNorm]
  have h := energyNorm_sq I μ b u
  have hn : 0 ≤ energyNorm I μ b u := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (weakLpTerm (raw I μ b u).1 (MS.mu0 I μ b rho δ))]

/-- The extended L² covector control is finite and bounded by the graph norm. -/
theorem gradient_eLpNorm_le_ofReal_norm (u : Carrier I μ b rho δ) :
    eLpNorm (fun p ↦ ‖(raw I μ b u).2 p‖) 2 (MS.mu1 I μ b rho δ) ≤ ENNReal.ofReal ‖u‖ := by
  rw [← ENNReal.ofReal_toReal (data I μ b u).gradient_mem.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal (gradient_term_le_norm I μ b u)

/-- A summably controlled subsequence has a limit in the actual covector
fibres, including every physical point outside one null set. -/
theorem exists_ae_gradient_limit_of_cauchy
    {u : ℕ → Carrier I μ b rho δ} (hu : CauchySeq u) :
    ∃ (a : ℕ → ℕ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
      StrictMono a ∧ ∀ᵐ p ∂MS.mu1 I μ b rho δ,
        Tendsto (fun k ↦ (raw I μ b (u (a k))).2 p) atTop (𝓝 (G p)) := by
  obtain ⟨a, ha, hbound⟩ := Metric.exists_subseq_bounded_of_cauchySeq u hu
    (fun k ↦ (1 / 2 : ℝ) ^ k) (fun k ↦ pow_pos (by norm_num) k)
  let d := fun k ↦ u (a k) - u (a (k + 1))
  let dg := fun k p ↦ ‖(raw I μ b (d k)).2 p‖
  have hd : ∀ k, ‖d k‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    have h := hbound k (a (k + 1)) (ha.monotone (Nat.le_succ k))
    rw [dist_comm, dist_eq_norm] at h
    exact h.le
  have hsum : ∑' k, eLpNorm (dg k) 2 (MS.mu1 I μ b rho δ) ≠ ⊤ := by
    apply tsum_eLpNorm_ne_top_of_half_bounds
    intro k
    exact (gradient_eLpNorm_le_ofReal_norm I μ b (d k)).trans (ENNReal.ofReal_le_ofReal (hd k))
  have hdist : ∀ k, ∀ᵐ p ∂MS.mu1 I μ b rho δ,
      dist ((raw I μ b (u (a k))).2 p) ((raw I μ b (u (a (k + 1)))).2 p) ≤ dg k p := by
    intro k
    exact Eventually.of_forall fun p ↦
      (dist_eq_norm ((raw I μ b (u (a k))).2 p) ((raw I μ b (u (a (k + 1)))).2 p)).le
  obtain ⟨G, hG⟩ := exists_ae_fibre_limit_of_summable_control (MS.mu1 I μ b rho δ)
    (fun k p ↦ (raw I μ b (u (a k))).2 p) dg
    (fun k ↦ (data I μ b (d k)).gradient_mem.aestronglyMeasurable) hdist hsum
  exact ⟨a, G, ha, hG⟩

set_option backward.isDefEq.respectTransparency false in
/-- The covector limit has finite energy and the whole sequence converges to
it in the original intrinsic weighted norm. -/
theorem gradient_limit_norm_convergence
    {u : ℕ → Carrier I μ b rho δ} (hu : CauchySeq u)
    {a : ℕ → ℕ} (ha : StrictMono a) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (hG : ∀ᵐ p ∂MS.mu1 I μ b rho δ,
      Tendsto (fun k ↦ (raw I μ b (u (a k))).2 p) atTop (𝓝 (G p))) :
    MemLp (fun p ↦ ‖G p‖) 2 (MS.mu1 I μ b rho δ) ∧
      (∀ n, MemLp (fun p ↦ ‖(raw I μ b (u n)).2 p - G p‖) 2 (MS.mu1 I μ b rho δ)) ∧
      Tendsto (fun n ↦ (eLpNorm (fun p ↦ ‖(raw I μ b (u n)).2 p - G p‖)
        2 (MS.mu1 I μ b rho δ)).toReal) atTop (𝓝 0) := by
  have hb (m n : ℕ) : eLpNorm (fun p ↦ ‖(raw I μ b (u m)).2 p - (raw I μ b (u n)).2 p‖)
      2 (MS.mu1 I μ b rho δ) ≤ ENNReal.ofReal (dist (u m) (u n)) := by
    rw [dist_eq_norm]
    exact gradient_eLpNorm_le_ofReal_norm I μ b (u m - u n)
  exact norm_memLp_and_tendsto_of_dependent_cauchy_control (MS.mu1 I μ b rho δ)
    (F := fun p ↦ TangentSpace I p →L[ℝ] ℝ) (u := u) hu
    (fun n p ↦ (raw I μ b (u n)).2 p) G ha hG
    (fun n ↦ (data I μ b (u n)).gradient_mem)
    (fun m n ↦ (data I μ b (u m - u n)).gradient_mem) hb

/-- The original scalar projection of a weak Cauchy sequence has an actual
weighted L² limit, with convergence of the raw scalar representatives. -/
theorem exists_scalar_limit_of_cauchy
    {u : ℕ → Carrier I μ b rho δ} (hu : CauchySeq u) :
    ∃ q₀ : Lp ℝ 2 (MS.mu0 I μ b rho δ),
      Tendsto (fun k ↦ valueToW02 I μ b (u k)) atTop (𝓝 q₀) ∧
      Tendsto (fun k ↦ (eLpNorm (fun p ↦ (raw I μ b (u k)).1 p - q₀ p)
        2 (MS.mu0 I μ b rho δ)).toReal) atTop (𝓝 0) := by
  let V : Carrier I μ b rho δ →L[ℝ] Lp ℝ 2 (MS.mu0 I μ b rho δ) := valueToW02 I μ b
  obtain ⟨q₀, hlim⟩ := cauchySeq_tendsto_of_complete (V.uniformContinuous.comp_cauchySeq hu)
  refine ⟨q₀, hlim, ?_⟩
  have h := tendsto_iff_dist_tendsto_zero.mp hlim
  simp only [Lp.dist_def] at h
  apply h.congr
  intro k
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_ae (((data I μ b (u k)).value_mem.coeFn_toLp).mono
    (fun p hp ↦ congrArg (fun x : ℝ ↦ x - q₀ p) hp))

end SteklovLean.WeakW12FieldLimits

/-- info: 'SteklovLean.WeakW12FieldLimits.norm_memLp_and_tendsto_of_dependent_cauchy_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12FieldLimits.norm_memLp_and_tendsto_of_dependent_cauchy_control

/-- info: 'SteklovLean.WeakW12FieldLimits.gradient_term_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12FieldLimits.gradient_term_le_norm

/-- info: 'SteklovLean.WeakW12FieldLimits.gradient_eLpNorm_le_ofReal_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12FieldLimits.gradient_eLpNorm_le_ofReal_norm

/-- info: 'SteklovLean.WeakW12FieldLimits.exists_ae_gradient_limit_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12FieldLimits.exists_ae_gradient_limit_of_cauchy

/-- info: 'SteklovLean.WeakW12FieldLimits.gradient_limit_norm_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12FieldLimits.gradient_limit_norm_convergence

/-- info: 'SteklovLean.WeakW12FieldLimits.exists_scalar_limit_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12FieldLimits.exists_scalar_limit_of_cauchy
