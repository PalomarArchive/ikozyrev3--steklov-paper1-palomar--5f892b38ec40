module

public import SteklovLean.GlobalScalarWeakLimits

@[expose] public section

/-!
# Almost-everywhere limits in the actual tensor fibres

Summable scalar L² controls provide pointwise Cauchy estimates in dependent
complete fibres. The invariant graph norm supplies these controls for gradients
and Hessians, without a measurable structure on the total tensor bundle.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.InvariantFieldLimits

section DependentLimits

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- Summable L² controls yield a.e. limits in varying complete metric fibres.
Only the real control functions carry measurability assumptions. -/
theorem exists_ae_fibre_limit_of_summable_control
    {Fiber : X → Type*} [∀ x, PseudoMetricSpace (Fiber x)] [∀ x, CompleteSpace (Fiber x)]
    (f : ℕ → ∀ x, Fiber x) (d : ℕ → X → ℝ)
    (hd : ∀ n, AEStronglyMeasurable (d n) ν)
    (hbound : ∀ n, ∀ᵐ x ∂ν, dist (f n x) (f (n + 1) x) ≤ d n x)
    (hsum : ∑' n, eLpNorm (d n) 2 ν ≠ ⊤) :
    ∃ f₀ : ∀ x, Fiber x, ∀ᵐ x ∂ν, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)) := by
  classical
  have hs := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : 1 ≤ (2 : ℝ≥0∞)) hsum
  have hc : ∀ᵐ x ∂ν, CauchySeq (fun n ↦ f n x) := by
    filter_upwards [hs, ae_all_iff.mpr hbound] with x hx hb
    exact cauchySeq_of_dist_le_of_summable (fun n ↦ ‖d n x‖)
      (fun n ↦ (hb n).trans (le_abs_self _)) hx
  let f₀ := fun x ↦ if hx : CauchySeq (fun n ↦ f n x) then
    (cauchySeq_tendsto_of_complete hx).choose else f 0 x
  refine ⟨f₀, hc.mono ?_⟩
  intro x hx
  simp only [f₀, dite_eq_left hx]
  exact (cauchySeq_tendsto_of_complete hx).choose_spec

/-- The standard summable graph bounds give a finite sum of control L² norms. -/
theorem tsum_eLpNorm_ne_top_of_half_bounds (d : ℕ → X → ℝ)
    (hd : ∀ n, eLpNorm (d n) 2 ν ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) :
    ∑' n, eLpNorm (d n) 2 ν ≠ ⊤ := by
  have hs : (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) = 2 := by
    simp_rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num [ENNReal.tsum_geometric]
  exact (lt_of_le_of_lt ((ENNReal.tsum_le_tsum hd).trans_eq hs) (by norm_num)).ne

/-- A.e. limits preserve the scalar L² norm and upgrade to convergence of
the whole sequence when pairwise norm differences are controlled by a Cauchy
sequence. The vector-valued functions themselves need not be measurable. -/
theorem norm_memLp_and_tendsto_of_cauchy_control
    {Y F : Type*} [PseudoMetricSpace Y] [NormedAddCommGroup F]
    {u : ℕ → Y} (hu : CauchySeq u) (f : ℕ → X → F) (g : X → F)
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

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
  InvariantWeakCoefficientBounds WeakCorrectedHessianGluing
  WeakCorrectedHessianTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The gradient control is globally bounded by the actual graph norm. -/
theorem gradient_eLpNorm_le_ofReal_norm
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : InvariantWeakW22T I μ b rho δ hE A) :
    eLpNorm (invariantGradientNorm I (InvariantWeakW22T.raw I μ b u)) 2
      (MS.mu1 I μ b rho δ) ≤ ENNReal.ofReal ‖u‖ := by
  apply (ENNReal.le_ofReal_iff_toReal_le (InvariantWeakW22T.data I μ b u).gradient_mem.eLpNorm_ne_top
    (norm_nonneg u)).mpr
  rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
  exact (le_add_of_nonneg_left (weakLpTerm_nonneg _ _)).trans
    (le_add_of_nonneg_right (weakLpTerm_nonneg _ _))

/-- The HS control is globally bounded by the actual graph norm. -/
theorem hessian_eLpNorm_le_ofReal_norm
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : InvariantWeakW22T I μ b rho δ hE A) :
    eLpNorm (invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u)) 2
      (MS.mu2 I μ b rho δ) ≤ ENNReal.ofReal ‖u‖ := by
  apply (ENNReal.le_ofReal_iff_toReal_le (InvariantWeakW22T.data I μ b u).hessian_mem.eLpNorm_ne_top
    (norm_nonneg u)).mpr
  rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
  exact le_add_of_nonneg_left (add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _))

theorem gradientVector_raw_sub
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u v : InvariantWeakW22T I μ b rho δ hE A) (p : M) :
    gradientVector I hE A (InvariantWeakW22T.raw I μ b (u - v)) p =
      gradientVector I hE A (InvariantWeakW22T.raw I μ b u) p -
        gradientVector I hE A (InvariantWeakW22T.raw I μ b v) p := by
  ext i
  rfl

theorem hessianVector_raw_sub
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u v : InvariantWeakW22T I μ b rho δ hE A) (p : M) :
    hessianVector I hE A (InvariantWeakW22T.raw I μ b (u - v)) p =
      hessianVector I hE A (InvariantWeakW22T.raw I μ b u) p -
        hessianVector I hE A (InvariantWeakW22T.raw I μ b v) p := by
  ext ij
  rfl

/-- One graph subsequence converges a.e. in the exact pointwise orthonormal
coefficient vectors of both invariant fields. Their norms are precisely the
graph's invariant norms; measurability of the chosen frame is not assumed. -/
theorem exists_ae_invariant_vector_limits_of_cauchy
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I}
    {u : ℕ → InvariantWeakW22T I μ b rho δ hE A} (hu : CauchySeq u) :
    ∃ (a : ℕ → ℕ) (G : M → EuclideanSpace ℝ (Fin 2))
      (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2)),
      StrictMono a ∧
      (∀ᵐ p ∂MS.mu1 I μ b rho δ, Tendsto
        (fun k ↦ gradientVector I hE A (InvariantWeakW22T.raw I μ b (u (a k))) p)
        atTop (𝓝 (G p))) ∧
      (∀ᵐ p ∂MS.mu2 I μ b rho δ, Tendsto
        (fun k ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u (a k))) p)
        atTop (𝓝 (Q p))) := by
  obtain ⟨a, ha, hbound⟩ := Metric.exists_subseq_bounded_of_cauchySeq u hu
    (fun k ↦ (1 / 2 : ℝ) ^ k) (fun k ↦ pow_pos (by norm_num) k)
  let d := fun k ↦ u (a k) - u (a (k + 1))
  have hd : ∀ k, ‖d k‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    have h := hbound k (a (k + 1)) (ha.monotone (Nat.le_succ k))
    rw [dist_comm, dist_eq_norm] at h
    exact h.le
  let dg := fun k ↦ invariantGradientNorm I (InvariantWeakW22T.raw I μ b (d k))
  let dh := fun k ↦ invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b (d k))
  have hgSum : ∑' k, eLpNorm (dg k) 2 (MS.mu1 I μ b rho δ) ≠ ⊤ := by
    apply tsum_eLpNorm_ne_top_of_half_bounds
    intro k
    exact (gradient_eLpNorm_le_ofReal_norm I μ b (d k)).trans (ENNReal.ofReal_le_ofReal (hd k))
  have hhSum : ∑' k, eLpNorm (dh k) 2 (MS.mu2 I μ b rho δ) ≠ ⊤ := by
    apply tsum_eLpNorm_ne_top_of_half_bounds
    intro k
    exact (hessian_eLpNorm_le_ofReal_norm I μ b (d k)).trans (ENNReal.ofReal_le_ofReal (hd k))
  have hgBound : ∀ k, ∀ᵐ p ∂MS.mu1 I μ b rho δ,
      dist (gradientVector I hE A (InvariantWeakW22T.raw I μ b (u (a k))) p)
        (gradientVector I hE A (InvariantWeakW22T.raw I μ b (u (a (k + 1)))) p) ≤ dg k p := by
    intro k
    apply Eventually.of_forall
    intro p
    rw [dist_eq_norm]
    dsimp only [dg, d]
    rw [invariantGradientNorm_eq_norm_gradientVector I hE A]
    simp only [sub_eq_add_neg, InvariantWeakW22T.raw_add, InvariantWeakW22T.raw_neg,
      gradientVector_add, gradientVector_neg, Pi.add_apply, Pi.neg_apply, le_refl]
  have hhBound : ∀ k, ∀ᵐ p ∂MS.mu2 I μ b rho δ,
      dist (hessianVector I hE A (InvariantWeakW22T.raw I μ b (u (a k))) p)
        (hessianVector I hE A (InvariantWeakW22T.raw I μ b (u (a (k + 1)))) p) ≤ dh k p := by
    intro k
    apply Eventually.of_forall
    intro p
    rw [dist_eq_norm]
    dsimp only [dh, d]
    rw [invariantHessianNorm_eq_norm_hessianVector I hE A]
    simp only [sub_eq_add_neg, InvariantWeakW22T.raw_add, InvariantWeakW22T.raw_neg,
      hessianVector_add, hessianVector_neg, Pi.add_apply, Pi.neg_apply, le_refl]
  obtain ⟨G, hG⟩ := exists_ae_fibre_limit_of_summable_control (MS.mu1 I μ b rho δ)
    (fun k p ↦ gradientVector I hE A (InvariantWeakW22T.raw I μ b (u (a k))) p) dg
    (fun k ↦ (InvariantWeakW22T.data I μ b (d k)).gradient_mem.aestronglyMeasurable) hgBound hgSum
  obtain ⟨Q, hQ⟩ := exists_ae_fibre_limit_of_summable_control (MS.mu2 I μ b rho δ)
    (fun k p ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u (a k))) p) dh
    (fun k ↦ (InvariantWeakW22T.data I μ b (d k)).hessian_mem.aestronglyMeasurable) hhBound hhSum
  exact ⟨a, G, Q, ha, hG, hQ⟩

/-- The gradient's exact invariant coefficient limit has finite weighted norm,
and the full sequence converges to it in that norm. No vector measurability is added. -/
theorem gradient_vector_limit_norm_convergence
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I}
    {u : ℕ → InvariantWeakW22T I μ b rho δ hE A} (hu : CauchySeq u)
    {a : ℕ → ℕ} (ha : StrictMono a) (G : M → EuclideanSpace ℝ (Fin 2))
    (hG : ∀ᵐ p ∂MS.mu1 I μ b rho δ, Tendsto
      (fun k ↦ gradientVector I hE A (InvariantWeakW22T.raw I μ b (u (a k))) p)
      atTop (𝓝 (G p))) :
    MemLp (fun p ↦ ‖G p‖) 2 (MS.mu1 I μ b rho δ) ∧
      (∀ n, MemLp (fun p ↦ ‖gradientVector I hE A
        (InvariantWeakW22T.raw I μ b (u n)) p - G p‖) 2 (MS.mu1 I μ b rho δ)) ∧
      Tendsto (fun n ↦ (eLpNorm (fun p ↦ ‖gradientVector I hE A
        (InvariantWeakW22T.raw I μ b (u n)) p - G p‖) 2 (MS.mu1 I μ b rho δ)).toReal)
        atTop (𝓝 0) := by
  have heq (v : InvariantWeakW22T I μ b rho δ hE A) :
      invariantGradientNorm I (InvariantWeakW22T.raw I μ b v) =
        fun p ↦ ‖gradientVector I hE A (InvariantWeakW22T.raw I μ b v) p‖ :=
    funext (invariantGradientNorm_eq_norm_gradientVector I hE A _)
  apply norm_memLp_and_tendsto_of_cauchy_control (MS.mu1 I μ b rho δ) hu
    (fun n p ↦ gradientVector I hE A (InvariantWeakW22T.raw I μ b (u n)) p) G ha hG
  · intro n
    simpa only [heq] using
      (InvariantWeakW22T.data I μ b (u n)).gradient_mem
  · intro m n
    simpa only [heq,
      gradientVector_raw_sub I μ b] using (InvariantWeakW22T.data I μ b (u m - u n)).gradient_mem
  · intro m n
    simpa only [dist_eq_norm, heq,
      gradientVector_raw_sub I μ b] using gradient_eLpNorm_le_ofReal_norm I μ b (u m - u n)

/-- The Hessian's exact HS coefficient limit has finite weighted norm and the
full sequence converges to it in that norm; no operator-topology substitution occurs. -/
theorem hessian_vector_limit_norm_convergence
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I}
    {u : ℕ → InvariantWeakW22T I μ b rho δ hE A} (hu : CauchySeq u)
    {a : ℕ → ℕ} (ha : StrictMono a) (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (hQ : ∀ᵐ p ∂MS.mu2 I μ b rho δ, Tendsto
      (fun k ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u (a k))) p)
      atTop (𝓝 (Q p))) :
    MemLp (fun p ↦ ‖Q p‖) 2 (MS.mu2 I μ b rho δ) ∧
      (∀ n, MemLp (fun p ↦ ‖hessianVector I hE A
        (InvariantWeakW22T.raw I μ b (u n)) p - Q p‖) 2 (MS.mu2 I μ b rho δ)) ∧
      Tendsto (fun n ↦ (eLpNorm (fun p ↦ ‖hessianVector I hE A
        (InvariantWeakW22T.raw I μ b (u n)) p - Q p‖) 2 (MS.mu2 I μ b rho δ)).toReal)
        atTop (𝓝 0) := by
  have heq (v : InvariantWeakW22T I μ b rho δ hE A) :
      invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b v) =
        fun p ↦ ‖hessianVector I hE A (InvariantWeakW22T.raw I μ b v) p‖ :=
    funext (invariantHessianNorm_eq_norm_hessianVector I hE A _)
  apply norm_memLp_and_tendsto_of_cauchy_control (MS.mu2 I μ b rho δ) hu
    (fun n p ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u n)) p) Q ha hQ
  · intro n
    simpa only [heq] using
      (InvariantWeakW22T.data I μ b (u n)).hessian_mem
  · intro m n
    simpa only [heq,
      hessianVector_raw_sub I μ b] using (InvariantWeakW22T.data I μ b (u m - u n)).hessian_mem
  · intro m n
    simpa only [dist_eq_norm, heq,
      hessianVector_raw_sub I μ b] using hessian_eLpNorm_le_ofReal_norm I μ b (u m - u n)

/-- Recover an actual cotangent field from its orthonormal coefficient vectors. -/
def gradientFromVector (hE : Module.finrank ℝ E = 2) (G : M → EuclideanSpace ℝ (Fin 2))
    (p : M) : TangentSpace I p →L[ℝ] ℝ := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  exact (InnerProductSpace.toDual ℝ (TangentSpace I p))
    ((SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).repr.symm (G p))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
theorem norm_gradientFromVector (hE : Module.finrank ℝ E = 2)
    (G : M → EuclideanSpace ℝ (Fin 2)) (p : M) :
    ‖gradientFromVector I hE G p‖ = ‖G p‖ := by
  simp only [gradientFromVector, LinearIsometryEquiv.norm_map]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
theorem gradientFromVector_apply_basis (hE : Module.finrank ℝ E = 2)
    (G : M → EuclideanSpace ℝ (Fin 2)) (p : M) (i : Fin 2) :
    gradientFromVector I hE G p (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p i) =
      G p i := by
  let q := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  change inner ℝ (q.repr.symm (G p)) (q i) = G p i
  rw [real_inner_comm, ← q.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
theorem gradientFromVector_sub (hE : Module.finrank ℝ E = 2)
    (G G' : M → EuclideanSpace ℝ (Fin 2)) (p : M) :
    gradientFromVector I hE (G - G') p =
      gradientFromVector I hE G p - gradientFromVector I hE G' p := by
  simp only [gradientFromVector, Pi.sub_apply, map_sub]

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
theorem gradientFromVector_gradientVector (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) (p : M) :
    gradientFromVector I hE (gradientVector I hE A u) p = u.gradient p := by
  apply ContinuousLinearMap.coe_injective
  apply (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).toBasis.ext
  intro i
  exact gradientFromVector_apply_basis I hE _ p i

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The reconstruction preserves the norm of every difference with an original field. -/
theorem gradientFromVector_norm_sub (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (G : M → EuclideanSpace ℝ (Fin 2)) (p : M) :
    ‖u.gradient p - gradientFromVector I hE G p‖ = ‖gradientVector I hE A u p - G p‖ := by
  rw [← gradientFromVector_gradientVector I hE A u p, ← gradientFromVector_sub,
    norm_gradientFromVector, Pi.sub_apply]

/-- Recover an actual covariant bilinear field from its HS coefficient vectors. -/
def hessianFromVector (hE : Module.finrank ℝ E = 2)
    (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  exact basisBilinear (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).toBasis
    (fun i j ↦ Q p (i, j))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
theorem hessianFromVector_apply_basis (hE : Module.finrank ℝ E = 2)
    (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2)) (p : M) (i j : Fin 2) :
    hessianFromVector I hE Q p (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p i)
      (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p j) = Q p (i, j) := by
  let : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  let : MeasurableSpace (TangentSpace I p) := borel _
  let : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  exact basisBilinear_apply_basis _ _ i j

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
theorem hessianFromVector_HSNorm (hE : Module.finrank ℝ E = 2)
    (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2)) (p : M) :
    intrinsicHessianHilbertSchmidtNorm (I := I) hE (hessianFromVector I hE Q) p = ‖Q p‖ := by
  change Real.sqrt (∑ i, ∑ j, (hessianFromVector I hE Q p
    (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p i)
    (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p j)) ^ 2) = ‖Q p‖
  simp_rw [hessianFromVector_apply_basis]
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs]

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
theorem hessianFromVector_hessianVector (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) (p : M) :
    hessianFromVector I hE (hessianVector I hE A u) p = u.hessian p := by
  apply ContinuousLinearMap.coe_injective
  apply (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).toBasis.ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).toBasis.ext
  intro j
  exact hessianFromVector_apply_basis I hE _ p i j

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
theorem hessianFromVector_sub (hE : Module.finrank ℝ E = 2)
    (Q Q' : M → EuclideanSpace ℝ (Fin 2 × Fin 2)) (p : M) :
    hessianFromVector I hE (Q - Q') p =
      hessianFromVector I hE Q p - hessianFromVector I hE Q' p := by
  apply ContinuousLinearMap.coe_injective
  apply (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).toBasis.ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).toBasis.ext
  intro j
  change hessianFromVector I hE (Q - Q') p
      (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p i)
      (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p j) =
    hessianFromVector I hE Q p
      (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p i)
      (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p j) -
    hessianFromVector I hE Q' p
      (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p i)
      (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p j)
  simp only [hessianFromVector_apply_basis, Pi.sub_apply, PiLp.sub_apply]

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The original HS norm of a tensor difference is exactly its Euclidean coefficient norm. -/
theorem hessianFromVector_HSNorm_sub (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2)) (p : M) :
    intrinsicHessianHilbertSchmidtNorm (I := I) hE
      (fun p ↦ u.hessian p - hessianFromVector I hE Q p) p =
        ‖hessianVector I hE A u p - Q p‖ := by
  have heq : (fun p ↦ u.hessian p - hessianFromVector I hE Q p) =
      hessianFromVector I hE (hessianVector I hE A u - Q) := by
    funext p
    rw [hessianFromVector_sub, hessianFromVector_hessianVector]
  rw [heq, hessianFromVector_HSNorm, Pi.sub_apply]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
theorem hessianFromVector_symmetric (hE : Module.finrank ℝ E = 2)
    (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2)) (p : M)
    (hQ : ∀ i j, Q p (i, j) = Q p (j, i)) (v w : TangentSpace I p) :
    hessianFromVector I hE Q p v w = hessianFromVector I hE Q p w v := by
  let B : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (hessianFromVector I hE Q p).toLinearMap
  have hB : B = B.flip := by
    apply (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).toBasis.ext
    intro i
    apply (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).toBasis.ext
    intro j
    change hessianFromVector I hE Q p
        (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p i)
        (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p j) =
      hessianFromVector I hE Q p
        (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p j)
        (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p i)
    simpa only [hessianFromVector_apply_basis] using hQ i j
  exact LinearMap.congr_fun (LinearMap.congr_fun hB v) w

/-- A symmetric representative, agreeing with the original vector wherever it is symmetric. -/
def symmetricHessianVector (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (p : M) : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  if ∀ i j, Q p (i, j) = Q p (j, i) then Q p else 0

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] [TopologicalSpace M] in
theorem symmetricHessianVector_symmetric (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (p : M) (i j : Fin 2) :
    symmetricHessianVector Q p (i, j) = symmetricHessianVector Q p (j, i) := by
  classical
  unfold symmetricHessianVector
  split_ifs with h
  · exact h i j
  · rfl

/-- Limits of the original symmetric Hessians remain symmetric a.e.; changing the
exceptional set to zero therefore preserves the same weighted limit. -/
theorem symmetricHessianVector_ae_eq_of_limit
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I}
    (u : ℕ → InvariantWeakW22T I μ b rho δ hE A)
    (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (hQ : ∀ᵐ p ∂MS.mu2 I μ b rho δ, Tendsto
      (fun k ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u k)) p)
      atTop (𝓝 (Q p))) :
    symmetricHessianVector Q =ᵐ[MS.mu2 I μ b rho δ] Q := by
  filter_upwards [hQ] with p hp
  have hs : ∀ i j, Q p (i, j) = Q p (j, i) := by
    intro i j
    have hi := ((PiLp.continuous_apply 2 _ (i, j)).tendsto (Q p)).comp hp
    have hj := ((PiLp.continuous_apply 2 _ (j, i)).tendsto (Q p)).comp hp
    apply tendsto_nhds_unique_of_eventuallyEq hi hj
    exact Eventually.of_forall (fun k ↦ (InvariantWeakW22T.data I μ b (u k)).hessian_symmetric p _ _)
  simp only [symmetricHessianVector, ite_eq_left hs]

/-- Actual cotangent and symmetric bilinear fields with finite original weighted
norms and full-sequence norm convergence. This does not yet assert their weak
compatibility with the scalar limit; that requires the chart-reading passage. -/
theorem exists_invariant_field_limits_of_cauchy
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I}
    {u : ℕ → InvariantWeakW22T I μ b rho δ hE A} (hu : CauchySeq u) :
    ∃ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
      (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ),
      (∀ p v w, Q p v w = Q p w v) ∧
      MemLp (fun p ↦ ‖G p‖) 2 (MS.mu1 I μ b rho δ) ∧
      MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE Q) 2 (MS.mu2 I μ b rho δ) ∧
      (∀ n, MemLp (fun p ↦ ‖(InvariantWeakW22T.raw I μ b (u n)).gradient p - G p‖)
        2 (MS.mu1 I μ b rho δ)) ∧
      (∀ n, MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE
        (fun p ↦ (InvariantWeakW22T.raw I μ b (u n)).hessian p - Q p))
          2 (MS.mu2 I μ b rho δ)) ∧
      Tendsto (fun n ↦ (eLpNorm
        (fun p ↦ ‖(InvariantWeakW22T.raw I μ b (u n)).gradient p - G p‖)
          2 (MS.mu1 I μ b rho δ)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (eLpNorm (intrinsicHessianHilbertSchmidtNorm (I := I) hE
        (fun p ↦ (InvariantWeakW22T.raw I μ b (u n)).hessian p - Q p))
          2 (MS.mu2 I μ b rho δ)).toReal) atTop (𝓝 0) := by
  obtain ⟨a, G, Q, ha, hG, hQ⟩ := exists_ae_invariant_vector_limits_of_cauchy I μ b hu
  have hs := symmetricHessianVector_ae_eq_of_limit I μ b (fun k ↦ u (a k)) Q hQ
  have hQs : ∀ᵐ p ∂MS.mu2 I μ b rho δ, Tendsto
      (fun k ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u (a k))) p)
      atTop (𝓝 (symmetricHessianVector Q p)) := by
    filter_upwards [hQ, hs] with p hp heq
    rwa [heq]
  have hg := gradient_vector_limit_norm_convergence I μ b hu ha G hG
  have hh := hessian_vector_limit_norm_convergence I μ b hu ha (symmetricHessianVector Q) hQs
  have hg0 : (fun p ↦ ‖gradientFromVector I hE G p‖) = fun p ↦ ‖G p‖ :=
    funext (norm_gradientFromVector I hE G)
  have hh0 : intrinsicHessianHilbertSchmidtNorm (I := I) hE
      (hessianFromVector I hE (symmetricHessianVector Q)) =
        fun p ↦ ‖symmetricHessianVector Q p‖ :=
    funext (hessianFromVector_HSNorm I hE (symmetricHessianVector Q))
  have hgd (n : ℕ) :
      (fun p ↦ ‖(InvariantWeakW22T.raw I μ b (u n)).gradient p - gradientFromVector I hE G p‖) =
        fun p ↦ ‖gradientVector I hE A (InvariantWeakW22T.raw I μ b (u n)) p - G p‖ :=
    funext (gradientFromVector_norm_sub I hE A (InvariantWeakW22T.raw I μ b (u n)) G)
  have hhd (n : ℕ) : intrinsicHessianHilbertSchmidtNorm (I := I) hE
      (fun p ↦ (InvariantWeakW22T.raw I μ b (u n)).hessian p -
        hessianFromVector I hE (symmetricHessianVector Q) p) =
      fun p ↦ ‖hessianVector I hE A (InvariantWeakW22T.raw I μ b (u n)) p -
        symmetricHessianVector Q p‖ :=
    funext (hessianFromVector_HSNorm_sub I hE A
      (InvariantWeakW22T.raw I μ b (u n)) (symmetricHessianVector Q))
  refine ⟨gradientFromVector I hE G, hessianFromVector I hE (symmetricHessianVector Q),
    fun p v w ↦ hessianFromVector_symmetric I hE (symmetricHessianVector Q) p
      (symmetricHessianVector_symmetric Q p) v w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hg0] using hg.1
  · simpa only [hh0] using hh.1
  · simpa only [hgd] using hg.2.1
  · simpa only [hhd] using hh.2.1
  · simpa only [hgd] using hg.2.2
  · simpa only [hhd] using hh.2.2

end SteklovLean.InvariantFieldLimits

section AxiomCheck

/-- info: 'SteklovLean.InvariantFieldLimits.exists_ae_fibre_limit_of_summable_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.exists_ae_fibre_limit_of_summable_control

/-- info: 'SteklovLean.InvariantFieldLimits.tsum_eLpNorm_ne_top_of_half_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.tsum_eLpNorm_ne_top_of_half_bounds

/-- info: 'SteklovLean.InvariantFieldLimits.norm_memLp_and_tendsto_of_cauchy_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.norm_memLp_and_tendsto_of_cauchy_control

/-- info: 'SteklovLean.InvariantFieldLimits.gradient_eLpNorm_le_ofReal_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.gradient_eLpNorm_le_ofReal_norm

/-- info: 'SteklovLean.InvariantFieldLimits.hessian_eLpNorm_le_ofReal_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.hessian_eLpNorm_le_ofReal_norm

/-- info: 'SteklovLean.InvariantFieldLimits.gradientVector_raw_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.gradientVector_raw_sub

/-- info: 'SteklovLean.InvariantFieldLimits.hessianVector_raw_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.hessianVector_raw_sub

/-- info: 'SteklovLean.InvariantFieldLimits.exists_ae_invariant_vector_limits_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.exists_ae_invariant_vector_limits_of_cauchy

/-- info: 'SteklovLean.InvariantFieldLimits.gradient_vector_limit_norm_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.gradient_vector_limit_norm_convergence

/-- info: 'SteklovLean.InvariantFieldLimits.hessian_vector_limit_norm_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.hessian_vector_limit_norm_convergence

/-- info: 'SteklovLean.InvariantFieldLimits.gradientFromVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.gradientFromVector

/-- info: 'SteklovLean.InvariantFieldLimits.norm_gradientFromVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.norm_gradientFromVector

/-- info: 'SteklovLean.InvariantFieldLimits.gradientFromVector_apply_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.gradientFromVector_apply_basis

/-- info: 'SteklovLean.InvariantFieldLimits.gradientFromVector_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.gradientFromVector_sub

/-- info: 'SteklovLean.InvariantFieldLimits.gradientFromVector_gradientVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.gradientFromVector_gradientVector

/-- info: 'SteklovLean.InvariantFieldLimits.gradientFromVector_norm_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.gradientFromVector_norm_sub

/-- info: 'SteklovLean.InvariantFieldLimits.hessianFromVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.hessianFromVector

/-- info: 'SteklovLean.InvariantFieldLimits.hessianFromVector_apply_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.hessianFromVector_apply_basis

/-- info: 'SteklovLean.InvariantFieldLimits.hessianFromVector_HSNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.hessianFromVector_HSNorm

/-- info: 'SteklovLean.InvariantFieldLimits.hessianFromVector_hessianVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.hessianFromVector_hessianVector

/-- info: 'SteklovLean.InvariantFieldLimits.hessianFromVector_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.hessianFromVector_sub

/-- info: 'SteklovLean.InvariantFieldLimits.hessianFromVector_HSNorm_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.hessianFromVector_HSNorm_sub

/-- info: 'SteklovLean.InvariantFieldLimits.hessianFromVector_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.hessianFromVector_symmetric

/-- info: 'SteklovLean.InvariantFieldLimits.symmetricHessianVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.symmetricHessianVector

/-- info: 'SteklovLean.InvariantFieldLimits.symmetricHessianVector_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.symmetricHessianVector_symmetric

/-- info: 'SteklovLean.InvariantFieldLimits.symmetricHessianVector_ae_eq_of_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.symmetricHessianVector_ae_eq_of_limit

/-- info: 'SteklovLean.InvariantFieldLimits.exists_invariant_field_limits_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldLimits.exists_invariant_field_limits_of_cauchy

end AxiomCheck
