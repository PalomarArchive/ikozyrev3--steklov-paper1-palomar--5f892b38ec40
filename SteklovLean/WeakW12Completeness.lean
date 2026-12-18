module

public import SteklovLean.WeakW12ChartReadings

@[expose] public section

/-! # Completeness of the full weighted first-order weak graph

The actual scalar and fibre limits retain every physical chart's weak first
identity. Their two original energies give convergence in the exact quadratic
seminorm. Completeness is proved for actual weak representatives and their
Hausdorff quotient, without a smooth approximation or second derivative premise.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12Completeness
open WeakW12Carrier WeakW12Quadratic WeakW12ScalarClasses WeakW12FieldLimits
open WeakW12ChartReadings WeakFirstChartSemantics GenuineWeakW22
open ClosableManifold InvariantFieldChartLimits GlobalScalarWeakLimits WeakDerivativeLimits

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {rho : M → ℝ} {δ : ℝ}

/-- Actual fibre limits and bounded chart readers agree on every compact
target piece. This proves both local membership and convergence of the readings. -/
theorem chart_gradient_mem_and_tendsto
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {u : ℕ → Carrier I μ b rho δ} (hu : CauchySeq u)
    {a : ℕ → ℕ} (ha : StrictMono a) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (hG : ∀ᵐ p ∂MS.mu1 I μ b rho δ,
      Tendsto (fun k ↦ (raw I μ b (u (a k))).2 p) atTop (𝓝 (G p)))
    (c : M) (i : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) :
    MemLp (gradientFieldChartReading I b c G i) 2 (μ.restrict K) ∧
      Tendsto (fun n ↦ (eLpNorm (fun z ↦
        gradientFieldChartReading I b c (raw I μ b (u n)).2 i z -
          gradientFieldChartReading I b c G i z) 2 (μ.restrict K)).toReal) atTop (𝓝 0) := by
  obtain ⟨q, hq⟩ := exists_chart_gradient_limit I μ b c i hrho hpos hK hKT hu
  have hp : ∀ᵐ z ∂μ.restrict K, Tendsto
      (fun k ↦ gradientFieldChartReading I b c (raw I μ b (u (a k))).2 i z)
      atTop (𝓝 (gradientFieldChartReading I b c G i z)) := by
    have h := ae_comp_symm_of_compactWeighted_ae I μ b c hrho hpos (2 * δ + 2)
      hK hKT (P := fun p ↦ Tendsto (fun k ↦ (raw I μ b (u (a k))).2 p) atTop (𝓝 (G p)))
      (ae_restrict_of_ae hG)
    filter_upwards [h] with z hz
    exact ((continuous_id.clm_apply continuous_const).tendsto
      (G ((extChartAt I c).symm z))).comp hz
  have hm (n : ℕ) : MemLp (gradientFieldChartReading I b c (raw I μ b (u n)).2 i)
      2 (μ.restrict K) :=
    (Lp.memLp (gradientToHaarL2 I μ b c i hrho hpos hK hKT (u n))).ae_eq
      (gradientToHaarL2_coe_ae I μ b c i hrho hpos hK hKT (u n))
  have he : gradientFieldChartReading I b c G i =ᵐ[μ.restrict K] q :=
    ae_eq_of_pointwise_and_L2_limits (μ.restrict K) (fun k ↦ hm (a k)) (Lp.memLp q)
      (hq.comp ha.tendsto_atTop) hp
  refine ⟨(Lp.memLp q).ae_eq he.symm, ?_⟩
  apply hq.congr
  intro n
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_ae (he.mono fun z hz ↦
    congrArg (fun x : ℝ ↦ gradientFieldChartReading I b c (raw I μ b (u n)).2 i z - x) hz.symm)

/-- The constructed original scalar/covector limit retains all weak first
identities. The target weak contract is a conclusion, not an input. -/
theorem hasWeakDifferential_of_cauchy_limits
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {u : ℕ → Carrier I μ b rho δ} (hu : CauchySeq u)
    {a : ℕ → ℕ} (ha : StrictMono a) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (hG : ∀ᵐ p ∂MS.mu1 I μ b rho δ,
      Tendsto (fun k ↦ (raw I μ b (u (a k))).2 p) atTop (𝓝 (G p)))
    (q : Lp ℝ 2 (MS.mu0 I μ b rho δ))
    (hq : Tendsto (fun k ↦ (valueToW02 I μ b (u k) : Lp ℝ 2 (MS.mu0 I μ b rho δ)))
      atTop (𝓝 q)) :
    HasWeakDifferential I μ b q G := by
  intro c i
  apply weakLine_of_tendstoLocallyL2 μ (fun n ↦ (data I μ b (u n)).weak c i)
  · intro K hK hKU
    exact ⟨memLp_chartRep_of_weighted_memLp I μ b c hrho hpos (2 * δ) (Lp.memLp q) hK hKU,
      (chart_gradient_mem_and_tendsto I μ b hrho hpos hu ha G hG c i hK
        (hKU.trans (chartU_subset_target I c))).1⟩
  · exact tendstoLocallyL2_chartRep_of_weightedL2 I μ b c rho hrho hpos (2 * δ) Subset.rfl
      (fun k ↦ (data I μ b (u k)).value_mem.coeFn_toLp) (Eventually.of_forall fun _ ↦ rfl) hq
  · intro K hK hKU
    exact (chart_gradient_mem_and_tendsto I μ b hrho hpos hu ha G hG c i hK
      (hKU.trans (chartU_subset_target I c))).2

/-- Every Cauchy sequence has a limit which is an actual finite first-order
weak scalar/covector pair, in the exact original quadratic energy. -/
theorem exists_weak_limit_of_cauchy
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {u : ℕ → Carrier I μ b rho δ} (hu : CauchySeq u) :
    ∃ v : Carrier I μ b rho δ, Tendsto u atTop (𝓝 v) := by
  obtain ⟨a, G, ha, hG⟩ := exists_ae_gradient_limit_of_cauchy I μ b hu
  obtain ⟨q, hq, hf⟩ := exists_scalar_limit_of_cauchy I μ b hu
  obtain ⟨hm, _, hg⟩ := gradient_limit_norm_convergence I μ b hu ha G hG
  have hw := hasWeakDifferential_of_cauchy_limits I μ b hrho hpos hu ha G hG q hq
  let v : Carrier I μ b rho δ :=
    (show ↥(submodule I μ b rho δ) from ⟨(q, G), ⟨hw, Lp.memLp q, hm⟩⟩)
  refine ⟨v, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have he (n : ℕ) : dist (u n) v = Real.sqrt
      (((eLpNorm (fun p ↦ (raw I μ b (u n)).1 p - q p) 2 (MS.mu0 I μ b rho δ)).toReal) ^ 2 +
      ((eLpNorm (fun p ↦ ‖(raw I μ b (u n)).2 p - G p‖) 2 (MS.mu1 I μ b rho δ)).toReal) ^ 2) := by
    rw [dist_eq_norm, norm_eq_energyNorm]
    rfl
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp ((hf.pow 2).add (hg.pow 2))
  simpa only [Function.comp_def, he, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_zero] using ht

/-- Completeness of the full weak first-order carrier follows from the
constructed weak limit, for every continuous strictly positive weight. -/
theorem completeSpace_weakCarrier
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    CompleteSpace (Carrier I μ b rho δ) :=
  Metric.complete_of_cauchySeq_tendsto
    (fun _ hu ↦ exists_weak_limit_of_cauchy I μ b hrho hpos hu)

/-- The full first-order weak space of scalar a.e. classes is complete in
the exact original quadratic norm. Smooth density is a separate theorem. -/
theorem completeSpace_weakSeparated
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    CompleteSpace (SeparationQuotient (Carrier I μ b rho δ)) := by
  let := completeSpace_weakCarrier I μ b (δ := δ) hrho hpos
  infer_instance

end SteklovLean.WeakW12Completeness

/-- info: 'SteklovLean.WeakW12Completeness.chart_gradient_mem_and_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Completeness.chart_gradient_mem_and_tendsto

/-- info: 'SteklovLean.WeakW12Completeness.hasWeakDifferential_of_cauchy_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Completeness.hasWeakDifferential_of_cauchy_limits

/-- info: 'SteklovLean.WeakW12Completeness.exists_weak_limit_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Completeness.exists_weak_limit_of_cauchy

/-- info: 'SteklovLean.WeakW12Completeness.completeSpace_weakCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Completeness.completeSpace_weakCarrier

/-- info: 'SteklovLean.WeakW12Completeness.completeSpace_weakSeparated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Completeness.completeSpace_weakSeparated
