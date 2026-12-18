module

public import SteklovLean.LocalL2Exhaustion

@[expose] public section

/-!
# A single global scalar class for all local weak limits

The scalar projection has a genuine global weighted L² limit. Bounded chart
transport identifies its readings with the local scalar limits, so all weak
coefficient families differentiate the same function on the manifold.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.GlobalScalarWeakLimits

section Restriction

variable {α : Type*} [MeasurableSpace α] (ν : Measure α)

/-- Restrict a global L² class, with the canonical bounded map of measures. -/
def restrictGlobalL2 (S : Set α) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 (ν.restrict S) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by norm_num)
    (by simpa only [one_smul] using Measure.restrict_le_self (μ := ν) (s := S))

theorem restrictGlobalL2_coe_ae (S : Set α) (f : Lp ℝ 2 ν) :
    (restrictGlobalL2 ν S f : α → ℝ) =ᵐ[ν.restrict S] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by norm_num)
    (by simpa only [one_smul] using Measure.restrict_le_self (μ := ν) (s := S)) f

end Restriction

open CompactChartL2Transport GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
  LocalL2Exhaustion WeakDerivativeLimits ClosableManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Read a global weighted L² class in the Haar measure of a compact chart piece. -/
def weightedL2ToHaarL2 (c : M) (rho : M → ℝ)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target) :
    Lp ℝ 2 ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)) →L[ℝ]
      Lp ℝ 2 (μ.restrict K) :=
  (chartLpToHaarL2 I μ b c rho hrho hpos t hK hKT).comp
    (restrictGlobalL2 _ ((extChartAt I c).symm '' K))

/-- Global weighted a.e. representatives are read as the exact zero-extended
chartRep on compact subsets of chartU. Raw Borel measurability is not assumed. -/
theorem weightedL2ToHaarL2_coe_eq_chartRep (c : M) (rho : M → ℝ)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ chartU I c)
    (q : Lp ℝ 2 ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)))
    {f : M → ℝ}
    (hq : (q : M → ℝ) =ᵐ[(Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)] f) :
    (weightedL2ToHaarL2 I μ b c rho hrho hpos t hK (fun _ hx ↦ (hKU hx).1) q : E → ℝ)
      =ᵐ[μ.restrict K] chartRep I c f := by
  have hKT : K ⊆ (extChartAt I c).target := fun _ hx ↦ (hKU hx).1
  have hr := (restrictGlobalL2_coe_ae
    ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t))
    ((extChartAt I c).symm '' K) q).trans (ae_restrict_of_ae hq)
  have hp := comp_symm_ae_eq_of_compactWeighted_ae_eq I μ b c hrho hpos t hK hKT hr
  have hc := chartLpToHaarL2_coe_ae I μ b c rho hrho hpos t hK hKT
    (restrictGlobalL2 _ ((extChartAt I c).symm '' K) q)
  filter_upwards [hc.trans hp, ae_restrict_mem hK.measurableSet] with z hz hzK
  exact hz.trans (chartRep_eq_of_mem I c f (hKU hzK)).symm

/-- A globally weighted L² function is locally Haar-L² in each test domain. -/
theorem memLp_chartRep_of_weighted_memLp (c : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (t : ℝ)
    {f : M → ℝ}
    (hf : MemLp f 2 ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)))
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ chartU I c) :
    MemLp (chartRep I c f) 2 (μ.restrict K) :=
  (Lp.memLp (weightedL2ToHaarL2 I μ b c rho hrho hpos t hK
    (fun _ hx ↦ (hKU hx).1) (hf.toLp f))).ae_eq
      (weightedL2ToHaarL2_coe_eq_chartRep I μ b c rho hrho hpos t hK hKU
        (hf.toLp f) hf.coeFn_toLp)

/-- Global weighted L² convergence gives compact-local Haar-L² convergence
of arbitrary a.e.-equal scalar representatives in every chart. -/
theorem tendstoLocallyL2_chartRep_of_weightedL2 (c : M) (rho : M → ℝ)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (t : ℝ)
    {U : Set E} (hU : U ⊆ chartU I c)
    {q : ℕ → Lp ℝ 2 ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t))}
    {q₀ : Lp ℝ 2 ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t))}
    {f : ℕ → M → ℝ} {f₀ : M → ℝ}
    (hq : ∀ k, (q k : M → ℝ)
      =ᵐ[(Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)] f k)
    (h₀ : (q₀ : M → ℝ)
      =ᵐ[(Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)] f₀)
    (hlim : Tendsto q atTop (𝓝 q₀)) :
    TendstoLocallyL2 μ U (fun k ↦ chartRep I c (f k)) (chartRep I c f₀) := by
  intro K hK hKU
  let R := weightedL2ToHaarL2 I μ b c rho hrho hpos t hK
    (fun _ hx ↦ (hU (hKU hx)).1)
  have h := tendsto_iff_dist_tendsto_zero.mp (R.continuous.continuousAt.tendsto.comp hlim)
  simp only [Lp.dist_def] at h
  apply h.congr
  intro k
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_ae
    ((weightedL2ToHaarL2_coe_eq_chartRep I μ b c rho hrho hpos t hK
      (hKU.trans hU) (q k) (hq k)).sub
      (weightedL2ToHaarL2_coe_eq_chartRep I μ b c rho hrho hpos t hK
        (hKU.trans hU) q₀ h₀))

/-- The global scalar projection for any weak atlas, before continuity. -/
def valueToWeightedL2Linear (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) :
    InvariantWeakW22T I μ b rho δ hE A →ₗ[ℝ] Lp ℝ 2 (MS.mu0 I μ b rho δ) where
  toFun u := (InvariantWeakW22T.data I μ b u).value_mem.toLp _
  map_add' u v := MemLp.toLp_add (InvariantWeakW22T.data I μ b u).value_mem
    (InvariantWeakW22T.data I μ b v).value_mem
  map_smul' c u := MemLp.toLp_const_smul c (InvariantWeakW22T.data I μ b u).value_mem

theorem norm_valueToWeightedL2Linear_le (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    ‖valueToWeightedL2Linear I μ b rho δ hE A u‖ ≤ ‖u‖ := by
  change ‖(InvariantWeakW22T.data I μ b u).value_mem.toLp _‖ ≤ ‖u‖
  rw [Lp.norm_toLp, norm_invariantWeakW22T, invariantWeakW22GraphNorm]
  exact (le_add_of_nonneg_right (weakLpTerm_nonneg _ _)).trans
    (le_add_of_nonneg_right (weakLpTerm_nonneg _ _))

/-- Global scalar values are read with operator norm at most one. -/
def valueToWeightedL2 (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) :
    InvariantWeakW22T I μ b rho δ hE A →L[ℝ] Lp ℝ 2 (MS.mu0 I μ b rho δ) :=
  (valueToWeightedL2Linear I μ b rho δ hE A).mkContinuous 1
    (fun u ↦ by simpa only [one_mul] using norm_valueToWeightedL2Linear_le I μ b rho δ hE A u)

theorem valueToWeightedL2_coe_ae (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : InvariantWeakW22T I μ b rho δ hE A) :
    (valueToWeightedL2 I μ b rho δ hE A u : M → ℝ) =ᵐ[MS.mu0 I μ b rho δ]
      (InvariantWeakW22T.raw I μ b u).fn :=
  (InvariantWeakW22T.data I μ b u).value_mem.coeFn_toLp

/-- A compatible graph Cauchy sequence has one global weighted scalar L²
limit, with convergence also stated for the actual raw functions. -/
theorem exists_global_scalar_limit_of_cauchy
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    {u : ℕ → CompatibleWeakW22 I b F A μ rho δ hE} (hu : CauchySeq u) :
    ∃ q₀ : Lp ℝ 2 (MS.mu0 I μ b rho δ),
      Tendsto (fun k ↦ valueToWeightedL2 I μ b rho δ hE A (u k).1) atTop (𝓝 q₀) ∧
      Tendsto (fun k ↦ (eLpNorm
        (fun p ↦ (InvariantWeakW22T.raw I μ b (u k).1).fn p - q₀ p)
          2 (MS.mu0 I μ b rho δ)).toReal) atTop (𝓝 0) := by
  let V := (valueToWeightedL2 I μ b rho δ hE A).comp
    (compatibleSubmodule I b F A μ rho δ hE).subtypeL
  obtain ⟨q₀, hlim⟩ := cauchySeq_tendsto_of_complete (V.uniformContinuous.comp_cauchySeq hu)
  refine ⟨q₀, hlim, ?_⟩
  have h := tendsto_iff_dist_tendsto_zero.mp hlim
  simp only [Lp.dist_def] at h
  apply h.congr
  intro k
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [valueToWeightedL2_coe_ae I μ b rho δ hE A (u k).1] with p hp
  exact congrArg (fun a : ℝ ↦ a - q₀ p) hp

/-- Every independently chosen local scalar limit is the chart reading of
the global weighted scalar limit, up to the precise Haar-a.e. relation. -/
theorem local_scalar_limit_eq_global
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ)
    {u : ℕ → CompatibleWeakW22 I b F A μ rho δ hE}
    {q₀ : Lp ℝ 2 (MS.mu0 I μ b rho δ)}
    (hq₀ : Tendsto (fun k ↦ valueToWeightedL2 I μ b rho δ hE A (u k).1) atTop (𝓝 q₀))
    {f₀ : E → ℝ}
    (hmem : ∀ K : Set E, IsCompact K → K ⊆ WeakW22Atlas.testDomain I A n →
      MemLp f₀ 2 (μ.restrict K))
    (hlim : TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
      (fun k ↦ chartRep I (A.centres n) (InvariantWeakW22T.raw I μ b (u k).1).fn) f₀) :
    f₀ =ᵐ[μ.restrict (WeakW22Atlas.testDomain I A n)] chartRep I (A.centres n) q₀ := by
  refine ae_eq_of_locallyL2_limits μ (WeakW22Atlas.isOpen_testDomain I A n)
    (fun k K hK hKU ↦ (((InvariantWeakW22T.data I μ b (u k).1).weak_reading n 0 0).2
      K hK hKU).1) hmem ?_ hlim ?_
  · intro K hK hKU
    exact memLp_chartRep_of_weighted_memLp I μ b (A.centres n) hrho hpos (2 * δ)
      (Lp.memLp q₀) hK (hKU.trans (testDomain_subset_chartU I A n))
  · exact tendstoLocallyL2_chartRep_of_weightedL2 I μ b (A.centres n) rho hrho hpos (2 * δ)
      (testDomain_subset_chartU I A n)
      (fun k ↦ valueToWeightedL2_coe_ae I μ b rho δ hE A (u k).1)
      (.of_forall (fun _ ↦ rfl)) hq₀

/-- All local weak coefficient families differentiate a single constructed
global weighted L² scalar class. Scalar convergence is global, and scalar,
first and second readings converge compact-locally on every entire testDomain. -/
theorem exists_global_scalar_weak_chart_limits
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    {u : ℕ → CompatibleWeakW22 I b F A μ rho δ hE} (hu : CauchySeq u) :
    ∃ (q₀ : Lp ℝ 2 (MS.mu0 I μ b rho δ))
      (g₀ : ℕ → Fin 2 → E → ℝ) (h₀ : ℕ → Fin 2 → Fin 2 → E → ℝ),
      Tendsto (fun k ↦ valueToWeightedL2 I μ b rho δ hE A (u k).1) atTop (𝓝 q₀) ∧
      Tendsto (fun k ↦ (eLpNorm
        (fun p ↦ (InvariantWeakW22T.raw I μ b (u k).1).fn p - q₀ p)
          2 (MS.mu0 I μ b rho δ)).toReal) atTop (𝓝 0) ∧
      (∀ n i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (chartRep I (A.centres n) q₀) (g₀ n i) (h₀ n i j)
        (b i) (b j) (WeakW22Atlas.testDomain I A n)) ∧
      (∀ n, TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
        (fun k ↦ chartRep I (A.centres n) (InvariantWeakW22T.raw I μ b (u k).1).fn)
        (chartRep I (A.centres n) q₀)) ∧
      (∀ n i, TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
        (fun k ↦ gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b (u k).1) n i) (g₀ n i)) ∧
      (∀ n i j, TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
        (fun k ↦ rawSecondChartReading I (InvariantWeakW22T.raw I μ b (u k).1) n i j) (h₀ n i j)) := by
  obtain ⟨q₀, hq₀, hraw⟩ := exists_global_scalar_limit_of_cauchy I μ b F rho δ hE A hu
  have hf : ∀ n, TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
      (fun k ↦ chartRep I (A.centres n) (InvariantWeakW22T.raw I μ b (u k).1).fn)
      (chartRep I (A.centres n) q₀) := by
    intro n
    exact tendstoLocallyL2_chartRep_of_weightedL2 I μ b (A.centres n) rho hrho hpos (2 * δ)
      (testDomain_subset_chartU I A n)
      (fun k ↦ valueToWeightedL2_coe_ae I μ b rho δ hE A (u k).1)
      (.of_forall (fun _ ↦ rfl)) hq₀
  have hmem : ∀ n (K : Set E), IsCompact K → K ⊆ WeakW22Atlas.testDomain I A n →
      MemLp (chartRep I (A.centres n) q₀) 2 (μ.restrict K) := by
    intro n K hK hKU
    exact memLp_chartRep_of_weighted_memLp I μ b (A.centres n) hrho hpos (2 * δ)
      (Lp.memLp q₀) hK (hKU.trans (testDomain_subset_chartU I A n))
  choose f g h hw _ hg hh using fun n ↦
    exists_weak_family_on_testDomain_of_cauchy I μ b F rho δ hE hrho hpos A n hu
  refine ⟨q₀, g, h, hq₀, hraw, ?_, hf, hg, hh⟩
  intro n i j
  exact weakSecond_of_tendstoLocallyL2 μ
    (fun k ↦ (InvariantWeakW22T.data I μ b (u k).1).weak_reading n i j)
    (fun K hK hKU ↦ ⟨hmem n K hK hKU, ((hw n i j).2 K hK hKU).2⟩)
    (hf n) (hg n i) (hh n i j)

/-- info: 'SteklovLean.GlobalScalarWeakLimits.restrictGlobalL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restrictGlobalL2

/-- info: 'SteklovLean.GlobalScalarWeakLimits.restrictGlobalL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restrictGlobalL2_coe_ae

/-- info: 'SteklovLean.GlobalScalarWeakLimits.weightedL2ToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightedL2ToHaarL2

/-- info: 'SteklovLean.GlobalScalarWeakLimits.weightedL2ToHaarL2_coe_eq_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightedL2ToHaarL2_coe_eq_chartRep

/-- info: 'SteklovLean.GlobalScalarWeakLimits.memLp_chartRep_of_weighted_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms memLp_chartRep_of_weighted_memLp

/-- info: 'SteklovLean.GlobalScalarWeakLimits.tendstoLocallyL2_chartRep_of_weightedL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendstoLocallyL2_chartRep_of_weightedL2

/-- info: 'SteklovLean.GlobalScalarWeakLimits.valueToWeightedL2Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueToWeightedL2Linear

/-- info: 'SteklovLean.GlobalScalarWeakLimits.norm_valueToWeightedL2Linear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_valueToWeightedL2Linear_le

/-- info: 'SteklovLean.GlobalScalarWeakLimits.valueToWeightedL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueToWeightedL2

/-- info: 'SteklovLean.GlobalScalarWeakLimits.valueToWeightedL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueToWeightedL2_coe_ae

/-- info: 'SteklovLean.GlobalScalarWeakLimits.exists_global_scalar_limit_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_global_scalar_limit_of_cauchy

/-- info: 'SteklovLean.GlobalScalarWeakLimits.local_scalar_limit_eq_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms local_scalar_limit_eq_global

/-- info: 'SteklovLean.GlobalScalarWeakLimits.exists_global_scalar_weak_chart_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_global_scalar_weak_chart_limits

end SteklovLean.GlobalScalarWeakLimits
