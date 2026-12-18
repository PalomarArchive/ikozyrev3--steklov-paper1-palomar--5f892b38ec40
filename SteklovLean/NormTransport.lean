module

/-
Scratch file: the manifold Sobolev norm of a chart-supported function, bounded by the
Euclidean norms of its coordinate representation.
-/
public import SteklovLean.ClosableManifold

@[expose] public section

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold

noncomputable section

namespace SteklovLean.NormTransport

open SteklovLean SteklovLean.Pointwise SteklovLean.MS SteklovLean.ClosableManifold

/-! ## 0. A continuous strictly positive weight is bounded ABOVE on a compact -/

/-- **The upper companion of `ClosableManifold.exists_pos_le_wt`.** -/
theorem exists_wt_le {N : Type*} [TopologicalSpace N] {r : N → ℝ}
    (hcont : Continuous r) (hpos : ∀ x, 0 < r x) (t : ℝ) {K : Set N} (hK : IsCompact K) :
    ∃ w : ℝ, 0 < w ∧ ∀ z ∈ K, wt r t z ≤ ENNReal.ofReal w := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · have hc : Continuous fun x ↦ r x ^ t := hcont.rpow_const fun x ↦ Or.inl (hpos x).ne'
    obtain ⟨x₀, hx₀K, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
    refine ⟨r x₀ ^ t, Real.rpow_pos_of_pos (hpos x₀) t, fun z hz ↦ ?_⟩
    rw [wt_eq_ofReal_rpow (hpos z) t]
    exact ENNReal.ofReal_le_ofReal (isMaxOn_iff.mp hmax z hz)

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E) (rho : M → ℝ) (δ : ℝ)

/-! ## 1. The compact piece `S` of the manifold -/

set_option linter.unusedSectionVars false in
/-- the image of a compact piece of the chart is compact -/
theorem isCompact_chartPiece (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) : IsCompact ((extChartAt I x₀).symm '' K) :=
  hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono
    (hKsub.trans (chartU_subset_target I x₀)))

set_option linter.unusedSectionVars false in
/-- and it sits inside the source of the chart -/
theorem chartPiece_subset_source (x₀ : M) {K : Set E} (hKsub : K ⊆ chartU I x₀) :
    (extChartAt I x₀).symm '' K ⊆ (chartAt H x₀).source := by
  rintro _ ⟨y, hy, rfl⟩
  have := (extChartAt I x₀).map_target (chartU_subset_target I x₀ (hKsub hy))
  rwa [extChartAt_source] at this

set_option linter.unusedSectionVars false in
/-- **the support condition, read in the chart**: a function vanishing off the piece `S` has a
coordinate representation vanishing off `K` -/
theorem notMem_chartPiece_of_notMem (x₀ : M) {K : Set E} (hKsub : K ⊆ chartU I x₀)
    {y : E} (hyT : y ∈ (extChartAt I x₀).target) (hyK : y ∉ K) :
    (extChartAt I x₀).symm y ∉ (extChartAt I x₀).symm '' K := by
  rintro ⟨k, hk, hEq⟩
  refine hyK ?_
  have hkT : k ∈ (extChartAt I x₀).target := chartU_subset_target I x₀ (hKsub hk)
  have : y = k := by
    rw [← (extChartAt I x₀).right_inv hyT, ← (extChartAt I x₀).right_inv hkT, hEq]
  rwa [this]

/-! ## 2. (A) The zeroth term, at the level of the `lintegral` -/

set_option linter.unusedSectionVars false in
/-- **The weighted `L²` mass on the manifold of a function supported in one chart is at most the
Lebesgue mass of its coordinate representation on `K`**, up to two constants: an upper bound for
the Riemannian density and an upper bound for the weight, both on the compact piece. -/
theorem lintegral_sq_le_chart (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {g : M → ℝ} (hg : Measurable g)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → g p = 0)
    {t : ℝ} (hwm : Measurable (wt rho t)) {C w : ℝ}
    (hup : ∀ y ∈ K, riemannianChartDensity I b x₀ y ≤ ENNReal.ofReal C)
    (hwup : ∀ y ∈ K, wt rho t ((extChartAt I x₀).symm y) ≤ ENNReal.ofReal w) :
    ∫⁻ p, ‖g p‖ₑ ^ (2:ℝ) ∂((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))
      ≤ ENNReal.ofReal C * ENNReal.ofReal w
          * ∫⁻ y, ‖chartRep I x₀ g y‖ₑ ^ (2:ℝ) ∂(μ.restrict K) := by
  have hKt : K ⊆ (extChartAt I x₀).target := hKsub.trans (chartU_subset_target I x₀)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hsrc : MeasurableSet ((chartAt H x₀).source) := (chartAt H x₀).open_source.measurableSet
  have hsqm : Measurable (fun z : M ↦ ‖g z‖ₑ ^ (2:ℝ)) := by fun_prop
  have hFm : Measurable (fun z : M ↦ wt rho t z * ‖g z‖ₑ ^ (2:ℝ)) := hwm.mul hsqm
  -- off the chart source `g` vanishes, hence so does the integrand
  have hgz : ∀ p, p ∉ (chartAt H x₀).source → g p = 0 := fun p hp ↦
    hsupp p (fun hmem ↦ hp (chartPiece_subset_source I x₀ hKsub hmem))
  have hzero : ∀ p, p ∉ (chartAt H x₀).source → wt rho t p * ‖g p‖ₑ ^ (2:ℝ) = 0 := by
    intro p hp
    rw [hgz p hp]
    simp
  have hred : ∫⁻ p, wt rho t p * ‖g p‖ₑ ^ (2:ℝ) ∂(riemannianMeasure (M := M) I μ b)
      = ∫⁻ p in (chartAt H x₀).source, wt rho t p * ‖g p‖ₑ ^ (2:ℝ)
          ∂(riemannianMeasure (M := M) I μ b) := by
    rw [← lintegral_indicator hsrc]
    refine lintegral_congr (fun p ↦ ?_)
    by_cases hp : p ∈ (chartAt H x₀).source
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp, hzero p hp]
  have hFsupp : ∀ y ∈ (extChartAt I x₀).target, y ∉ K →
      (fun z : M ↦ wt rho t z * ‖g z‖ₑ ^ (2:ℝ)) ((extChartAt I x₀).symm y) = 0 := by
    intro y hyT hyK
    show wt rho t ((extChartAt I x₀).symm y) * ‖g ((extChartAt I x₀).symm y)‖ₑ ^ (2:ℝ) = 0
    rw [hsupp _ (notMem_chartPiece_of_notMem I x₀ hKsub hyT hyK)]
    simp
  calc ∫⁻ p, ‖g p‖ₑ ^ (2:ℝ) ∂((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))
      = ∫⁻ p, wt rho t p * ‖g p‖ₑ ^ (2:ℝ) ∂(riemannianMeasure (M := M) I μ b) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hwm hsqm]
        rfl
    _ = ∫⁻ p in (chartAt H x₀).source, wt rho t p * ‖g p‖ₑ ^ (2:ℝ)
          ∂(riemannianMeasure (M := M) I μ b) := hred
    _ ≤ ENNReal.ofReal C * ∫⁻ y in K,
          wt rho t ((extChartAt I x₀).symm y) * ‖g ((extChartAt I x₀).symm y)‖ₑ ^ (2:ℝ) ∂μ :=
        ChartTransport.lintegral_le_chart I μ b x₀ hK hKt hFm hFsupp hup
    _ ≤ ENNReal.ofReal C * ∫⁻ y in K,
          ENNReal.ofReal w * ‖chartRep I x₀ g y‖ₑ ^ (2:ℝ) ∂μ := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' hKm (fun y hy ↦ ?_))
        rw [chartRep_eq_of_mem I x₀ g (hKsub hy)]
        exact mul_le_mul' (hwup y hy) le_rfl
    _ = ENNReal.ofReal C * ENNReal.ofReal w
          * ∫⁻ y, ‖chartRep I x₀ g y‖ₑ ^ (2:ℝ) ∂(μ.restrict K) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]

/-! ## 3. (A) The zeroth term, as an inequality between `L²` norms -/

set_option linter.unusedSectionVars false in
/-- **(A), with explicit constants.**  All bounds are in `ℝ≥0∞`; no `toReal` appears, because
`ENNReal.toReal ⊤ = 0` would make an infinite norm satisfy the bound. -/
theorem eLpNorm_le_chart (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {g : M → ℝ} (hg : Measurable g)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → g p = 0)
    {t : ℝ} (hwm : Measurable (wt rho t)) {C w : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hup : ∀ y ∈ K, riemannianChartDensity I b x₀ y ≤ ENNReal.ofReal C)
    (hwup : ∀ y ∈ K, wt rho t ((extChartAt I x₀).symm y) ≤ ENNReal.ofReal w) :
    eLpNorm g 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))
      ≤ ENNReal.ofReal (Real.sqrt (C * w)) * eLpNorm (chartRep I x₀ g) 2 (μ.restrict K) := by
  have hkey := lintegral_sq_le_chart I μ b rho x₀ hK hKsub hg hsupp hwm hup hwup
  have hCw : ENNReal.ofReal C * ENNReal.ofReal w = ENNReal.ofReal (C * w) :=
    (ENNReal.ofReal_mul hC).symm
  rw [hCw] at hkey
  have htwo : ((2:ℝ≥0∞)).toReal = 2 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (measurable_chartRep I x₀ hg).aestronglyMeasurable, htwo]
  calc (∫⁻ p, ‖g p‖ₑ ^ (2:ℝ)
          ∂((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))) ^ (1 / (2:ℝ))
      ≤ (ENNReal.ofReal (C * w)
          * ∫⁻ y, ‖chartRep I x₀ g y‖ₑ ^ (2:ℝ) ∂(μ.restrict K)) ^ (1 / (2:ℝ)) :=
        ENNReal.rpow_le_rpow hkey (by norm_num)
    _ = ENNReal.ofReal (C * w) ^ (1 / (2:ℝ))
          * (∫⁻ y, ‖chartRep I x₀ g y‖ₑ ^ (2:ℝ) ∂(μ.restrict K)) ^ (1 / (2:ℝ)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (C * w))
          * (∫⁻ y, ‖chartRep I x₀ g y‖ₑ ^ (2:ℝ) ∂(μ.restrict K)) ^ (1 / (2:ℝ)) := by
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]

set_option linter.unusedSectionVars false in
/-- **(A), the packaged form: ONE constant for the whole compact piece.**  Depends only on
`x₀`, `K`, `rho` and the exponent `t` — not on `g`. -/
theorem exists_eLpNorm_le_chart (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : M → ℝ, Measurable g →
      (∀ p, p ∉ (extChartAt I x₀).symm '' K → g p = 0) →
      eLpNorm g 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))
        ≤ ENNReal.ofReal C * eLpNorm (chartRep I x₀ g) 2 (μ.restrict K) := by
  have hKt : K ⊆ (extChartAt I x₀).target := hKsub.trans (chartU_subset_target I x₀)
  obtain ⟨C, hCpos, hup⟩ := ChartTransport.exists_bound_density_on_compact I b x₀ hK hKt
  obtain ⟨w, hwpos, hwup⟩ :=
    exists_wt_le hrhoc hrhop t (isCompact_chartPiece I x₀ hK hKsub)
  refine ⟨Real.sqrt (C * w), Real.sqrt_nonneg _, fun g hg hsupp ↦ ?_⟩
  exact eLpNorm_le_chart I μ b rho x₀ hK hKsub hg hsupp
    (measurable_wt hrhoc.measurable t) hCpos.le hwpos.le hup
    (fun y hy ↦ hwup _ ⟨y, hy, rfl⟩)

/-! ## 4. (B) The pointwise half: `|dh|_g`, read in the chart, is dominated by the components -/

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **The pointwise half of (B).**  On `K` the transported `|dh|_g` is at most `C₀` times the sum
of the absolute values of the coordinate components — with `C₀` the ONE constant that
`RiemannianGradient.exists_uniform_coord_bound` supplies for the whole compact piece. -/
theorem chartRep_dfNorm_le (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) {K : Set E} (hKsub : K ⊆ chartU I x₀)
    {h : M → ℝ} (hh : MDifferentiable I 𝓘(ℝ, ℝ) h) {C₀ : ℝ}
    (hC₀ : ∀ p ∈ (extChartAt I x₀).symm '' K, ∀ ξ : TangentSpace I p →L[ℝ] ℝ,
      ‖ξ‖ ≤ C₀ * ∑ i, |ξ (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i p)|)
    {y : E} (hy : y ∈ K) :
    chartRep I x₀ (dfNorm I h) y ≤ C₀ * sumComp I x₀ eb h y := by
  have hyU : y ∈ chartU I x₀ := hKsub hy
  rw [chartRep_eq_of_mem I x₀ _ hyU]
  have hbound := hC₀ ((extChartAt I x₀).symm y) ⟨y, hy, rfl⟩
    (mvfderiv I h ((extChartAt I x₀).symm y))
  refine le_trans hbound (le_of_eq ?_)
  congr 1
  show (∑ i, |mvfderiv I h ((extChartAt I x₀).symm y)
      (frame (trivializationAt E (TangentSpace I (M := M)) x₀) eb i
        ((extChartAt I x₀).symm y))|) = ∑ i, |compRep I x₀ eb i h y|
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [compRep_eq I x₀ eb i hh hyU]

/-! ## 5. (B) The gradient term -/

set_option linter.unusedSectionVars false in
/-- the triangle inequality for `eLpNorm` over the `Finset` of components -/
theorem eLpNorm_sumComp_le (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) (ν : Measure E) (h : M → ℝ) :
    eLpNorm (sumComp I x₀ eb h) 2 ν ≤ ∑ i, eLpNorm (compRep I x₀ eb i h) 2 ν := by
  classical
  have hmeas : ∀ i ∈ (Finset.univ : Finset ι'),
      AEStronglyMeasurable (fun y ↦ |compRep I x₀ eb i h y|) ν :=
    fun i _ ↦ Continuous.comp_aestronglyMeasurable continuous_abs
      (measurable_compRep I x₀ eb i).aestronglyMeasurable
  have hEq : sumComp I x₀ eb h = ∑ i : ι', fun y ↦ |compRep I x₀ eb i h y| := by
    funext y; simp [sumComp]
  rw [hEq]
  refine (eLpNorm_sum_le (by norm_num)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have habs : (fun y ↦ |compRep I x₀ eb i h y|) = fun y ↦ ‖compRep I x₀ eb i h y‖ := by
    funext y; rw [Real.norm_eq_abs]
  rw [habs, eLpNorm_norm _ (measurable_compRep I x₀ eb i).aestronglyMeasurable]

open SteklovLean.RiemannianGradient in
set_option linter.unusedSectionVars false in
/-- **(B), THE MAIN ONE.**  For a `C¹` function with continuous gradient whose differential
vanishes off the compact piece `S = (extChartAt I x₀).symm '' K`, the weighted `L²` norm of
`|dh|_g` on the manifold is at most ONE constant times the sum, over the coordinate directions, of
the Euclidean `L²` norms of the components of the coordinate representation on `K`.  The constant
depends only on `x₀`, `K`, `eb`, `rho` and the exponent `t`. -/
theorem exists_eLpNorm_dfNorm_le_sum (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀)
    (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : M → ℝ, HasContGrad I h →
      (∀ p, p ∉ (extChartAt I x₀).symm '' K → dfNorm I h p = 0) →
      eLpNorm (dfNorm I h) 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))
        ≤ ENNReal.ofReal C * ∑ i, eLpNorm (compRep I x₀ eb i h) 2 (μ.restrict K) := by
  classical
  obtain ⟨C₁, hC₁, hA⟩ := exists_eLpNorm_le_chart I μ b rho x₀ hK hKsub hrhoc hrhop t
  obtain ⟨C₀, hC₀, hpt⟩ :=
    exists_uniform_coord_bound (trivializationAt E (TangentSpace I (M := M)) x₀) eb
      (isCompact_chartPiece I x₀ hK hKsub) (chartPiece_subset_source I x₀ hKsub)
  refine ⟨C₁ * C₀, by positivity, fun h hcg hsupp ↦ ?_⟩
  have hmeas : Measurable (dfNorm I h) := hcg.measurable_dfNorm I
  -- (A), applied to `|dh|_g`
  have step1 : eLpNorm (dfNorm I h) 2
        ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))
      ≤ ENNReal.ofReal C₁ * eLpNorm (chartRep I x₀ (dfNorm I h)) 2 (μ.restrict K) :=
    hA (dfNorm I h) hmeas hsupp
  -- the pointwise bound, integrated
  have hpw : eLpNorm (chartRep I x₀ (dfNorm I h)) 2 (μ.restrict K)
      ≤ eLpNorm (C₀ • sumComp I x₀ eb h) 2 (μ.restrict K) := by
    refine eLpNorm_mono_ae (measurable_chartRep I x₀ hmeas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy
    have hle := chartRep_dfNorm_le I x₀ eb hKsub hcg.1 hpt hy
    have hnn : 0 ≤ chartRep I x₀ (dfNorm I h) y := by
      rw [chartRep_eq_of_mem I x₀ _ (hKsub hy)]
      exact dfNorm_nonneg I _ _
    have hnn2 : 0 ≤ C₀ * sumComp I x₀ eb h y :=
      mul_nonneg hC₀ (Finset.sum_nonneg (fun i _ ↦ abs_nonneg _))
    show |chartRep I x₀ (dfNorm I h) y| ≤ |C₀ * sumComp I x₀ eb h y|
    rw [abs_of_nonneg hnn, abs_of_nonneg hnn2]
    exact hle
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC₀] at hpw
  calc eLpNorm (dfNorm I h) 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))
      ≤ ENNReal.ofReal C₁ * eLpNorm (chartRep I x₀ (dfNorm I h)) 2 (μ.restrict K) := step1
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₀ * eLpNorm (sumComp I x₀ eb h) 2 (μ.restrict K)) :=
        mul_le_mul' le_rfl hpw
    _ ≤ ENNReal.ofReal C₁
          * (ENNReal.ofReal C₀ * ∑ i, eLpNorm (compRep I x₀ eb i h) 2 (μ.restrict K)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (eLpNorm_sumComp_le I x₀ eb _ h))
    _ = ENNReal.ofReal (C₁ * C₀) * ∑ i, eLpNorm (compRep I x₀ eb i h) 2 (μ.restrict K) := by
        rw [ENNReal.ofReal_mul hC₁, mul_assoc]

/-! ## 6. The two Sobolev measures, and the support hypothesis under `T2Space` -/

set_option linter.unusedSectionVars false in
/-- (A) for the `j = 0` measure `mu0` (exponent `2δ`) -/
theorem exists_eLpNorm_le_chart_mu0 (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : M → ℝ, Measurable g →
      (∀ p, p ∉ (extChartAt I x₀).symm '' K → g p = 0) →
      eLpNorm g 2 (mu0 I μ b rho δ)
        ≤ ENNReal.ofReal C * eLpNorm (chartRep I x₀ g) 2 (μ.restrict K) :=
  exists_eLpNorm_le_chart I μ b rho x₀ hK hKsub hrhoc hrhop (2 * δ)

set_option linter.unusedSectionVars false in
/-- (A) for the `j = 1` measure `mu1` (exponent `2δ + 2`) -/
theorem exists_eLpNorm_le_chart_mu1 (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : M → ℝ, Measurable g →
      (∀ p, p ∉ (extChartAt I x₀).symm '' K → g p = 0) →
      eLpNorm g 2 (mu1 I μ b rho δ)
        ≤ ENNReal.ofReal C * eLpNorm (chartRep I x₀ g) 2 (μ.restrict K) :=
  exists_eLpNorm_le_chart I μ b rho x₀ hK hKsub hrhoc hrhop (2 * δ + 2)

set_option linter.unusedSectionVars false in
/-- **(B) for the gradient measure `mu1`.** -/
theorem exists_eLpNorm_dfNorm_le_sum_mu1 (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀)
    (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : M → ℝ, HasContGrad I h →
      (∀ p, p ∉ (extChartAt I x₀).symm '' K → dfNorm I h p = 0) →
      eLpNorm (dfNorm I h) 2 (mu1 I μ b rho δ)
        ≤ ENNReal.ofReal C * ∑ i, eLpNorm (compRep I x₀ eb i h) 2 (μ.restrict K) :=
  exists_eLpNorm_dfNorm_le_sum I μ b rho x₀ eb hK hKsub hrhoc hrhop (2 * δ + 2)

set_option linter.unusedSectionVars false in
/-- a function vanishing near a point has vanishing `|df|_g` there -/
theorem dfNorm_eq_zero_of_eventuallyEq_zero {h : M → ℝ} {p : M}
    (hev : h =ᶠ[𝓝 p] (fun _ ↦ (0:ℝ))) : dfNorm I h p = 0 := by
  have h1 : mvfderiv I h p = mvfderiv I (fun _ : M ↦ (0:ℝ)) p := by
    unfold mvfderiv
    rw [hev.eq_of_nhds, hev.mfderiv_eq]
    rfl
  show ‖mvfderiv I h p‖ = 0
  rw [h1, mvfderiv_const]
  exact @norm_zero (TangentSpace I p →L[ℝ] ℝ) _

set_option linter.unusedSectionVars false in
/-- **In a Hausdorff manifold the support hypothesis of (B) follows from that of (A).**  `S` is
then closed, so a function vanishing off `S` vanishes on a neighbourhood of every point off `S`,
and its differential vanishes there too. -/
theorem dfNorm_eq_zero_off_chartPiece [T2Space M] (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {h : M → ℝ}
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    ∀ p, p ∉ (extChartAt I x₀).symm '' K → dfNorm I h p = 0 := by
  intro p hp
  have hcl : IsClosed ((extChartAt I x₀).symm '' K) :=
    (isCompact_chartPiece I x₀ hK hKsub).isClosed
  refine dfNorm_eq_zero_of_eventuallyEq_zero I ?_
  filter_upwards [hcl.isOpen_compl.mem_nhds hp] with q hq
  exact hsupp q hq

set_option linter.unusedSectionVars false in
/-- **(B) in a Hausdorff manifold, with the single support hypothesis on `h` itself.** -/
theorem exists_eLpNorm_dfNorm_le_sum_of_t2 [T2Space M] (x₀ : M) {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] (eb : Module.Basis ι' ℝ E) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : M → ℝ, HasContGrad I h →
      (∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) →
      eLpNorm (dfNorm I h) 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho t))
        ≤ ENNReal.ofReal C * ∑ i, eLpNorm (compRep I x₀ eb i h) 2 (μ.restrict K) := by
  obtain ⟨C, hC, hB⟩ :=
    exists_eLpNorm_dfNorm_le_sum I μ b rho x₀ eb hK hKsub hrhoc hrhop t
  exact ⟨C, hC, fun h hcg hsupp ↦
    hB h hcg (dfNorm_eq_zero_off_chartPiece I x₀ hK hKsub hsupp)⟩

/-! ## 7. Non-vacuity of the hypothesis set

A compact `K ⊆ chartU I x₀` with `K` NONEMPTY exists: on a boundaryless model the chart image of
`x₀` itself is such a `K`.  So the theorems above are not quantifying over an empty family. -/

set_option linter.unusedSectionVars false in
theorem singleton_subset_chartU [I.Boundaryless] (x₀ : M) :
    ({extChartAt I x₀ x₀} : Set E) ⊆ chartU I x₀ := by
  rintro y rfl
  refine ⟨mem_extChartAt_target (I := I) x₀, ?_⟩
  rw [I.range_eq_univ, interior_univ]
  trivial

set_option linter.unusedSectionVars false in
example [I.Boundaryless] (x₀ : M) :
    ∃ K : Set E, K.Nonempty ∧ IsCompact K ∧ K ⊆ chartU I x₀ :=
  ⟨{extChartAt I x₀ x₀}, singleton_nonempty _, isCompact_singleton,
    singleton_subset_chartU I x₀⟩

end Manifold

end SteklovLean.NormTransport

section AxiomCheck
/-- info: 'SteklovLean.NormTransport.exists_wt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.exists_wt_le
/-- info: 'SteklovLean.NormTransport.isCompact_chartPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.isCompact_chartPiece
/-- info: 'SteklovLean.NormTransport.chartPiece_subset_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.chartPiece_subset_source
/-- info: 'SteklovLean.NormTransport.notMem_chartPiece_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.notMem_chartPiece_of_notMem
/-- info: 'SteklovLean.NormTransport.lintegral_sq_le_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.lintegral_sq_le_chart
/-- info: 'SteklovLean.NormTransport.eLpNorm_le_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.eLpNorm_le_chart
/-- info: 'SteklovLean.NormTransport.exists_eLpNorm_le_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.exists_eLpNorm_le_chart
/-- info: 'SteklovLean.NormTransport.chartRep_dfNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.chartRep_dfNorm_le
/-- info: 'SteklovLean.NormTransport.eLpNorm_sumComp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.eLpNorm_sumComp_le
/-- info: 'SteklovLean.NormTransport.exists_eLpNorm_dfNorm_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.exists_eLpNorm_dfNorm_le_sum
/-- info: 'SteklovLean.NormTransport.exists_eLpNorm_le_chart_mu0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.exists_eLpNorm_le_chart_mu0
/-- info: 'SteklovLean.NormTransport.exists_eLpNorm_le_chart_mu1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.exists_eLpNorm_le_chart_mu1
/-- info: 'SteklovLean.NormTransport.exists_eLpNorm_dfNorm_le_sum_mu1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.exists_eLpNorm_dfNorm_le_sum_mu1
/-- info: 'SteklovLean.NormTransport.dfNorm_eq_zero_of_eventuallyEq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.dfNorm_eq_zero_of_eventuallyEq_zero
/-- info: 'SteklovLean.NormTransport.dfNorm_eq_zero_off_chartPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.dfNorm_eq_zero_off_chartPiece
/-- info: 'SteklovLean.NormTransport.exists_eLpNorm_dfNorm_le_sum_of_t2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormTransport.exists_eLpNorm_dfNorm_le_sum_of_t2
end AxiomCheck
