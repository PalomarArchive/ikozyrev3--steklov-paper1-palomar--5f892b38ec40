module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.SobolevObstruction
public import SteklovLean.RiemannianVolume

@[expose] public section

/-!
# The Riemannian measure, read in a chart

`SteklovLean.ChartDeriv` carries the *differential* of a function on a manifold into a chart.  This
file carries the *measure*, which is the other half of the transport that
`SteklovLean.EuclideanClosable` needs: an `L²` bound on the manifold has to become an `L²` bound
on a compact subset of the chart target, with respect to Lebesgue.

Two steps.  First a change of variables: the integral of a function over a chart source against the
Riemannian measure is the integral of its coordinate representation against `√det g · μ`.  The
proof goes through `SteklovLean.chartPull`, the globally measurable representative of the chart
inverse — `Measure.map` of a merely locally measurable map is junk, and that is the whole reason
`chartPull` exists.  Then a lower bound: on a compact subset of the chart target the density is
bounded below by a positive constant, because it is continuous and strictly positive there.

Together they give the comparison the reduction consumes: `‖·‖_{L²(K, μ)}` is controlled by
`‖·‖_{L²(M, dV)}`.

## Main results

* `lintegral_riemannianMeasure_chart` — the change of variables.
* `exists_pos_density_on_compact` — the density is bounded below on a compact subset of the target.
* `lintegral_chart_le` — the comparison.
* `lintegral_chart_le_weighted` — the same for the *weighted* measure of the Sobolev norm.  Note
  where the weight is tested: on the **compact** piece `K`, never on the chart source, which is not
  compact and on which a continuous positive weight need not be bounded below at all.  Demanding
  the latter is an unsatisfiable hypothesis, and this file carried one once.
* `lintegral_chart_le_univ` — the same against an integral over all of `M`, which is the form an
  application meets and the one this package actually consumes.
* `exists_bound_density_on_compact`, `lintegral_le_chart` — §5, the **reverse** comparison: a
  manifold integral bounded *above* by a chart integral, which is what approximating on the
  manifold needs.
-/

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold

noncomputable section

namespace SteklovLean.ChartTransport

open SteklovLean SteklovLean.Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-! ## 1. The change of variables -/

/-- **The Riemannian measure, read in a chart.**  Integrating over a chart source against `dV` is
integrating the coordinate representation against `√det g · μ`. -/
theorem lintegral_riemannianMeasure_chart (x : M) {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in (chartAt H x).source, F z ∂(riemannianMeasure (M := M) I μ b)
      = ∫⁻ y in (extChartAt I x).target,
          F ((extChartAt I x).symm y) * riemannianChartDensity I b x y ∂μ := by
  have hS : MeasurableSet ((chartAt H x).source) := (chartAt H x).open_source.measurableSet
  have hT : MeasurableSet ((extChartAt I x).target) := measurableSet_extChartAt_target (I := I) x
  have hρ : Measurable (riemannianChartDensity I b x) := measurable_riemannianChartDensity I b x
  have hG : Measurable (fun y : E ↦ ((chartAt H x).source.indicator F) (chartPull I x y)) :=
    (hF.indicator hS).comp (measurable_chartPull x)
  -- pass to the chart pullback, whose defining map is globally measurable
  have hmap : (riemannianMeasure (M := M) I μ b).restrict (chartAt H x).source
      = (chartPullback I x (μ.withDensity (riemannianChartDensity I b x))).restrict
          (chartAt H x).source := by
    rw [chartPullback_eq]
    exact riemannianMeasure_restrict I μ b x
  rw [show ∫⁻ z in (chartAt H x).source, F z ∂(riemannianMeasure (M := M) I μ b)
      = ∫⁻ z, F z ∂((riemannianMeasure (M := M) I μ b).restrict (chartAt H x).source) from rfl,
    hmap, ← lintegral_indicator hS, chartPullback,
    lintegral_map (hF.indicator hS) (measurable_chartPull x), restrict_withDensity hT,
    lintegral_withDensity_eq_lintegral_mul _ hρ hG]
  -- on the target the representative is the chart inverse, and lands in the source
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hT] with y hy
  have h1 : chartPull I x y = (extChartAt I x).symm y := chartPull_eqOn x hy
  have h2 : (extChartAt I x).symm y ∈ (chartAt H x).source := by
    have := (extChartAt I x).map_target hy
    rwa [extChartAt_source] at this
  show riemannianChartDensity I b x y * ((chartAt H x).source.indicator F) (chartPull I x y)
      = F ((extChartAt I x).symm y) * riemannianChartDensity I b x y
  rw [h1, indicator_of_mem h2, mul_comm]

/-! ## 2. The density is bounded below on a compact -/

/-! ## 2. The weighted chart-side measure -/

/- A chart-local weighted slot is a measure on the model space, not the global weighted
   Riemannian measure on `M`.  The chart density is already extended by zero off the target, so
   the piecewise measurable representative `chartPull` may be used in the weight without adding a
   false contribution outside the honest chart. -/
def chartWeightedDensity (x : M) (rho : M → ℝ) (t : ℝ) : E → ℝ≥0∞ :=
  fun y ↦ riemannianChartDensity I b x y * wt rho t (chartPull I x y)

def chartWeightedMeasure (x : M) (rho : M → ℝ) (t : ℝ) : Measure E :=
  μ.withDensity (chartWeightedDensity I b x rho t)

set_option linter.unusedSectionVars false in
theorem measurable_chartWeightedDensity (x : M) {rho : M → ℝ} (hrho : Measurable rho) (t : ℝ) :
    Measurable (chartWeightedDensity I b x rho t) := by
  exact (measurable_riemannianChartDensity I b x).mul
    ((measurable_wt hrho t).comp (measurable_chartPull x))

set_option linter.unusedSectionVars false in
theorem chartWeightedDensity_eq_on_target (x : M) {rho : M → ℝ} (t : ℝ)
    {y : E} (hy : y ∈ (extChartAt I x).target) :
    chartWeightedDensity I b x rho t y =
      riemannianChartDensity I b x y * wt rho t ((extChartAt I x).symm y) := by
  rw [chartWeightedDensity, chartPull_eqOn x hy]

/-- The concrete paper chart-weighted density satisfies the overlap Jacobian cocycle.  The
Riemannian-density part is the proved `√det g` cocycle, while the scalar weight is evaluated at
the same manifold point in the two charts.  No regularity of `rho` is needed for this pointwise
identity. -/
theorem chartWeightedDensity_cocycle (x x' : M) (rho : M → ℝ) (t : ℝ) {y : E}
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    chartWeightedDensity I b x' rho t y = ENNReal.ofReal
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|
      * chartWeightedDensity I b x rho t
          ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) := by
  have hyt' : y ∈ (extChartAt I x').target := by
    rw [ext_coord_change_source_eq'] at hy
    exact hy.1
  have hsource : (extChartAt I x').symm y ∈ (extChartAt I x).source := by
    rw [ext_coord_change_source_eq'] at hy
    exact hy.2
  have hyt : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y
      ∈ (extChartAt I x).target := (extChartAt I x).map_source hsource
  have hback : (extChartAt I x).symm
      ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)
      = (extChartAt I x').symm y := (extChartAt I x).left_inv hsource
  rw [chartWeightedDensity_eq_on_target I b x' t hyt',
    chartWeightedDensity_eq_on_target I b x t hyt, hback,
    cocycleFamily_riemannianChartDensity I b x x' y hy, mul_assoc]

/-- The actual `j`-th paper chart-weighted measure is transported exactly through an extended
chart overlap.  This is the concrete instantiation of the abstract density cocycle, not a claim
about the independent raw-Haar measure used by weak derivatives. -/
theorem map_chartWeightedMeasure_ext_coord_change (x x' : M) {rho : M → ℝ}
    (hrho : Measurable rho) (t : ℝ) :
    Measure.map (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((chartWeightedMeasure I μ b x' rho t).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).source)
      = (chartWeightedMeasure I μ b x rho t).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).target := by
  simpa only [chartWeightedMeasure] using
    (map_withDensity_ext_coord_change_of_cocycle (I := I) (n := 1) (by norm_num) μ x x'
      (ρU := chartWeightedDensity I b x' rho t)
      (ρV := chartWeightedDensity I b x rho t)
      (measurable_chartWeightedDensity I b x hrho t)
      (fun y hy => chartWeightedDensity_cocycle I b x x' rho t hy))

/-- Exact `MemLp` transport for the actual chart-weighted paper measure.  In particular, at
`p = 2` it transports the zeroth weighted `L²` slot through an overlap.  It says nothing about
the first and second weak derivative witnesses, whose raw-Haar transport remains separate. -/
theorem memLp_chartWeightedMeasure_ext_coord_change {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] (x x' : M) {rho : M → ℝ} (hrho : Measurable rho) (t : ℝ)
    {g : E → F} {p : ℝ≥0∞}
    (hg : AEStronglyMeasurable g ((chartWeightedMeasure I μ b x rho t).restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target)) :
    MemLp g p ((chartWeightedMeasure I μ b x rho t).restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target)
      ↔ MemLp (g ∘ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)) p
          ((chartWeightedMeasure I μ b x' rho t).restrict
            ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  rw [← map_chartWeightedMeasure_ext_coord_change I μ b x x' hrho t] at hg ⊢
  exact memLp_map_measure_iff hg
    (aemeasurable_restrict_withDensity (measurableSet_ext_coord_change_source x x')
      (hasFDerivWithinAt_ext_coord_change (n := 1) (by norm_num) x x')
      (chartWeightedDensity I b x' rho t))

set_option linter.unusedSectionVars false in
theorem chartWeightedMeasure_apply_of_subset_target (x : M) {rho : M → ℝ}
    (t : ℝ) {K : Set E} (hK : MeasurableSet K)
    (hKsub : K ⊆ (extChartAt I x).target) :
    chartWeightedMeasure I μ b x rho t K =
      ∫⁻ y in K,
        riemannianChartDensity I b x y * wt rho t ((extChartAt I x).symm y) ∂μ := by
  rw [chartWeightedMeasure, withDensity_apply _ hK]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hK] with y hy
  exact chartWeightedDensity_eq_on_target I b x t (hKsub hy)

set_option linter.unusedSectionVars false in
/-- **On a compact subset of the chart target the density has a positive lower bound.**  It is
continuous there and strictly positive, so it attains a positive minimum. -/
theorem exists_pos_density_on_compact (x : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ (extChartAt I x).target) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ENNReal.ofReal c ≤ riemannianChartDensity I b x y := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun y hy ↦ absurd hy (notMem_empty y)⟩
  set g : E → ℝ := fun y ↦ Real.sqrt (chartGram I b x ((extChartAt I x).symm y)).det with hg
  have hcont : ContinuousOn g K :=
    (continuousOn_sqrt_det_chartGram I b x).mono hKsub
  obtain ⟨y₀, hy₀K, hy₀min⟩ := hK.exists_isMinOn hKne hcont
  have hy₀pos : 0 < g y₀ := by
    rw [hg]
    refine Real.sqrt_pos.mpr (det_chartGram_pos I b ?_)
    exact (extChartAt I x).map_target (hKsub hy₀K)
  refine ⟨g y₀, hy₀pos, fun y hy ↦ ?_⟩
  rw [riemannianChartDensity_of_mem I b x (hKsub hy)]
  exact ENNReal.ofReal_le_ofReal (hy₀min hy)

set_option linter.unusedSectionVars false in
/-- On a compact subset of the chart target, the exact chart-side density for any paper weight
has a positive lower bound.  This is a compact, one-chart measure comparison only: it does not
identify the raw-Haar weak identities with weighted ones or compare two chart overlaps. -/
theorem exists_pos_chartWeightedDensity_on_compact (x : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ (extChartAt I x).target) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K,
      ENNReal.ofReal c ≤ chartWeightedDensity I b x rho t y := by
  obtain ⟨c₁, hc₁, hc₁low⟩ := exists_pos_density_on_compact I b x hK hKsub
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨c₁, hc₁, fun y hy ↦ absurd hy (notMem_empty y)⟩
  let g : E → ℝ := (fun p ↦ rho p ^ t) ∘ (extChartAt I x).symm
  have hgcont : ContinuousOn g K := by
    simpa [g, extChartAt] using
      ((hrho.rpow_const fun p ↦ Or.inl (hrhop p).ne').continuousOn.comp
        ((continuousOn_extChartAt_symm x).mono hKsub)
        (mapsTo_image (extChartAt I x).symm K))
  obtain ⟨y₀, hy₀K, hy₀min⟩ := hK.exists_isMinOn hKne hgcont
  have hy₀pos : 0 < g y₀ := by
    simp [g, Function.comp_apply, Real.rpow_pos_of_pos (hrhop _)]
  refine ⟨c₁ * g y₀, mul_pos hc₁ hy₀pos, fun y hy ↦ ?_⟩
  rw [chartWeightedDensity_eq_on_target I b x t (hKsub hy),
    wt_eq_ofReal_rpow (hrhop _) t]
  calc ENNReal.ofReal (c₁ * g y₀) = ENNReal.ofReal c₁ * ENNReal.ofReal (g y₀) :=
      ENNReal.ofReal_mul hc₁.le
    _ ≤ riemannianChartDensity I b x y * ENNReal.ofReal (g y) :=
      mul_le_mul' (hc₁low y hy) (ENNReal.ofReal_le_ofReal (hy₀min hy))
    _ = riemannianChartDensity I b x y * ENNReal.ofReal (rho ((extChartAt I x).symm y) ^ t) := by
      rfl

set_option linter.unusedSectionVars false in
/-- The raw Haar measure on a compact chart piece is dominated, up to a positive scalar, by the
exact weighted chart measure.  This is only a compact local measure comparison; it does not turn
the raw-Haar weak identities into weighted identities. -/
theorem smul_restrict_le_chartWeightedMeasure (x : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ (extChartAt I x).target) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c • μ.restrict K ≤
      (chartWeightedMeasure I μ b x rho t).restrict K := by
  obtain ⟨c, hc, hclow⟩ :=
    exists_pos_chartWeightedDensity_on_compact I b x hrho hrhop t hK hKsub
  refine ⟨c, hc, ?_⟩
  rw [chartWeightedMeasure, restrict_withDensity hK.measurableSet,
    ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  exact hclow y hy

set_option linter.unusedSectionVars false in
/-- An a.e. statement for the exact compact weighted chart measure descends to raw Haar measure
on the same compact chart piece.  The proof uses the positive compact lower density and the
invariance of null sets under multiplication by a nonzero scalar; it does not identify weak
derivative representatives or transport an integration-by-parts identity. -/
theorem ae_restrict_of_ae_chartWeightedMeasure (x : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ (extChartAt I x).target)
    {P : E → Prop}
    (hP : ∀ᵐ y ∂((chartWeightedMeasure I μ b x rho t).restrict K), P y) :
    ∀ᵐ y ∂(μ.restrict K), P y := by
  obtain ⟨c, hc, hdom⟩ :=
    smul_restrict_le_chartWeightedMeasure I μ b x hrho hrhop t hK hKsub
  let a : ℝ≥0∞ := ENNReal.ofReal c
  have ha0 : a ≠ 0 := by
    exact ENNReal.ofReal_ne_zero_iff.mpr hc
  have hatop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeasure : μ.restrict K ≤ a⁻¹ • (chartWeightedMeasure I μ b x rho t).restrict K := by
    calc
      μ.restrict K = a⁻¹ • (a • μ.restrict K) := by
        rw [smul_smul, ENNReal.inv_mul_cancel ha0 hatop, one_smul]
      _ ≤ a⁻¹ • (chartWeightedMeasure I μ b x rho t).restrict K := by
        gcongr
  exact ae_mono hmeasure
    ((Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hatop)).2 hP)

set_option linter.unusedSectionVars false in
/-- Finite `L²` in an exact compact weighted chart slot implies finite raw-Haar `L²` on the same
compact set.  This is the measure-side input needed to use compact weighted slots with the
raw-Haar weak identities; it does not prove those identities are invariant under a chart change. -/
theorem memLp_restrict_of_memLp_chartWeightedMeasure (x : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ (extChartAt I x).target)
    {f : E → ℝ} (hf : MemLp f 2 ((chartWeightedMeasure I μ b x rho t).restrict K)) :
    MemLp f 2 (μ.restrict K) := by
  obtain ⟨c, hc, hdom⟩ :=
    smul_restrict_le_chartWeightedMeasure I μ b x hrho hrhop t hK hKsub
  let a : ℝ≥0∞ := ENNReal.ofReal c
  have ha0 : a ≠ 0 := by
    exact ENNReal.ofReal_ne_zero_iff.mpr hc
  have hatop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeasure : μ.restrict K ≤ a⁻¹ • (chartWeightedMeasure I μ b x rho t).restrict K := by
    calc
      μ.restrict K = a⁻¹ • (a • μ.restrict K) := by
        rw [smul_smul, ENNReal.inv_mul_cancel ha0 hatop, one_smul]
      _ ≤ a⁻¹ • (chartWeightedMeasure I μ b x rho t).restrict K := by
        gcongr
  exact hf.of_measure_le_smul (ENNReal.inv_ne_top.mpr ha0) hmeasure

set_option linter.unusedSectionVars false in
/-- On a compact chart piece the exact paper weighted measure is bounded above by a finite scalar
multiple of raw Haar measure.  This is a compact measure comparison only; it does not transport
weak identities or identify the three weighted Sobolev slots. -/
theorem chartWeightedMeasure_restrict_le_smul (x : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ (extChartAt I x).target) :
    ∃ C : ℝ, 0 < C ∧ (chartWeightedMeasure I μ b x rho t).restrict K ≤
      ENNReal.ofReal C • μ.restrict K := by
  obtain ⟨c, hc, hcd⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K,
      riemannianChartDensity I b x y ≤ ENNReal.ofReal c := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, fun y hy ↦ absurd hy (notMem_empty y)⟩
    set q : E → ℝ := fun y ↦ Real.sqrt (chartGram I b x ((extChartAt I x).symm y)).det
    have hq : ContinuousOn q K :=
      (continuousOn_sqrt_det_chartGram I b x).mono hKsub
    obtain ⟨y₀, hy₀K, hy₀max⟩ := hK.exists_isMaxOn hKne hq
    have hy₀pos : 0 < q y₀ := by
      dsimp [q]
      exact Real.sqrt_pos.mpr (det_chartGram_pos I b ((extChartAt I x).map_target (hKsub hy₀K)))
    refine ⟨q y₀, hy₀pos, fun y hy ↦ ?_⟩
    rw [riemannianChartDensity_of_mem I b x (hKsub hy)]
    exact ENNReal.ofReal_le_ofReal (hy₀max hy)
  let S : Set M := (extChartAt I x).symm '' K
  have hS : IsCompact S := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm x).mono hKsub)
  obtain ⟨Mρ, hMρ⟩ := hS.exists_bound_of_continuousOn
    (hrho.rpow_const fun p ↦ Or.inl (hrhop p).ne').continuousOn
  refine ⟨c * (|Mρ| + 1), mul_pos hc (by positivity), ?_⟩
  rw [chartWeightedMeasure, restrict_withDensity hK.measurableSet, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  have hρ : rho ((extChartAt I x).symm y) ^ t ≤ |Mρ| := by
    exact le_trans (le_abs_self _) (le_trans (by simpa [S] using hMρ _ ⟨y, hy, rfl⟩)
      (le_abs_self _))
  have hwt : wt rho t ((extChartAt I x).symm y) ≤ ENNReal.ofReal (|Mρ| + 1) := by
    rw [wt_eq_ofReal_rpow (hrhop _) t]
    exact ENNReal.ofReal_le_ofReal (hρ.trans (by linarith))
  rw [chartWeightedDensity_eq_on_target I b x t (hKsub hy)]
  calc
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (|Mρ| + 1) := mul_le_mul' (hcd y hy) hwt
    _ = ENNReal.ofReal (c * (|Mρ| + 1)) := (ENNReal.ofReal_mul hc.le).symm

set_option linter.unusedSectionVars false in
/-- Raw-Haar `L²` on a compact chart piece gives `L²` in the corresponding exact weighted chart
slot.  This uses only the displayed compact measure domination, not a weighted weak identity. -/
theorem memLp_chartWeightedMeasure_of_memLp_restrict (x : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ (extChartAt I x).target)
    {f : E → ℝ} (hf : MemLp f 2 (μ.restrict K)) :
    MemLp f 2 ((chartWeightedMeasure I μ b x rho t).restrict K) := by
  obtain ⟨C, hC, hmeasure⟩ := chartWeightedMeasure_restrict_le_smul I μ b x hrho hrhop t hK hKsub
  exact hf.of_measure_le_smul ENNReal.ofReal_ne_top hmeasure

/-! ## 3. The comparison -/

/-- **The comparison the reduction consumes**: an integral over a compact subset of the chart
target, against Lebesgue, is controlled by the integral over the manifold against `dV`. -/
theorem lintegral_chart_le (x : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ (extChartAt I x).target) {F : M → ℝ≥0∞} (hF : Measurable F)
    {c : ℝ}
    (hlow : ∀ y ∈ K, ENNReal.ofReal c ≤ riemannianChartDensity I b x y) :
    ENNReal.ofReal c * ∫⁻ y in K, F ((extChartAt I x).symm y) ∂μ
      ≤ ∫⁻ z in (chartAt H x).source, F z ∂(riemannianMeasure (M := M) I μ b) := by
  rw [lintegral_riemannianMeasure_chart I μ b x hF]
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  calc ENNReal.ofReal c * ∫⁻ y in K, F ((extChartAt I x).symm y) ∂μ
      = ∫⁻ y in K, F ((extChartAt I x).symm y) * ENNReal.ofReal c ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr_ae (.of_forall fun y ↦ mul_comm _ _)
    _ ≤ ∫⁻ y in K, F ((extChartAt I x).symm y) * riemannianChartDensity I b x y ∂μ := by
        refine setLIntegral_mono' hKmeas (fun y hy ↦ ?_)
        gcongr
        exact hlow y hy
    _ ≤ ∫⁻ y in (extChartAt I x).target,
          F ((extChartAt I x).symm y) * riemannianChartDensity I b x y ∂μ :=
        lintegral_mono_set hKsub

/-! ## 4. The weighted measure

The Sobolev norms integrate against `dV` multiplied by a power of the weight.  A weight bounded
below on the chart source costs one more constant and nothing else. -/

set_option linter.unusedSectionVars false in
/-- **The comparison, for the weighted measure.**  This is the form the closability reduction
meets: `mu0` and `mu1` are the Riemannian measure with a density, and on a compact piece of a chart
both that density and the weight are bounded below.  The weight is only ever tested on the
*compact* preimage, never on the whole chart source, which need not be compact. -/
theorem lintegral_chart_le_weighted (x : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ (extChartAt I x).target) {F : M → ℝ≥0∞} (hF : Measurable F)
    {rho : M → ℝ} {t : ℝ} (hwm : Measurable (wt rho t))
    {c w : ℝ} (hlow : ∀ y ∈ K, ENNReal.ofReal c ≤ riemannianChartDensity I b x y)
    (hwlow : ∀ y ∈ K, ENNReal.ofReal w ≤ wt rho t ((extChartAt I x).symm y)) :
    ENNReal.ofReal c * (ENNReal.ofReal w * ∫⁻ y in K, F ((extChartAt I x).symm y) ∂μ)
      ≤ ∫⁻ z in (chartAt H x).source, F z
          ∂((riemannianMeasure (M := M) I μ b).withDensity (wt rho t)) := by
  have hS : MeasurableSet ((chartAt H x).source) := (chartAt H x).open_source.measurableSet
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hFw : Measurable (fun z ↦ wt rho t z * F z) := hwm.mul hF
  have hstep : ENNReal.ofReal w * ∫⁻ y in K, F ((extChartAt I x).symm y) ∂μ
      ≤ ∫⁻ y in K, (fun z ↦ wt rho t z * F z) ((extChartAt I x).symm y) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hKmeas (fun y hy ↦ ?_)
    exact mul_le_mul' (hwlow y hy) le_rfl
  calc ENNReal.ofReal c * (ENNReal.ofReal w * ∫⁻ y in K, F ((extChartAt I x).symm y) ∂μ)
      ≤ ENNReal.ofReal c
        * ∫⁻ y in K, (fun z ↦ wt rho t z * F z) ((extChartAt I x).symm y) ∂μ :=
        mul_le_mul' le_rfl hstep
    _ ≤ ∫⁻ z in (chartAt H x).source, (fun z ↦ wt rho t z * F z) z
          ∂(riemannianMeasure (M := M) I μ b) := lintegral_chart_le I μ b x hK hKsub hFw hlow
    _ = ∫⁻ z in (chartAt H x).source, F z
          ∂((riemannianMeasure (M := M) I μ b).withDensity (wt rho t)) := by
        rw [restrict_withDensity hS, lintegral_withDensity_eq_lintegral_mul _ hwm hF]
        rfl

set_option linter.unusedSectionVars false in
/-- **The comparison against the whole manifold.**  Dropping the restriction to the chart source
loses nothing, and this is the form a Sobolev norm is given in: an integral over all of `M`. -/
theorem lintegral_chart_le_univ (x : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ (extChartAt I x).target) {F : M → ℝ≥0∞} (hF : Measurable F)
    {rho : M → ℝ} {t : ℝ} (hwm : Measurable (wt rho t))
    {c w : ℝ} (hlow : ∀ y ∈ K, ENNReal.ofReal c ≤ riemannianChartDensity I b x y)
    (hwlow : ∀ y ∈ K, ENNReal.ofReal w ≤ wt rho t ((extChartAt I x).symm y)) :
    ENNReal.ofReal c * (ENNReal.ofReal w * ∫⁻ y in K, F ((extChartAt I x).symm y) ∂μ)
      ≤ ∫⁻ z, F z ∂((riemannianMeasure (M := M) I μ b).withDensity (wt rho t)) := by
  refine le_trans (lintegral_chart_le_weighted I μ b x hK hKsub hF hwm hlow hwlow) ?_
  exact setLIntegral_le_lintegral _ _

/-! ## 5. The reverse comparison

Everything above bounds a chart integral *below* by a manifold integral, which is what a
convergence hypothesis needs.  Approximating on the manifold needs the opposite: a manifold
integral bounded *above* by a chart integral.  The density is continuous and strictly positive, so
on a compact it is bounded on both sides, and the second bound costs no more than the first. -/

set_option linter.unusedSectionVars false in
/-- **On a compact subset of the chart target the density has a finite upper bound.** -/
theorem exists_bound_density_on_compact (x : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ (extChartAt I x).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, riemannianChartDensity I b x y ≤ ENNReal.ofReal C := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun y hy ↦ absurd hy (notMem_empty y)⟩
  set g : E → ℝ := fun y ↦ Real.sqrt (chartGram I b x ((extChartAt I x).symm y)).det with hg
  have hcont : ContinuousOn g K := (continuousOn_sqrt_det_chartGram I b x).mono hKsub
  obtain ⟨y₀, hy₀K, hy₀max⟩ := hK.exists_isMaxOn hKne hcont
  have hy₀pos : 0 < g y₀ := by
    rw [hg]
    exact Real.sqrt_pos.mpr (det_chartGram_pos I b ((extChartAt I x).map_target (hKsub hy₀K)))
  refine ⟨g y₀, hy₀pos, fun y hy ↦ ?_⟩
  rw [riemannianChartDensity_of_mem I b x (hKsub hy)]
  exact ENNReal.ofReal_le_ofReal (hy₀max hy)

set_option linter.unusedSectionVars false in
/-- The chart-side weighted measure is finite on compact pieces that stay inside the honest
chart target.  This is the exact local finiteness needed for compactly supported chart tests; it
does not assert global finiteness on the whole model space or a chart-overlap equivalence. -/
theorem chartWeightedMeasure_lt_top_of_isCompact_of_subset_target (x : M)
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ (extChartAt I x).target) :
    chartWeightedMeasure I μ b x rho t K < ∞ := by
  obtain ⟨c, hc, hcd⟩ := exists_bound_density_on_compact I b x hK hKsub
  let S : Set M := (extChartAt I x).symm '' K
  have hS : IsCompact S := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm x).mono hKsub)
  obtain ⟨Mρ, hMρ⟩ := hS.exists_bound_of_continuousOn
    (hrho.rpow_const fun p ↦ Or.inl (hrhop p).ne').continuousOn
  have hμK : μ K ≠ ∞ := hK.measure_ne_top
  have hbound : ∀ y ∈ K,
      riemannianChartDensity I b x y * wt rho t ((extChartAt I x).symm y) ≤
        ENNReal.ofReal (c * (|Mρ| + 1)) := by
    intro y hy
    have hρbound : rho ((extChartAt I x).symm y) ^ t ≤ |Mρ| := by
      exact le_trans (le_abs_self _) (le_trans (by simpa using hMρ _ ⟨y, hy, rfl⟩)
        (le_abs_self _))
    have hwt : wt rho t ((extChartAt I x).symm y) ≤ ENNReal.ofReal (|Mρ| + 1) := by
      rw [wt_eq_ofReal_rpow (hrhop _) t]
      exact ENNReal.ofReal_le_ofReal (hρbound.trans (by linarith))
    have hprod : riemannianChartDensity I b x y *
        wt rho t ((extChartAt I x).symm y) ≤
        ENNReal.ofReal c * ENNReal.ofReal (|Mρ| + 1) :=
      mul_le_mul' (hcd y hy) hwt
    rw [← ENNReal.ofReal_mul hc.le] at hprod
    exact hprod
  have hint : ∫⁻ y in K,
      riemannianChartDensity I b x y * wt rho t ((extChartAt I x).symm y) ∂μ < ∞ := by
    apply setLIntegral_lt_top_of_le_nnreal hμK
    refine ⟨(ENNReal.ofReal (c * (|Mρ| + 1))).toNNReal, ?_⟩
    intro y hy
    rw [← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
    exact hbound y hy
  rw [chartWeightedMeasure_apply_of_subset_target I μ b x t hK.measurableSet hKsub]
  exact hint

set_option linter.unusedSectionVars false in
/-- **A manifold integral is bounded above by a chart integral.**  For an integrand living on the
part of the chart source that a compact `K` covers, the Riemannian mass is at most the Lebesgue
mass on `K`, times the bound on the density.  This is the direction an *approximation* on the
manifold needs — the other direction, which the convergence hypotheses need, is §3. -/
theorem lintegral_le_chart (x : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ (extChartAt I x).target) {F : M → ℝ≥0∞} (hF : Measurable F)
    (hFsupp : ∀ y ∈ (extChartAt I x).target, y ∉ K → F ((extChartAt I x).symm y) = 0)
    {C : ℝ} (hup : ∀ y ∈ K, riemannianChartDensity I b x y ≤ ENNReal.ofReal C) :
    ∫⁻ z in (chartAt H x).source, F z ∂(riemannianMeasure (M := M) I μ b)
      ≤ ENNReal.ofReal C * ∫⁻ y in K, F ((extChartAt I x).symm y) ∂μ := by
  have hT : MeasurableSet ((extChartAt I x).target) := measurableSet_extChartAt_target (I := I) x
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  rw [lintegral_riemannianMeasure_chart I μ b x hF]
  -- off `K` the integrand vanishes, so the target integral is a `K` integral
  have hrestr : ∫⁻ y in (extChartAt I x).target,
        F ((extChartAt I x).symm y) * riemannianChartDensity I b x y ∂μ
      = ∫⁻ y in K, F ((extChartAt I x).symm y) * riemannianChartDensity I b x y ∂μ := by
    rw [← lintegral_indicator hT, ← lintegral_indicator hKmeas]
    refine lintegral_congr (fun y ↦ ?_)
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, indicator_of_mem (hKsub hy)]
    · rw [indicator_of_notMem hy]
      by_cases hyT : y ∈ (extChartAt I x).target
      · rw [indicator_of_mem hyT, hFsupp y hyT hy, zero_mul]
      · rw [indicator_of_notMem hyT]
  rw [hrestr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hKmeas (fun y hy ↦ ?_)
  calc F ((extChartAt I x).symm y) * riemannianChartDensity I b x y
      ≤ F ((extChartAt I x).symm y) * ENNReal.ofReal C := by
        gcongr
        exact hup y hy
    _ = ENNReal.ofReal C * F ((extChartAt I x).symm y) := mul_comm _ _

end SteklovLean.ChartTransport

section AxiomCheck
/-- info: 'SteklovLean.ChartTransport.measurable_chartWeightedDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.measurable_chartWeightedDensity
/-- info: 'SteklovLean.ChartTransport.chartWeightedDensity_eq_on_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.chartWeightedDensity_eq_on_target
/-- info: 'SteklovLean.ChartTransport.chartWeightedDensity_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.chartWeightedDensity_cocycle
/-- info: 'SteklovLean.ChartTransport.map_chartWeightedMeasure_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.map_chartWeightedMeasure_ext_coord_change
/-- info: 'SteklovLean.ChartTransport.memLp_chartWeightedMeasure_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.memLp_chartWeightedMeasure_ext_coord_change
/-- info: 'SteklovLean.ChartTransport.chartWeightedMeasure_apply_of_subset_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.chartWeightedMeasure_apply_of_subset_target
/-- info: 'SteklovLean.ChartTransport.chartWeightedMeasure_lt_top_of_isCompact_of_subset_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.chartWeightedMeasure_lt_top_of_isCompact_of_subset_target
/-- info: 'SteklovLean.ChartTransport.lintegral_riemannianMeasure_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.lintegral_riemannianMeasure_chart
/-- info: 'SteklovLean.ChartTransport.exists_pos_density_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.exists_pos_density_on_compact
/-- info: 'SteklovLean.ChartTransport.exists_pos_chartWeightedDensity_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.exists_pos_chartWeightedDensity_on_compact
/-- info: 'SteklovLean.ChartTransport.smul_restrict_le_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.smul_restrict_le_chartWeightedMeasure
/-- info: 'SteklovLean.ChartTransport.ae_restrict_of_ae_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.ae_restrict_of_ae_chartWeightedMeasure
/-- info: 'SteklovLean.ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
/-- info: 'SteklovLean.ChartTransport.chartWeightedMeasure_restrict_le_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.chartWeightedMeasure_restrict_le_smul
/-- info: 'SteklovLean.ChartTransport.memLp_chartWeightedMeasure_of_memLp_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.memLp_chartWeightedMeasure_of_memLp_restrict
/-- info: 'SteklovLean.ChartTransport.lintegral_chart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.lintegral_chart_le
/-- info: 'SteklovLean.ChartTransport.lintegral_chart_le_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.lintegral_chart_le_weighted
/-- info: 'SteklovLean.ChartTransport.lintegral_chart_le_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.lintegral_chart_le_univ
/-- info: 'SteklovLean.ChartTransport.exists_bound_density_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.exists_bound_density_on_compact
/-- info: 'SteklovLean.ChartTransport.lintegral_le_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartTransport.lintegral_le_chart
end AxiomCheck
