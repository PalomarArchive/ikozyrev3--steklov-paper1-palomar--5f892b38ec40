module

/-
Scratch file: the bridge between the manifold side and the Euclidean side of Meyers-Serrin.
-/
public import SteklovLean.ClosableManifold
public import SteklovLean.ChartPush
public import SteklovLean.NormTransport
public import SteklovLean.MeyersSerrin

@[expose] public section

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold ContDiff

noncomputable section

namespace SteklovLean.ChartBridge

open SteklovLean SteklovLean.MS SteklovLean.ClosableManifold SteklovLean.ChartPush
open SteklovLean.WeakDeriv

/-! ## 0. The light re-proofs

`chartU`, `chartRep` and `compRep` are defined with no analytic hypotheses at all, but the
topological facts about them were proved in `SteklovLean.ClosableManifold`, inside a section that
carries the whole Riemannian instance set.  Everything in parts 1-3 below is pure topology and
calculus, so the facts are re-proved here with the hypotheses they actually cost. -/

section Light

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

theorem chartU_subset_target'' (x₀ : M) : chartU I x₀ ⊆ (extChartAt I x₀).target :=
  fun _ hy ↦ hy.1

theorem isOpen_chartU' (x₀ : M) : IsOpen (chartU I x₀) := by
  have hEq : chartU I x₀ = (I.symm ⁻¹' (chartAt H x₀).target) ∩ interior (range I) := by
    rw [chartU, extChartAt_target]
    ext y
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, interior_subset h2⟩, h2⟩
  rw [hEq]
  exact ((chartAt H x₀).open_target.preimage I.continuous_symm).inter isOpen_interior

theorem range_mem_nhds' {x₀ : M} {y : E} (hy : y ∈ chartU I x₀) : range I ∈ 𝓝 y :=
  mem_interior_iff_mem_nhds.mp hy.2

theorem chartRep_eq_of_mem' (x₀ : M) (g : M → ℝ) {y : E} (hy : y ∈ chartU I x₀) :
    chartRep I x₀ g y = g ((extChartAt I x₀).symm y) := by
  rw [chartRep, Set.indicator_of_mem hy, chartPull_eqOn x₀ (chartU_subset_target'' I x₀ hy)]

theorem chartRep_eventuallyEq' (x₀ : M) (g : M → ℝ) {y : E} (hy : y ∈ chartU I x₀) :
    chartRep I x₀ g =ᶠ[𝓝 y] (g ∘ (extChartAt I x₀).symm) := by
  filter_upwards [(isOpen_chartU' I x₀).mem_nhds hy] with z hz
  exact chartRep_eq_of_mem' I x₀ g hz

theorem chartRep_eq_zero_of_notMem (x₀ : M) (g : M → ℝ) {y : E} (hy : y ∉ chartU I x₀) :
    chartRep I x₀ g y = 0 :=
  Set.indicator_of_notMem hy _

/-! ## 1. Linearity of the chart reading

`chartRep` is `Set.indicator` of a composition, so it is linear on the nose. -/

/-- **the chart reading is additive** -/
theorem chartRep_add (x₀ : M) (h g : M → ℝ) :
    chartRep I x₀ (h + g) = chartRep I x₀ h + chartRep I x₀ g := by
  funext y
  by_cases hy : y ∈ chartU I x₀
  · simp [chartRep, Set.indicator_of_mem hy]
  · simp [chartRep, Set.indicator_of_notMem hy]

/-- **the chart reading commutes with subtraction** -/
theorem chartRep_sub (x₀ : M) (h g : M → ℝ) :
    chartRep I x₀ (h - g) = chartRep I x₀ h - chartRep I x₀ g := by
  funext y
  by_cases hy : y ∈ chartU I x₀
  · simp [chartRep, Set.indicator_of_mem hy]
  · simp [chartRep, Set.indicator_of_notMem hy]

theorem chartRep_smul (x₀ : M) (c : ℝ) (h : M → ℝ) :
    chartRep I x₀ (c • h) = c • chartRep I x₀ h := by
  funext y
  by_cases hy : y ∈ chartU I x₀
  · simp [chartRep, Set.indicator_of_mem hy]
  · simp [chartRep, Set.indicator_of_notMem hy]

theorem chartRep_zero (x₀ : M) : chartRep I x₀ (0 : M → ℝ) = 0 := by
  funext y
  by_cases hy : y ∈ chartU I x₀
  · simp [chartRep, Set.indicator_of_mem hy]
  · simp [chartRep, Set.indicator_of_notMem hy]

/-- **the component reading commutes with subtraction**, wherever both readings are
differentiable.  Unlike `chartRep_sub` this is not free: it is a `fderiv` of a difference. -/
theorem compRep_sub_of_differentiableAt (x₀ : M) {ι' : Type*} (eb : Module.Basis ι' ℝ E) (i : ι')
    {h g : M → ℝ} {y : E} (hh : DifferentiableAt ℝ (chartRep I x₀ h) y)
    (hg : DifferentiableAt ℝ (chartRep I x₀ g) y) :
    compRep I x₀ eb i (h - g) y = compRep I x₀ eb i h y - compRep I x₀ eb i g y := by
  simp only [compRep, chartRep_sub I x₀ h g, fderiv_sub hh hg]
  rfl

/-! ## 2. The components of the pushforward -/

/-- **the derivative half of the round trip**: reading the derivative of the pushforward back
inside the chart returns the derivative of `w`. -/
theorem compRep_chartPush (x₀ : M) {ι' : Type*} (eb : Module.Basis ι' ℝ E) (i : ι') (w : E → ℝ)
    {y : E} (hy : y ∈ chartU I x₀) :
    compRep I x₀ eb i (chartPush I x₀ w) y = fderiv ℝ w y (eb i) := by
  have hEq : chartRep I x₀ (chartPush I x₀ w) =ᶠ[𝓝 y] w := by
    filter_upwards [(isOpen_chartU' I x₀).mem_nhds hy] with z hz
    exact chartRep_chartPush I x₀ w hz
  rw [compRep, hEq.fderiv_eq]


/-! ## 3. The crux: extension by zero is differentiable

The chart reading `chartRep I x₀ h` is `h ∘ (extChartAt I x₀).symm` on the open set `chartU I x₀`
and `0` off it — a priori a discontinuous cut.  When `h` is supported in a *compact* piece
`(extChartAt I x₀).symm '' K` of the chart, with `K ⊆ chartU I x₀` compact, the cut happens where
the function already vanishes, and the reading is `C^n` on **all** of `E`.  This is what lets the
Euclidean Meyers–Serrin theorem be applied to a chart reading at all.

The proof is the two-set cover of `ChartPush.contMDiff_chartPush` run in the other direction: on
the open `chartU I x₀` the reading is a composite of `C^n` maps, off the compact `K` it is
identically `0`, and the two open sets cover `E` because `K ⊆ chartU I x₀`.  Here the second set is
open for free — `E` is a normed space, hence Hausdorff — whereas on the manifold side `T2Space M`
had to be assumed. -/

/-- the chart reading of a function supported in the chart piece over `K` vanishes off `K` -/
theorem chartRep_eq_zero_of_notMem_K (x₀ : M) {K : Set E} (hKsub : K ⊆ chartU I x₀)
    {h : M → ℝ} (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0)
    {y : E} (hyK : y ∉ K) : chartRep I x₀ h y = 0 := by
  by_cases hy : y ∈ chartU I x₀
  · rw [chartRep_eq_of_mem' I x₀ h hy]
    refine hsupp _ ?_
    rintro ⟨k, hk, hEq⟩
    refine hyK ?_
    have hkT : k ∈ (extChartAt I x₀).target := chartU_subset_target'' I x₀ (hKsub hk)
    have hyT : y ∈ (extChartAt I x₀).target := chartU_subset_target'' I x₀ hy
    have hyk : y = k := by
      rw [← (extChartAt I x₀).right_inv hyT, ← (extChartAt I x₀).right_inv hkT, hEq]
    rwa [hyk]
  · exact chartRep_eq_zero_of_notMem I x₀ h hy

/-- hence it vanishes on a whole neighbourhood of any point off `K` -/
theorem chartRep_eventuallyEq_zero (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {h : M → ℝ}
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0)
    {y : E} (hyK : y ∉ K) : chartRep I x₀ h =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := by
  filter_upwards [hK.isClosed.compl_mem_nhds hyK] with z hz
  exact chartRep_eq_zero_of_notMem_K I x₀ hKsub hsupp hz

theorem support_chartRep_subset (x₀ : M) {K : Set E} (hKsub : K ⊆ chartU I x₀)
    {h : M → ℝ} (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    Function.support (chartRep I x₀ h) ⊆ K := by
  intro y hy
  by_contra hyK
  exact hy (chartRep_eq_zero_of_notMem_K I x₀ hKsub hsupp hyK)

theorem tsupport_chartRep_subset (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {h : M → ℝ}
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    tsupport (chartRep I x₀ h) ⊆ K :=
  closure_minimal (support_chartRep_subset I x₀ hKsub hsupp) hK.isClosed

theorem hasCompactSupport_chartRep (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {h : M → ℝ}
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    HasCompactSupport (chartRep I x₀ h) :=
  hK.of_isClosed_subset isClosed_closure (tsupport_chartRep_subset I x₀ hK hKsub hsupp)

/-- **The chart reading of a `C^n` function supported in a compact piece of the chart is `C^n` on
all of `E`.**  The extension by zero is smooth, not merely smooth on `chartU I x₀`. -/
theorem contDiff_chartRep_of_compactSupport {n : WithTop ℕ∞} [IsManifold I n M] (x₀ : M)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) n h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    ContDiff ℝ n (chartRep I x₀ h) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hyK : y ∈ K
  · -- inside `K ⊆ chartU`: a composite of `C^n` maps, read through the chart
    have hy : y ∈ chartU I x₀ := hKsub hyK
    have hyT : y ∈ (extChartAt I x₀).target := chartU_subset_target'' I x₀ hy
    have h1 : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n (h ∘ (extChartAt I x₀).symm) (range I) y :=
      ContMDiffAt.comp_contMDiffWithinAt (I := 𝓘(ℝ, E)) y (hh _)
        (contMDiffWithinAt_extChartAt_symm_range x₀ hyT)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n (h ∘ (extChartAt I x₀).symm) y :=
      h1.contMDiffAt (range_mem_nhds' I hy)
    exact (contMDiffAt_iff_contDiffAt.mp h2).congr_of_eventuallyEq
      (chartRep_eventuallyEq' I x₀ h hy)
  · -- off the compact `K`: identically zero on a neighbourhood
    exact contDiffAt_const.congr_of_eventuallyEq
      (chartRep_eventuallyEq_zero I x₀ hK hKsub hsupp hyK)


/-! ## 4. The components vanish off `K` too -/

/-- off the compact `K` the chart reading is locally constant, so its derivative is zero -/
theorem compRep_eq_zero_of_notMem_K (x₀ : M) {ι' : Type*} (eb : Module.Basis ι' ℝ E) (i : ι')
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀) {h : M → ℝ}
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0)
    {y : E} (hyK : y ∉ K) : compRep I x₀ eb i h y = 0 := by
  have hfd : fderiv ℝ (chartRep I x₀ h) y = fderiv ℝ (fun _ : E ↦ (0 : ℝ)) y :=
    (chartRep_eventuallyEq_zero I x₀ hK hKsub hsupp hyK).fderiv_eq
  rw [compRep, hfd]
  simp

theorem support_compRep_subset (x₀ : M) {ι' : Type*} (eb : Module.Basis ι' ℝ E) (i : ι')
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀) {h : M → ℝ}
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    Function.support (compRep I x₀ eb i h) ⊆ K := by
  intro y hy
  by_contra hyK
  exact hy (compRep_eq_zero_of_notMem_K I x₀ eb i hK hKsub hsupp hyK)

theorem hasCompactSupport_compRep (x₀ : M) {ι' : Type*} (eb : Module.Basis ι' ℝ E) (i : ι')
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀) {h : M → ℝ}
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    HasCompactSupport (compRep I x₀ eb i h) :=
  hK.of_isClosed_subset isClosed_closure
    (closure_minimal (support_compRep_subset I x₀ eb i hK hKsub hsupp) hK.isClosed)

end Light


/-! ## 5. The `C¹` case, and the weak derivative

`HasContGrad I h` — the carrier of `SteklovLean.SobolevW12` — is `C¹` with a continuous gradient
field, not `C^∞`, and it is *not* literally a `ContMDiff` hypothesis, so part 3 does not apply to
it verbatim.  The same two-set cover gives what the Euclidean theorem actually needs:
`Differentiable`, `Continuous`, and continuity of the directional derivative. -/

section Riemannian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

/-- **the chart reading of a chart-supported `MDifferentiable` function is differentiable on all
of `E`** -/
theorem differentiable_chartRep (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {h : M → ℝ} (hh : MDifferentiable I 𝓘(ℝ, ℝ) h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    Differentiable ℝ (chartRep I x₀ h) := by
  intro y
  by_cases hyK : y ∈ K
  · exact differentiableAt_chartRep I x₀ hh (hKsub hyK)
  · exact (differentiable_const (0 : ℝ) y).congr_of_eventuallyEq
      (chartRep_eventuallyEq_zero I x₀ hK hKsub hsupp hyK)

/-- and continuous on all of `E` -/
theorem continuous_chartRep (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {h : M → ℝ} (hh : MDifferentiable I 𝓘(ℝ, ℝ) h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    Continuous (chartRep I x₀ h) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hyK : y ∈ K
  · exact (continuousOn_chartRep I x₀ hh).continuousAt
      ((isOpen_chartU' I x₀).mem_nhds (hKsub hyK))
  · exact (chartRep_eventuallyEq_zero I x₀ hK hKsub hsupp hyK).continuousAt

/-- and its directional derivative is continuous on all of `E` -/
theorem continuous_compRep (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) (i : ι') {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {h : M → ℝ} (hcg : HasContGrad I h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    Continuous (compRep I x₀ eb i h) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hyK : y ∈ K
  · have hco : ContinuousOn (compRep I x₀ eb i h) (chartU I x₀) := by
      refine (continuousOn_fderiv_comp_chart I x₀ eb i hcg).congr (fun z hz ↦ ?_)
      simp only [compRep]
      rw [fderiv_chartRep I x₀ h hz]
    exact hco.continuousAt ((isOpen_chartU' I x₀).mem_nhds (hKsub hyK))
  · have h0 : compRep I x₀ eb i h =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hK.isClosed.compl_mem_nhds hyK] with z hz
      exact compRep_eq_zero_of_notMem_K I x₀ eb i hK hKsub hsupp hz
    exact h0.continuousAt

/-- **the payoff: `compRep` is a weak line derivative of `chartRep`.**  This is the exact input
format `SteklovLean.MeyersSerrin.exists_smooth_approx_of_weakDeriv` consumes. -/
theorem hasWeakLineDerivAt_chartRep (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : M) {ι' : Type*}
    [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E) (i : ι') {K : Set E}
    (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀) {h : M → ℝ} (hcg : HasContGrad I h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    HasWeakLineDerivAt μ (chartRep I x₀ h) (compRep I x₀ eb i h) (eb i) :=
  hasWeakLineDerivAt_of_differentiable (μ := μ) (eb i)
    (differentiable_chartRep I x₀ hK hKsub hcg.mdifferentiable hsupp)
    (continuous_chartRep I x₀ hK hKsub hcg.mdifferentiable hsupp)
    (continuous_compRep I x₀ eb i hK hKsub hcg hsupp)

theorem memLp_chartRep_two (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : M) {K : Set E}
    (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀) {h : M → ℝ}
    (hh : MDifferentiable I 𝓘(ℝ, ℝ) h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    MemLp (chartRep I x₀ h) 2 μ :=
  (continuous_chartRep I x₀ hK hKsub hh hsupp).memLp_of_hasCompactSupport
    (hasCompactSupport_chartRep I x₀ hK hKsub hsupp)

theorem memLp_compRep_two (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : M) {ι' : Type*}
    [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E) (i : ι') {K : Set E}
    (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀) {h : M → ℝ} (hcg : HasContGrad I h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    MemLp (compRep I x₀ eb i h) 2 μ :=
  (continuous_compRep I x₀ eb i hK hKsub hcg hsupp).memLp_of_hasCompactSupport
    (hasCompactSupport_compRep I x₀ eb i hK hKsub hsupp)

/-! ## 6. Meyers–Serrin, applied to a chart reading

The bridge, closed: the chart reading of a chart-supported `C¹` function on the manifold is
approximated in the Sobolev norm by a `C^∞` function **still supported inside `chartU I x₀`** — so
`SteklovLean.ChartPush.chartPush` carries the approximant back to the manifold.

The approximation clauses are in `ℝ≥0∞`; `.toReal` would make them vacuous. -/

/-- **The bridge.**  `h` is `C¹` on `M` and supported in the compact piece of the chart over `K`;
its chart reading and the chart reading of its `i`-th derivative are simultaneously approximated,
to any accuracy, by a `C^∞` function on `E` supported inside `chartU I x₀` and its classical
derivative. -/
theorem exists_smooth_approx_chartRep (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : M) {ι' : Type*}
    [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E) (i : ι') {K : Set E}
    (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀) {h : M → ℝ} (hcg : HasContGrad I h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ chartU I x₀ ∧
      eLpNorm (w - chartRep I x₀ h) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun y ↦ fderiv ℝ w y (eb i)) - compRep I x₀ eb i h) 2 μ < ENNReal.ofReal ε :=
  MeyersSerrin.exists_smooth_approx_supported_of_weakDeriv (isOpen_chartU' I x₀)
    (memLp_chartRep_two I μ x₀ hK hKsub hcg.mdifferentiable hsupp)
    (memLp_compRep_two I μ x₀ eb i hK hKsub hcg hsupp)
    (hasWeakLineDerivAt_chartRep I μ x₀ eb i hK hKsub hcg hsupp)
    (hasCompactSupport_chartRep I x₀ hK hKsub hsupp)
    ((tsupport_chartRep_subset I x₀ hK hKsub hsupp).trans hKsub) hε

/-- **The second-order chart bridge with the exact compact weighted slots.**  A compactly supported
`C²` manifold function is read in one chart, and its function/first derivative/ordered second
derivative are simultaneously approximated by one smooth Euclidean function supported in the
chart domain.  The three target measures are the exact chart-weighted measures restricted to the
compact piece; their domination by the raw Haar measure is proved by the compact chart density
bound.  The conclusion is still a one-chart Euclidean reduction: it does not identify the
coordinate second derivative with a Levi--Civita Hessian or construct global `W^(2,2)_δ`.
-/
theorem exists_smooth_approx_chartRep_second_weighted
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E) (x₀ : M)
    [IsManifold I 2 M]
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0)
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (t₀ t₁ t₂ : ℝ) {v w : E} {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : E → ℝ) (C₀ C₁ C₂ : ℝ),
      0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ chartU I x₀ ∧
      eLpNorm (u - chartRep I x₀ h) 2
          ((ChartTransport.chartWeightedMeasure I μ b x₀ rho t₀).restrict K) ≤
        ENNReal.ofReal C₀ ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal ε ∧
      eLpNorm ((fun y ↦ fderiv ℝ u y v) -
          (fun y ↦ fderiv ℝ (chartRep I x₀ h) y v)) 2
          ((ChartTransport.chartWeightedMeasure I μ b x₀ rho t₁).restrict K) ≤
        ENNReal.ofReal C₁ ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal ε ∧
      eLpNorm ((fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z v) y w) -
          (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x₀ h) z v) y w)) 2
          ((ChartTransport.chartWeightedMeasure I μ b x₀ rho t₂).restrict K) ≤
        ENNReal.ofReal C₂ ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal ε := by
  let F : E → ℝ := chartRep I x₀ h
  have hF : ContDiff ℝ 2 F := by
    simpa only [F] using contDiff_chartRep_of_compactSupport I x₀ hK hKsub hh hsupp
  have hFcs : HasCompactSupport F := by
    simpa only [F] using hasCompactSupport_chartRep I x₀ hK hKsub hsupp
  have hFsub : tsupport F ⊆ chartU I x₀ := by
    exact (tsupport_chartRep_subset I x₀ hK hKsub hsupp).trans hKsub
  have hf : MemLp F 2 μ := hF.continuous.memLp_of_hasCompactSupport hFcs
  have hfirst : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hg : MemLp (fun y ↦ fderiv ℝ F y v) 2 μ := by
    exact (hfirst.clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
      (hFcs.fderiv_apply ℝ v)
  have hfirst_v : ContDiff ℝ 1 (fun y ↦ fderiv ℝ F y v) := by
    simpa only using hfirst.clm_apply contDiff_const
  have hsecond : Continuous (fderiv ℝ (fun y ↦ fderiv ℝ F y v)) :=
    hfirst_v.continuous_fderiv (by norm_num)
  have hhmem : MemLp (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ F z v) y w) 2 μ := by
    exact (hsecond.clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hFcs.fderiv_apply ℝ v).fderiv_apply ℝ w)
  have hweak : HasWeakSecondLineDerivAt μ F
      (fun y ↦ fderiv ℝ F y v)
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ F z v) y w) v w := by
    exact hasWeakSecondLineDerivAt_of_contDiff (μ := μ) v w hF
  have hKt : K ⊆ (extChartAt I x₀).target := hKsub.trans (chartU_subset_target I x₀)
  obtain ⟨C₀, hC₀, hdom₀⟩ :=
    ChartTransport.chartWeightedMeasure_restrict_le_smul I μ b x₀ hrho hrhop t₀ hK hKt
  obtain ⟨C₁, hC₁, hdom₁⟩ :=
    ChartTransport.chartWeightedMeasure_restrict_le_smul I μ b x₀ hrho hrhop t₁ hK hKt
  obtain ⟨C₂, hC₂, hdom₂⟩ :=
    ChartTransport.chartWeightedMeasure_restrict_le_smul I μ b x₀ hrho hrhop t₂ hK hKt
  have hdom₀' :
      (ChartTransport.chartWeightedMeasure I μ b x₀ rho t₀).restrict K ≤
        ENNReal.ofReal C₀ • μ := by
    exact hdom₀.trans
      (IsOrderedSMul.smul_le_smul_left (μ.restrict K) μ Measure.restrict_le_self
        (ENNReal.ofReal C₀))
  have hdom₁' :
      (ChartTransport.chartWeightedMeasure I μ b x₀ rho t₁).restrict K ≤
        ENNReal.ofReal C₁ • μ := by
    exact hdom₁.trans
      (IsOrderedSMul.smul_le_smul_left (μ.restrict K) μ Measure.restrict_le_self
        (ENNReal.ofReal C₁))
  have hdom₂' :
      (ChartTransport.chartWeightedMeasure I μ b x₀ rho t₂).restrict K ≤
        ENNReal.ofReal C₂ • μ := by
    exact hdom₂.trans
      (IsOrderedSMul.smul_le_smul_left (μ.restrict K) μ Measure.restrict_le_self
        (ENNReal.ofReal C₂))
  obtain ⟨u, hu, hucs, husub, h0, h1, h2⟩ :=
    MeyersSerrin.exists_smooth_approx_supported_of_weakSecondDeriv_of_measure_le_smul
      (μ := μ) (ν₀ := (ChartTransport.chartWeightedMeasure I μ b x₀ rho t₀).restrict K)
      (ν₁ := (ChartTransport.chartWeightedMeasure I μ b x₀ rho t₁).restrict K)
      (ν₂ := (ChartTransport.chartWeightedMeasure I μ b x₀ rho t₂).restrict K)
      (c₀ := ENNReal.ofReal C₀) (c₁ := ENNReal.ofReal C₁) (c₂ := ENNReal.ofReal C₂)
      (Ω := chartU I x₀) (isOpen_chartU' I x₀) hf hg hhmem hweak hFcs hFsub
      hdom₀' hdom₁' hdom₂' hε
  refine ⟨u, C₀, C₁, C₂, hC₀, hC₁, hC₂, hu, hucs, husub, ?_, ?_, ?_⟩
  · simpa only [F] using h0
  · simpa only [F] using h1
  · simpa only [F] using h2

/-- **the component reading commutes with subtraction on `chartU`** — the form the caller meets,
with the two readings differentiable because the functions are `MDifferentiable` and `chartU` is
open. -/
theorem compRep_sub (x₀ : M) {ι' : Type*} (eb : Module.Basis ι' ℝ E) (i : ι')
    {h g : M → ℝ} (hh : MDifferentiable I 𝓘(ℝ, ℝ) h) (hg : MDifferentiable I 𝓘(ℝ, ℝ) g)
    {y : E} (hy : y ∈ chartU I x₀) :
    compRep I x₀ eb i (h - g) y = compRep I x₀ eb i h y - compRep I x₀ eb i g y :=
  compRep_sub_of_differentiableAt I x₀ eb i (differentiableAt_chartRep I x₀ hh hy)
    (differentiableAt_chartRep I x₀ hg hy)

end Riemannian


/-! ## 7. Non-vacuity

The hypotheses of the crux are satisfiable with a genuinely non-zero function: on the model
manifold `M = E = H = ℝ` the honest part of the chart is all of `ℝ`, so *every* compactly supported
`C^n` function qualifies, and its chart reading is the function itself. -/

section Witness

theorem chartU_self_eq_univ : chartU (M := ℝ) 𝓘(ℝ, ℝ) 0 = Set.univ := by
  simp [chartU, chartAt_self_eq]

theorem extChartAt_self_symm_image (s : Set ℝ) :
    ((extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm '' s) = s := by
  simp [extChartAt, chartAt_self_eq]

/-- the reading of a function on the model manifold is the function itself -/
example (h : ℝ → ℝ) : chartRep (M := ℝ) 𝓘(ℝ, ℝ) 0 h = h := by
  funext y
  exact chartRep_eq_of_mem' (M := ℝ) 𝓘(ℝ, ℝ) 0 h (by rw [chartU_self_eq_univ]; trivial)

/-- **the crux is not vacuous**: every compactly supported `C^∞` function on `ℝ` satisfies its
hypotheses. -/
example {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hcs : HasCompactSupport h) :
    ContDiff ℝ ∞ (chartRep (M := ℝ) 𝓘(ℝ, ℝ) 0 h) := by
  refine contDiff_chartRep_of_compactSupport (M := ℝ) 𝓘(ℝ, ℝ) (K := tsupport h) 0 hcs ?_
    hh.contMDiff ?_
  · rw [chartU_self_eq_univ]
    exact Set.subset_univ _
  · intro p hp
    rw [extChartAt_self_symm_image] at hp
    exact image_eq_zero_of_notMem_tsupport hp

/-- and the witness is genuinely non-trivial: a bump function is such an `h` -/
example (ψ : ContDiffBump (0 : ℝ)) :
    ContDiff ℝ ∞ (chartRep (M := ℝ) 𝓘(ℝ, ℝ) 0 ψ) ∧ ψ 0 ≠ 0 := by
  constructor
  · refine contDiff_chartRep_of_compactSupport (M := ℝ) 𝓘(ℝ, ℝ) (K := tsupport ψ) 0
      ψ.hasCompactSupport ?_ ψ.contDiff.contMDiff ?_
    · rw [chartU_self_eq_univ]
      exact Set.subset_univ _
    · intro p hp
      rw [extChartAt_self_symm_image] at hp
      exact image_eq_zero_of_notMem_tsupport hp
  · have h1 : (ψ : ℝ → ℝ) 0 = 1 := ψ.one_of_mem_closedBall (by simp [ψ.rIn_pos.le])
    rw [h1]
    norm_num

end Witness


/-! ### The heavy instance set is inhabited

Part 5 carries a long typeclass list — a Riemannian bundle on the tangent bundle, continuous in the
base — and a vacuous instance set would make everything in it vacuous.  It is not vacuous:
`RiemannianVolume`'s reference manifold `REF.MI = Icc 0 1`, with the standard metric, satisfies all
of it, so `exists_smooth_approx_chartRep` genuinely applies there. -/

section HeavyWitness

open REF

attribute [local instance] REF.RBstd

example (x₀ : REF.MI) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : REF.E1 → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ chartU (𝓡∂ 1) x₀ ∧
      eLpNorm (w - chartRep (𝓡∂ 1) x₀ (0 : REF.MI → ℝ)) 2 (volume : Measure REF.E1)
          < ENNReal.ofReal ε ∧
      eLpNorm ((fun y ↦ fderiv ℝ w y (b1 0))
          - compRep (𝓡∂ 1) x₀ b1 0 (0 : REF.MI → ℝ)) 2 (volume : Measure REF.E1)
          < ENNReal.ofReal ε :=
  exists_smooth_approx_chartRep (𝓡∂ 1) (volume : Measure REF.E1) x₀ b1 0 isCompact_empty
    (Set.empty_subset _) (HasContGrad.zero (𝓡∂ 1)) (fun _ _ ↦ rfl) hε

end HeavyWitness

end SteklovLean.ChartBridge

section AxiomCheck
/-- info: 'SteklovLean.ChartBridge.chartRep_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.chartRep_add
/-- info: 'SteklovLean.ChartBridge.chartRep_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.chartRep_sub
/-- info: 'SteklovLean.ChartBridge.chartRep_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.chartRep_smul
/-- info: 'SteklovLean.ChartBridge.compRep_sub_of_differentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.compRep_sub_of_differentiableAt
/-- info: 'SteklovLean.ChartBridge.compRep_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.compRep_sub
/-- info: 'SteklovLean.ChartBridge.compRep_chartPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.compRep_chartPush
/-- info: 'SteklovLean.ChartBridge.chartRep_eq_zero_of_notMem_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.chartRep_eq_zero_of_notMem_K
/-- info: 'SteklovLean.ChartBridge.hasCompactSupport_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.hasCompactSupport_chartRep
/-- info: 'SteklovLean.ChartBridge.hasCompactSupport_compRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.hasCompactSupport_compRep
/-- info: 'SteklovLean.ChartBridge.contDiff_chartRep_of_compactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.contDiff_chartRep_of_compactSupport
/-- info: 'SteklovLean.ChartBridge.differentiable_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.differentiable_chartRep
/-- info: 'SteklovLean.ChartBridge.continuous_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.continuous_chartRep
/-- info: 'SteklovLean.ChartBridge.continuous_compRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.continuous_compRep
/-- info: 'SteklovLean.ChartBridge.hasWeakLineDerivAt_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.hasWeakLineDerivAt_chartRep
/-- info: 'SteklovLean.ChartBridge.memLp_chartRep_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.memLp_chartRep_two
/-- info: 'SteklovLean.ChartBridge.memLp_compRep_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.memLp_compRep_two
/-- info: 'SteklovLean.ChartBridge.exists_smooth_approx_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.exists_smooth_approx_chartRep
/-- info: 'SteklovLean.ChartBridge.exists_smooth_approx_chartRep_second_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartBridge.exists_smooth_approx_chartRep_second_weighted
end AxiomCheck
