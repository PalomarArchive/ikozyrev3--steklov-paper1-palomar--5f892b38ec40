module

/-
Scratch file (round 5): making the LOCAL approximant land in a COMPACT set.

The localised Euclidean Meyers-Serrin returns `tsupport w ⊆ Ω` with `Ω` OPEN, because it simply
propagates the open set it was handed.  The backward transport of `SteklovLean.NormTransport`
needs the manifold function to vanish off `(extChartAt I x₀).symm '' K` with `K` COMPACT.  So the
two ends of the chain did not meet.

Nothing new is proved analytically.  The mollification argument already chooses its bump radius so
small that the cthickening of `tsupport u` stays inside the open set it was given
(`MeyersSerrin.tsupport_convolution_bump_subset` plus `IsCompact.exists_cthickening_subset_open`);
feeding it `Ω := interior K` therefore lands the approximant inside `K`.  What follows is that
re-parameterisation, carried through the `∀ i`-inside-`∃ w` variant that the gluing calls, plus
the compact-neighbourhood lemma that produces the `K`, plus - as a capstone - the statement that
the two ends now genuinely MEET: the pushforward of the compactly supported approximant satisfies,
verbatim, the `hlocal` hypothesis of `SteklovLean.SumStep.exists_smooth_approx_of_local`.

Every bound is in `ℝ≥0∞`.  No `.toReal` occurs in any conclusion: `ENNReal.toReal ⊤ = 0`, so
`(eLpNorm …).toReal < ε` would be satisfied by an INFINITE norm.
-/
public import SteklovLean.AllDirections
public import SteklovLean.SumStep

@[expose] public section

open MeasureTheory Filter Set Function ContinuousLinearMap Bundle
open scoped Convolution ENNReal Topology Manifold ContDiff

noncomputable section

namespace SteklovLean.CompactReturn

open SteklovLean SteklovLean.Pointwise SteklovLean.MS SteklovLean.ClosableManifold
open SteklovLean.ContGrad SteklovLean.ChartPush

/-! ## 1. The Euclidean statements, with a compact return

`IsCompact K` is *not* needed for any of part 1: what makes the argument work is only that
`tsupport u ⊆ interior K`, i.e. that `K` is a NEIGHBOURHOOD of the support.  Compactness is what
the caller needs downstream, and it is produced in part 3. -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **(3), the instance cost.**  `exists_compact_between` needs `LocallyCompactSpace E`; on a
finite-dimensional real normed space that is FREE, and this lemma is the proof — Lean finds it by
`inferInstance` from `FiniteDimensional ℝ E` alone. -/
theorem locallyCompactSpace_of_finiteDimensional : LocallyCompactSpace E := inferInstance

omit [MeasurableSpace E] [BorelSpace E] in
/-- **(3), the Euclidean half.**  A compact neighbourhood inside an open set:
`Mathlib.Topology.Compactness.LocallyCompact.exists_compact_between`, with its
`LocallyCompactSpace` instance discharged by the block above. -/
theorem exists_compact_nbhd {S U : Set E} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ K : Set E, IsCompact K ∧ S ⊆ interior K ∧ K ⊆ U :=
  exists_compact_between hS hU hSU

/-- **(1).**  Meyers-Serrin, localised, with the approximant supported in a set `K` given in
ADVANCE: the hypothesis is `tsupport u ⊆ interior K`, and the conclusion is `tsupport w ⊆ K`.
The proof runs the existing argument on the open set `interior K`. -/
theorem exists_smooth_approx_supported_of_weakDeriv_compact {K : Set E} {u g : E → ℝ} {v : E}
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) (hw : WeakDeriv.HasWeakLineDerivAt μ u g v)
    (hcs : HasCompactSupport u) (hsub : tsupport u ⊆ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ K ∧
      eLpNorm (w - u) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun y ↦ fderiv ℝ w y v) - g) 2 μ < ENNReal.ofReal ε := by
  obtain ⟨w, h1, h2, h3, h4, h5⟩ :=
    MeyersSerrin.exists_smooth_approx_supported_of_weakDeriv (μ := μ) isOpen_interior hu hg hw
      hcs hsub hε
  exact ⟨w, h1, h2, h3.trans interior_subset, h4, h5⟩

/-- **(2), the Euclidean half.**  The same, with `∀ i` INSIDE `∃ w`: one approximant good for
every direction at once, supported in the prescribed `K`. -/
theorem exists_smooth_approx_supported_of_weakDeriv_forall_compact {ι : Type*} [Finite ι]
    {K : Set E} {u : E → ℝ} {g : ι → E → ℝ} {v : ι → E}
    (hu : MemLp u 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hw : ∀ i, WeakDeriv.HasWeakLineDerivAt μ u (g i) (v i))
    (hcs : HasCompactSupport u) (hsub : tsupport u ⊆ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ K ∧
      eLpNorm (w - u) 2 μ < ENNReal.ofReal ε ∧
      ∀ i, eLpNorm ((fun y ↦ fderiv ℝ w y (v i)) - g i) 2 μ < ENNReal.ofReal ε := by
  obtain ⟨w, h1, h2, h3, h4, h5⟩ :=
    AllDirections.exists_smooth_approx_supported_of_weakDeriv_forall (μ := μ) isOpen_interior
      hu hg hw hcs hsub hε
  exact ⟨w, h1, h2, h3.trans interior_subset, h4, h5⟩

end Euclidean


/-! ## 2. THE DELIVERABLE: the chart bridge with a compact return -/

section Riemannian

open SteklovLean.ChartBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

set_option linter.unusedSectionVars false in
/-- **(3), the chart form.**  From a compact `S` inside the honest part of the chart, a compact
neighbourhood `K` of `S` still inside the honest part.  In practice `S` is the chart image of the
support of one partition piece. -/
theorem exists_compact_nbhd_chartU (x₀ : M) {S : Set E} (hS : IsCompact S)
    (hSsub : S ⊆ chartU I x₀) :
    ∃ K : Set E, IsCompact K ∧ S ⊆ interior K ∧ K ⊆ chartU I x₀ :=
  exists_compact_nbhd hS (isOpen_chartU' I x₀) hSsub

set_option linter.unusedSectionVars false in
/-- **the hypothesis pattern of the deliverable is inhabited by a NON-degenerate pair.**  On a
boundaryless model, `S = {extChartAt I x₀ x₀}` is a nonempty compact subset of `chartU I x₀`
(`NormTransport.singleton_subset_chartU`), and part (3) upgrades it to a compact neighbourhood
`K`. -/
theorem exists_nonempty_compact_pair [I.Boundaryless] (x₀ : M) :
    ∃ S K : Set E, S.Nonempty ∧ IsCompact S ∧ IsCompact K ∧ S ⊆ interior K ∧
      K ⊆ chartU I x₀ := by
  obtain ⟨K, hK, hSK, hKsub⟩ :=
    exists_compact_nbhd_chartU I x₀ (isCompact_singleton (x := extChartAt I x₀ x₀))
      (NormTransport.singleton_subset_chartU I x₀)
  exact ⟨_, K, singleton_nonempty _, isCompact_singleton, hK, hSK, hKsub⟩

/-- **(2), THE DELIVERABLE.**  `SteklovLean.AllDirections.exists_smooth_approx_chartRep_forall`
with a COMPACT return: the approximant is supported inside the prescribed `K`, not merely inside
the open `chartU I x₀`.

`S` is where the function lives (`h` vanishes off the chart piece over `S`); `K` is the set the
approximant is required to stay in, given in ADVANCE — which matters, because the transport
constants of `SteklovLean.NormTransport` depend on `K`, so the caller must fix `K` before `ε`.

`IsCompact K` is not needed for the proof; only `S ⊆ interior K` is.  It is not assumed here, so
that the statement is the stronger one; the caller gets it from
`exists_compact_nbhd_chartU`. -/
theorem exists_smooth_approx_chartRep_forall_compact (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : M)
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E) {S K : Set E}
    (hS : IsCompact S) (hSK : S ⊆ interior K) (hKsub : K ⊆ chartU I x₀)
    {h : M → ℝ} (hcg : HasContGrad I h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' S → h p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ K ∧
      eLpNorm (w - chartRep I x₀ h) 2 μ < ENNReal.ofReal ε ∧
      ∀ i : ι', eLpNorm ((fun y ↦ fderiv ℝ w y (eb i)) - compRep I x₀ eb i h) 2 μ
        < ENNReal.ofReal ε := by
  have hSsub : S ⊆ chartU I x₀ := hSK.trans (interior_subset.trans hKsub)
  exact exists_smooth_approx_supported_of_weakDeriv_forall_compact (μ := μ)
    (memLp_chartRep_two I μ x₀ hS hSsub hcg.mdifferentiable hsupp)
    (fun i ↦ memLp_compRep_two I μ x₀ eb i hS hSsub hcg hsupp)
    (fun i ↦ hasWeakLineDerivAt_chartRep I μ x₀ eb i hS hSsub hcg hsupp)
    (hasCompactSupport_chartRep I x₀ hS hSsub hsupp)
    ((tsupport_chartRep_subset I x₀ hS hSsub hsupp).trans hSK) hε

/-- the packaged form, for a caller that has no `K` yet: the compact neighbourhood is produced
along with the approximant. -/
theorem exists_compact_and_smooth_approx_chartRep_forall (μ : Measure E) [μ.IsAddHaarMeasure]
    (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E) {S : Set E}
    (hS : IsCompact S) (hSsub : S ⊆ chartU I x₀) {h : M → ℝ} (hcg : HasContGrad I h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' S → h p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ S ⊆ interior K ∧ K ⊆ chartU I x₀ ∧
      ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ K ∧
        eLpNorm (w - chartRep I x₀ h) 2 μ < ENNReal.ofReal ε ∧
        ∀ i : ι', eLpNorm ((fun y ↦ fderiv ℝ w y (eb i)) - compRep I x₀ eb i h) 2 μ
          < ENNReal.ofReal ε := by
  obtain ⟨K, hK, hSK, hKsub⟩ := exists_compact_nbhd_chartU I x₀ hS hSsub
  exact ⟨K, hK, hSK, hKsub,
    exists_smooth_approx_chartRep_forall_compact I μ x₀ eb hS hSK hKsub hcg hsupp hε⟩

/-- nothing is lost: the previous, open-set-valued
`AllDirections.exists_smooth_approx_chartRep_forall` is recovered from the compact version by
`K ⊆ chartU I x₀`. -/
theorem exists_smooth_approx_chartRep_forall_recovered (μ : Measure E) [μ.IsAddHaarMeasure]
    (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E) {S : Set E}
    (hS : IsCompact S) (hSsub : S ⊆ chartU I x₀) {h : M → ℝ} (hcg : HasContGrad I h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' S → h p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ chartU I x₀ ∧
      eLpNorm (w - chartRep I x₀ h) 2 μ < ENNReal.ofReal ε ∧
      ∀ i : ι', eLpNorm ((fun y ↦ fderiv ℝ w y (eb i)) - compRep I x₀ eb i h) 2 μ
        < ENNReal.ofReal ε := by
  obtain ⟨K, -, -, hKsub, w, h1, h2, h3, h4, h5⟩ :=
    exists_compact_and_smooth_approx_chartRep_forall I μ x₀ eb hS hSsub hcg hsupp hε
  exact ⟨w, h1, h2, h3.trans hKsub, h4, h5⟩

end Riemannian


/-! ## 3. Where the pushforward lives

This is the clause the backward transport asks for, and the one the open-set return could not
supply: the pushforward of a `w` supported in `K` vanishes off the chart piece over `K`. -/

section Push

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

theorem chartSupp_subset_image (x₀ : M) {w : E → ℝ} {K : Set E} (hwK : tsupport w ⊆ K) :
    chartSupp I x₀ w ⊆ (extChartAt I x₀).symm '' K :=
  Set.image_mono hwK

/-- **the ends meet.**  `NormTransport.exists_eLpNorm_le_chart_mu0/_mu1` and
`NormTransport.exists_eLpNorm_dfNorm_le_sum_mu1` all require exactly this hypothesis, with `K`
compact. -/
theorem chartPush_eq_zero_off_chartPiece (x₀ : M) {w : E → ℝ} {K : Set E}
    (hwK : tsupport w ⊆ K) {p : M} (hp : p ∉ (extChartAt I x₀).symm '' K) :
    chartPush I x₀ w p = 0 :=
  chartPush_eq_zero_of_notMem_chartSupp I x₀ (fun hmem ↦ hp (chartSupp_subset_image I x₀ hwK hmem))

/-- the round trip is GLOBAL once the support sits inside the chart: reading the pushforward back
returns `w` on all of `E`, not merely on `chartU I x₀`, because off `chartU I x₀` both sides
vanish. -/
theorem chartRep_chartPush_eq (x₀ : M) {w : E → ℝ} {K : Set E} (hwK : tsupport w ⊆ K)
    (hKsub : K ⊆ chartU I x₀) : chartRep I x₀ (chartPush I x₀ w) = w := by
  funext y
  by_cases hy : y ∈ chartU I x₀
  · exact chartRep_chartPush I x₀ w hy
  · rw [ChartBridge.chartRep_eq_zero_of_notMem I x₀ _ hy]
    exact (image_eq_zero_of_notMem_tsupport (fun hmem ↦ hy (hKsub (hwK hmem)))).symm

/-- **the support of the DIFFERENCE.**  `chartPush I x₀ w - h` vanishes off the chart piece over
`K`: the transport does because `tsupport w ⊆ K`, and `h` does by hypothesis.  This is the exact
input format of the backward transport estimates
(`NormTransport.exists_eLpNorm_le_chart_mu0` and friends), which is why it is worth a name:
any local step that pushes a chart-supported approximant back to `M` needs precisely this
clause, whatever the approximant was. -/
theorem sub_eq_zero_off_chartPiece (x₀ : M) {w : E → ℝ} {K : Set E}
    (hwK : tsupport w ⊆ K) {h : M → ℝ}
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) :
    ∀ p, p ∉ (extChartAt I x₀).symm '' K → (chartPush I x₀ w - h) p = 0 := by
  intro p hp
  show chartPush I x₀ w p - h p = 0
  rw [chartPush_eq_zero_off_chartPiece I x₀ hwK hp, hsupp p hp, sub_zero]

end Push


/-! ## 4. Capstone: the two ends joined

The output is, verbatim, one instance of the `hlocal` hypothesis of
`SteklovLean.SumStep.exists_smooth_approx_of_local`. -/

section Capstone

open SteklovLean.ChartBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)

/-! ### The chart reading of the difference, over `μ.restrict K`

Both slots of the manifold norm are estimated by first transporting to `μ.restrict K` and then
comparing with the Euclidean error over all of `μ`.  The second half of that is free in both
cases — `μ.restrict K ≤ μ`, so `eLpNorm_mono_measure` applies — and what differs is only how the
chart reading of a difference is identified.  These two lemmas isolate that, so the capstone's
`calc` blocks are arithmetic. -/

set_option linter.unusedSectionVars false in
/-- **the `j = 0` half.**  The chart reading of `chartPush w - h`, measured over `μ.restrict K`,
is at most the Euclidean error `‖w - chartRep h‖`, measured over all of `μ`.  The round trip
`chartRep ∘ chartPush = id` is global here (`chartRep_chartPush_eq`), so the identification is an
equality of functions, not merely an a.e. one. -/
theorem eLpNorm_chartRep_sub_le (x₀ : M) {K : Set E} (hKsub : K ⊆ chartU I x₀)
    {w : E → ℝ} (hwK : tsupport w ⊆ K) (h : M → ℝ) :
    eLpNorm (chartRep I x₀ (chartPush I x₀ w - h)) 2 (μ.restrict K)
      ≤ eLpNorm (w - chartRep I x₀ h) 2 μ := by
  rw [ChartBridge.chartRep_sub I x₀ _ h, chartRep_chartPush_eq I x₀ hwK hKsub]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

set_option linter.unusedSectionVars false in
/-- **the `j = 1` half**, one basis direction at a time.  `compRep` of a difference splits only
ON `chartU I x₀`, so the identification is NOT global this time; but `μ.restrict K` sees only
`K ⊆ chartU I x₀`, so an a.e. congruence is enough, and then the same free
`eLpNorm_mono_measure`. -/
theorem eLpNorm_compRep_sub_le [T2Space M] (x₀ : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (eb : Module.Basis ι' ℝ E) (i : ι') {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x₀) {w : E → ℝ} (hw : ContDiff ℝ ∞ w) (hwcs : HasCompactSupport w)
    (hwK : tsupport w ⊆ K) {h : M → ℝ} (hh : MDifferentiable I 𝓘(ℝ, ℝ) h) :
    eLpNorm (compRep I x₀ eb i (chartPush I x₀ w - h)) 2 (μ.restrict K)
      ≤ eLpNorm ((fun y ↦ fderiv ℝ w y (eb i)) - compRep I x₀ eb i h) 2 μ := by
  have hsub' : tsupport w ⊆ chartU I x₀ := hwK.trans hKsub
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by simp)
  have hpushmd : MDifferentiable I 𝓘(ℝ, ℝ) (chartPush I x₀ w) :=
    (contMDiff_chartPush_of_chartU I x₀ hw1 hwcs hsub').mdifferentiable one_ne_zero
  have hcongr : eLpNorm (compRep I x₀ eb i (chartPush I x₀ w - h)) 2 (μ.restrict K)
      = eLpNorm ((fun y ↦ fderiv ℝ w y (eb i)) - compRep I x₀ eb i h) 2 (μ.restrict K) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy
    have hyU : y ∈ chartU I x₀ := hKsub hy
    rw [compRep_sub I x₀ eb i hpushmd hh hyU, compRep_chartPush I x₀ eb i w hyU]
    rfl
  rw [hcongr]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

set_option linter.unusedSectionVars false in
/-- **THE LOCAL STEP, END TO END.**  `h` is a `C¹` function with continuous gradient on `M`,
supported in the chart piece over a compact `S`; `K` is a compact neighbourhood of `S` inside the
honest part of the chart.  Then, to any accuracy `η`, there is a `C^∞` compactly supported
function `g` on `M`, still supported in the chart piece over `K`, approximating `h` in BOTH terms
of the weighted Sobolev norm.

This is the shape `SteklovLean.SumStep.exists_smooth_approx_of_local` consumes as `hlocal`.

Both bounds are strict inequalities against `ENNReal.ofReal η` in `ℝ≥0∞`, hence in particular
force the norms to be finite; no `.toReal` occurs. -/
theorem exists_smooth_approx_piece [T2Space M] [IsManifold I ∞ M] (x₀ : M)
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E) {S K : Set E}
    (hS : IsCompact S) (hK : IsCompact K) (hSK : S ⊆ interior K) (hKsub : K ⊆ chartU I x₀)
    (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x)
    {h : M → ℝ} (hcg : HasContGrad I h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' S → h p = 0) {η : ℝ} (hη : 0 < η) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ HasCompactSupport g ∧
      (∀ p, p ∉ (extChartAt I x₀).symm '' K → g p = 0) ∧
      eLpNorm (g - h) 2 (mu0 I μ b rho δ) < ENNReal.ofReal η ∧
      eLpNorm (dfNorm I (g - h)) 2 (mu1 I μ b rho δ) < ENNReal.ofReal η := by
  classical
  have hSKsub : S ⊆ K := hSK.trans interior_subset
  -- `h` vanishes off the LARGER chart piece too
  have hsuppK : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0 := fun p hp ↦
    hsupp p (fun hm ↦ hp (Set.image_mono hSKsub hm))
  -- the two transport constants, extracted BEFORE `ε` is chosen: they depend on `K`, not on `g`
  obtain ⟨C₁, hC₁, hA⟩ :=
    NormTransport.exists_eLpNorm_le_chart_mu0 I μ b rho δ x₀ hK hKsub hrhoc hrhop
  obtain ⟨C₂, hC₂, hB⟩ :=
    NormTransport.exists_eLpNorm_dfNorm_le_sum_mu1 I μ b rho δ x₀ eb hK hKsub hrhoc hrhop
  -- the Euclidean tolerance
  set N : ℝ := (Fintype.card ι' : ℝ) with hN
  have hNn : (0 : ℝ) ≤ N := by positivity
  have hCN : (0 : ℝ) ≤ C₂ * N := mul_nonneg hC₂ hNn
  have hD : (0 : ℝ) < 1 + C₁ + C₂ * N := by linarith
  set ε : ℝ := η / (1 + C₁ + C₂ * N) with hεdef
  have hε : 0 < ε := div_pos hη hD
  have hDε : (1 + C₁ + C₂ * N) * ε = η := by
    rw [hεdef]; field_simp
  have hb1 : C₁ * ε < η := by
    rw [← hDε]; exact mul_lt_mul_of_pos_right (by linarith) hε
  have hb2 : C₂ * (N * ε) < η := by
    rw [← hDε, ← mul_assoc]; exact mul_lt_mul_of_pos_right (by linarith) hε
  -- the Euclidean approximant, landing in `K`
  obtain ⟨w, hwsm, hwcs, hwK, hw0, hw1⟩ :=
    exists_smooth_approx_chartRep_forall_compact I μ x₀ eb hS hSK hKsub hcg hsupp hε
  -- its pushforward
  refine ⟨chartPush I x₀ w, ?_, ?_, ?_, ?_, ?_⟩
  · exact contMDiff_chartPush_of_chartU I x₀ hwsm hwcs (hwK.trans hKsub)
  · exact hasCompactSupport_chartPush_of_chartU I hwcs (hwK.trans hKsub)
  · exact fun p hp ↦ chartPush_eq_zero_off_chartPiece I x₀ hwK hp
  all_goals {
    -- shared bookkeeping
    have hgcm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (chartPush I x₀ w) :=
      contMDiff_chartPush_of_chartU I x₀ hwsm hwcs (hwK.trans hKsub)
    have hzero : ∀ p, p ∉ (extChartAt I x₀).symm '' K → (chartPush I x₀ w - h) p = 0 :=
      sub_eq_zero_off_chartPiece I x₀ hwK hsuppK
    first
    | -- the `j = 0` term
      (have hmeas : Measurable (chartPush I x₀ w - h) :=
        (hgcm.continuous.sub hcg.mdifferentiable.continuous).measurable
       calc eLpNorm (chartPush I x₀ w - h) 2 (mu0 I μ b rho δ)
           ≤ ENNReal.ofReal C₁
               * eLpNorm (chartRep I x₀ (chartPush I x₀ w - h)) 2 (μ.restrict K) :=
             hA _ hmeas hzero
         _ ≤ ENNReal.ofReal C₁ * eLpNorm (w - chartRep I x₀ h) 2 μ :=
             mul_le_mul' le_rfl (eLpNorm_chartRep_sub_le I μ x₀ hKsub hwK h)
         _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal ε := mul_le_mul' le_rfl hw0.le
         _ = ENNReal.ofReal (C₁ * ε) := (ENNReal.ofReal_mul hC₁).symm
         _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr hb1)
    | -- the `j = 1` term
      (have hcgG : HasContGrad I (chartPush I x₀ w) :=
         hasContGrad_of_contMDiff I (hgcm.of_le (by exact_mod_cast le_top))
       have hcgD : HasContGrad I (chartPush I x₀ w - h) := by
         have hx := HasContGrad.add I hcgG (HasContGrad.neg I hcg)
         rwa [← sub_eq_add_neg] at hx
       have hdf : ∀ p, p ∉ (extChartAt I x₀).symm '' K →
           dfNorm I (chartPush I x₀ w - h) p = 0 :=
         NormTransport.dfNorm_eq_zero_off_chartPiece I x₀ hK hKsub hzero
       have hcard : ∑ _i : ι', ENNReal.ofReal ε = ENNReal.ofReal (N * ε) := by
         rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hN,
           ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
       calc eLpNorm (dfNorm I (chartPush I x₀ w - h)) 2 (mu1 I μ b rho δ)
           ≤ ENNReal.ofReal C₂
               * ∑ i, eLpNorm (compRep I x₀ eb i (chartPush I x₀ w - h)) 2 (μ.restrict K) :=
             hB _ hcgD hdf
         _ ≤ ENNReal.ofReal C₂ * ∑ i : ι',
               eLpNorm ((fun y ↦ fderiv ℝ w y (eb i)) - compRep I x₀ eb i h) 2 μ :=
             mul_le_mul' le_rfl (Finset.sum_le_sum (fun i _ ↦
               eLpNorm_compRep_sub_le I μ x₀ eb i hK hKsub hwsm hwcs hwK hcg.mdifferentiable))
         _ ≤ ENNReal.ofReal C₂ * ∑ _i : ι', ENNReal.ofReal ε :=
             mul_le_mul' le_rfl (Finset.sum_le_sum (fun i _ ↦ (hw1 i).le))
         _ = ENNReal.ofReal C₂ * ENNReal.ofReal (N * ε) := by rw [hcard]
         _ = ENNReal.ofReal (C₂ * (N * ε)) := (ENNReal.ofReal_mul hC₂).symm
         _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr hb2) }

set_option linter.unusedSectionVars false in
/-- **The interface check: the two ends really meet.**  Given, for each partition index `j`, the
chart data for the piece `chi j * f` — a chart point, a compact `S` carrying the piece, and a
compact neighbourhood `K` of `S` inside the honest part of that chart — the capstone supplies,
verbatim, the `hlocal` hypothesis of `SteklovLean.SumStep.exists_smooth_approx_of_local`. -/
theorem hlocal_of_chartData [T2Space M] [IsManifold I ∞ M]
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E)
    (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x)
    {κ : Type*} {chi : κ → M → ℝ} {f : M → ℝ}
    (hdata : ∀ j : κ, ∃ (x₀ : M) (S K : Set E), IsCompact S ∧ IsCompact K ∧ S ⊆ interior K ∧
      K ⊆ chartU I x₀ ∧ HasContGrad I (fun x ↦ chi j x * f x) ∧
      ∀ p, p ∉ (extChartAt I x₀).symm '' S → chi j p * f p = 0) :
    ∀ (j : κ) (η : ℝ), 0 < η → ∃ g : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ HasCompactSupport g ∧
      eLpNorm (g - fun x ↦ chi j x * f x) 2 (mu0 I μ b rho δ) < ENNReal.ofReal η ∧
      eLpNorm (dfNorm I (g - fun x ↦ chi j x * f x)) 2 (mu1 I μ b rho δ) < ENNReal.ofReal η := by
  intro j η hη
  obtain ⟨x₀, S, K, hS, hK, hSK, hKsub, hcg, hsupp⟩ := hdata j
  obtain ⟨g, hg1, hg2, -, hg4, hg5⟩ :=
    exists_smooth_approx_piece I μ b rho δ x₀ eb hS hK hSK hKsub hrhoc hrhop hcg hsupp hη
  exact ⟨g, hg1, hg2, hg4, hg5⟩

set_option linter.unusedSectionVars false in
/-- **Meyers–Serrin on a manifold, modulo chart data.**  With the compact return in place, the
finite-sum assembly of `SteklovLean.SumStep` composes with the local step of this file: the ONLY
thing still to be supplied is the chart data `hdata`, i.e. a chart and a compact neighbourhood for
each partition piece.  Nothing else is missing between the two ends. -/
theorem exists_smooth_approx_of_chartData [T2Space M] [IsManifold I ∞ M]
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E)
    (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x)
    {κ : Type*} {chi : κ → M → ℝ} (J : Finset κ) {f : M → ℝ} (hf : HasContGrad I f)
    (hchi : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi j))
    (hJ : ∀ x ∈ tsupport f, ∑ j ∈ J, chi j x = 1)
    (hdata : ∀ j : κ, ∃ (x₀ : M) (S K : Set E), IsCompact S ∧ IsCompact K ∧ S ⊆ interior K ∧
      K ⊆ chartU I x₀ ∧ HasContGrad I (fun x ↦ chi j x * f x) ∧
      ∀ p, p ∉ (extChartAt I x₀).symm '' S → chi j p * f p = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ HasCompactSupport g ∧
      eLpNorm (g - f) 2 (mu0 I μ b rho δ) < ENNReal.ofReal ε ∧
      eLpNorm (dfNorm I (g - f)) 2 (mu1 I μ b rho δ) < ENNReal.ofReal ε :=
  SumStep.exists_smooth_approx_of_local I μ b rho δ J hf hchi hJ
    (hlocal_of_chartData I μ b rho δ eb hrhoc hrhop hdata) hε

/-! ### Non-vacuity: the heavy instance set of the capstone is inhabited

The capstone carries a long typeclass list — a Riemannian bundle on the tangent bundle, continuous
in the base, plus `T2Space M` and the `C^∞` manifold upgrade that the pushforward needs.  A vacuous
instance set would make it vacuously true.  It is not vacuous: `RiemannianVolume`'s reference
manifold `REF.MI = Icc 0 1`, with the standard metric and the weight `rho ≡ 1`, satisfies all of
it. -/

section HeavyWitness

open REF

attribute [local instance] REF.RBstd

example (x₀ : REF.MI) (δ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ g : REF.MI → ℝ, ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ g ∧ HasCompactSupport g ∧
      (∀ p, p ∉ (extChartAt (𝓡∂ 1) x₀).symm '' (∅ : Set REF.E1) → g p = 0) ∧
      eLpNorm (g - (0 : REF.MI → ℝ)) 2
          (mu0 (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ ↦ (1:ℝ)) δ) < ENNReal.ofReal η ∧
      eLpNorm (dfNorm (𝓡∂ 1) (g - (0 : REF.MI → ℝ))) 2
          (mu1 (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ ↦ (1:ℝ)) δ) < ENNReal.ofReal η :=
  exists_smooth_approx_piece (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ ↦ (1:ℝ)) δ x₀ b1
    isCompact_empty isCompact_empty (by simp) (Set.empty_subset _) continuous_const
    (fun _ ↦ one_pos) (HasContGrad.zero (𝓡∂ 1)) (fun _ _ ↦ rfl) hη

end HeavyWitness

end Capstone

end SteklovLean.CompactReturn

section AxiomCheck
/-- info: 'SteklovLean.CompactReturn.locallyCompactSpace_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.locallyCompactSpace_of_finiteDimensional
/-- info: 'SteklovLean.CompactReturn.exists_compact_nbhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.exists_compact_nbhd
/-- info: 'SteklovLean.CompactReturn.exists_smooth_approx_supported_of_weakDeriv_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.exists_smooth_approx_supported_of_weakDeriv_compact
/-- info: 'SteklovLean.CompactReturn.exists_smooth_approx_supported_of_weakDeriv_forall_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.exists_smooth_approx_supported_of_weakDeriv_forall_compact
/-- info: 'SteklovLean.CompactReturn.exists_compact_nbhd_chartU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.exists_compact_nbhd_chartU
/-- info: 'SteklovLean.CompactReturn.exists_nonempty_compact_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.exists_nonempty_compact_pair
/-- info: 'SteklovLean.CompactReturn.exists_smooth_approx_chartRep_forall_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.exists_smooth_approx_chartRep_forall_compact
/-- info: 'SteklovLean.CompactReturn.exists_compact_and_smooth_approx_chartRep_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.exists_compact_and_smooth_approx_chartRep_forall
/-- info: 'SteklovLean.CompactReturn.exists_smooth_approx_chartRep_forall_recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.exists_smooth_approx_chartRep_forall_recovered
/-- info: 'SteklovLean.CompactReturn.chartSupp_subset_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.chartSupp_subset_image
/-- info: 'SteklovLean.CompactReturn.chartPush_eq_zero_off_chartPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.chartPush_eq_zero_off_chartPiece
/-- info: 'SteklovLean.CompactReturn.chartRep_chartPush_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.chartRep_chartPush_eq
/-- info: 'SteklovLean.CompactReturn.sub_eq_zero_off_chartPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.sub_eq_zero_off_chartPiece
/-- info: 'SteklovLean.CompactReturn.eLpNorm_chartRep_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.eLpNorm_chartRep_sub_le
/-- info: 'SteklovLean.CompactReturn.eLpNorm_compRep_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.eLpNorm_compRep_sub_le
/-- info: 'SteklovLean.CompactReturn.exists_smooth_approx_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.exists_smooth_approx_piece
#check @SteklovLean.CompactReturn.exists_smooth_approx_chartRep_forall_compact
/-- info: 'SteklovLean.CompactReturn.hlocal_of_chartData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.hlocal_of_chartData
/-- info: 'SteklovLean.CompactReturn.exists_smooth_approx_of_chartData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactReturn.exists_smooth_approx_of_chartData
#check @SteklovLean.CompactReturn.exists_smooth_approx_piece
#check @SteklovLean.CompactReturn.exists_smooth_approx_of_chartData
end AxiomCheck
