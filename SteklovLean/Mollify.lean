module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section


/-!
# Mollifications converge in `L²`

The analytic input to Meyers–Serrin that goes with `SteklovLean.WeakDeriv` (the weak derivative,
and that it commutes with convolution).  The convolution bound it needs — Young's inequality at
`p = 2` against a probability density — is proved here in §1 rather than imported from
`SteklovLean.Young`, which states the sharper form in the mirrored orientation; the two differ by a
change of variables costing more invariance than the six lines below.  Mathlib's
`ContDiffBump` machinery gives convergence of a mollification *pointwise* and *almost everywhere*;
there is no `L^p` statement anywhere, and none is derivable from what is there, because the
uniform bound needs Young.

The route is the classical three-epsilon argument.  Young gives `‖φ_ε ⋆ g‖₂ ≤ ‖g‖₂` uniformly in
`ε`; for a *continuous compactly supported* `h` the mollification converges uniformly with supports
in a fixed compact, hence in `L²`; and `C_c^∞` is dense in `L²` — that last one Mathlib does have
(`MeasureTheory.Lp.dense_hasCompactSupport_contDiff`), proved by a partition of unity rather than by
mollification, which is why it is available before this file rather than after.

## Scope

Everything here is on a vector space with a translation-invariant measure.  Carrying it to the
weighted space of `SteklovLean.WeightedL2` is a localisation, not a generalisation: in a chart the
weight is bounded above and below on a compact, so the two `L²` norms are comparable there — which
is `SteklovLean.ChartTransport`.
-/
open MeasureTheory Metric Filter Function Set ContinuousLinearMap
open scoped Convolution ENNReal Topology NNReal

namespace SteklovLean.Mollify

/-! ## 1.  Young's inequality `L¹ ⋆ L² ⊆ L²`, `ℝ≥0∞` core

Mathlib has **no** convolution `L^p` bound at all, and no Minkowski *integral* inequality.
The two lemmas below supply the `p = 2` case from Hölder (`ENNReal.lintegral_mul_le_Lp_mul_Lq`)
and Tonelli (`lintegral_lintegral_swap`) only. -/

section Core

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSub₂ G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]

omit [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddLeftInvariant]
  [μ.IsAddRightInvariant] in
/-- Pointwise Cauchy–Schwarz against a probability density.  Needs no invariance of `μ` at all —
the translation only appears inside `Ψ`. -/
theorem lconv_sq_le_pointwise {Φ Ψ : G → ℝ≥0∞} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hΦ1 : ∫⁻ t, Φ t ∂μ = 1) (x : G) :
    (∫⁻ t, Φ t * Ψ (x - t) ∂μ) ^ (2:ℝ) ≤ ∫⁻ t, Φ t * Ψ (x - t) ^ (2:ℝ) ∂μ := by
  have hsq : ∀ a : ℝ≥0∞, (a ^ ((2:ℝ)⁻¹)) ^ (2:ℝ) = a := by
    intro a; rw [← ENNReal.rpow_mul]; norm_num
  have hf : Measurable fun t : G => Φ t ^ ((2:ℝ)⁻¹) := hΦ.pow_const _
  have hg : Measurable fun t : G => Φ t ^ ((2:ℝ)⁻¹) * Ψ (x - t) :=
    (hΦ.pow_const _).mul (hΨ.comp (measurable_const.sub measurable_id))
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply] at H
  have e1 : ∀ t : G, Φ t ^ ((2:ℝ)⁻¹) * (Φ t ^ ((2:ℝ)⁻¹) * Ψ (x - t)) = Φ t * Ψ (x - t) := by
    intro t
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e3 : ∀ t : G, (Φ t ^ ((2:ℝ)⁻¹) * Ψ (x - t)) ^ (2:ℝ) = Φ t * Ψ (x - t) ^ (2:ℝ) := by
    intro t; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq]
  simp only [e1, fun t => hsq (Φ t), e3] at H
  rw [hΦ1] at H
  simp only [ENNReal.one_rpow, one_mul] at H
  calc (∫⁻ t, Φ t * Ψ (x - t) ∂μ) ^ (2:ℝ)
      ≤ ((∫⁻ t, Φ t * Ψ (x - t) ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ))) ^ (2:ℝ) :=
        ENNReal.rpow_le_rpow H (by norm_num)
    _ = ∫⁻ t, Φ t * Ψ (x - t) ^ (2:ℝ) ∂μ := by rw [← ENNReal.rpow_mul]; norm_num

omit [μ.IsAddLeftInvariant] in
/-- **Young's inequality `‖Φ ⋆ Ψ‖₂ ≤ ‖Ψ‖₂` for a probability density `Φ`**, `ℝ≥0∞` form. -/
theorem lintegral_lconv_rpow_two_le {Φ Ψ : G → ℝ≥0∞} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hΦ1 : ∫⁻ t, Φ t ∂μ = 1) :
    ∫⁻ x, (∫⁻ t, Φ t * Ψ (x - t) ∂μ) ^ (2:ℝ) ∂μ ≤ ∫⁻ x, Ψ x ^ (2:ℝ) ∂μ := by
  have hmeas : Measurable (uncurry fun (x t : G) => Φ t * Ψ (x - t) ^ (2:ℝ)) :=
    (hΦ.comp measurable_snd).mul ((hΨ.comp (measurable_fst.sub measurable_snd)).pow_const _)
  calc ∫⁻ x, (∫⁻ t, Φ t * Ψ (x - t) ∂μ) ^ (2:ℝ) ∂μ
      ≤ ∫⁻ x, ∫⁻ t, Φ t * Ψ (x - t) ^ (2:ℝ) ∂μ ∂μ :=
        lintegral_mono fun x => lconv_sq_le_pointwise hΦ hΨ hΦ1 x
    _ = ∫⁻ t, ∫⁻ x, Φ t * Ψ (x - t) ^ (2:ℝ) ∂μ ∂μ := lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ t, Φ t * ∫⁻ x, Ψ (x - t) ^ (2:ℝ) ∂μ ∂μ :=
        lintegral_congr fun t =>
          lintegral_const_mul'' _ ((hΨ.comp (measurable_id.sub_const t)).pow_const _).aemeasurable
    _ = ∫⁻ t, Φ t * ∫⁻ x, Ψ x ^ (2:ℝ) ∂μ ∂μ :=
        lintegral_congr fun t => by rw [lintegral_sub_right_eq_self (fun x => Ψ x ^ (2:ℝ)) t]
    _ = (∫⁻ t, Φ t ∂μ) * ∫⁻ x, Ψ x ^ (2:ℝ) ∂μ := lintegral_mul_const'' _ hΦ.aemeasurable
    _ = ∫⁻ x, Ψ x ^ (2:ℝ) ∂μ := by rw [hΦ1, one_mul]

end Core

/-! ## 2.  Young's inequality in `eLpNorm` form for the Bochner convolution -/

section Bridge

variable {G : Type*} [MeasurableSpace G] [NormedAddCommGroup G] [BorelSpace G]
  [SecondCountableTopology G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

omit [CompleteSpace E'] in
/-- **Young's inequality** `‖φ ⋆ g‖₂ ≤ ‖g‖₂` for a nonnegative `φ` with `∫ φ = 1`. -/
theorem eLpNorm_convolution_two_le
    {φ : G → ℝ} (hφm : Measurable φ) (hφ0 : ∀ t, 0 ≤ φ t) (hφi : Integrable φ μ)
    (hφ1 : ∫ t, φ t ∂μ = 1) {g : G → E'} (hg : AEStronglyMeasurable g μ) :
    eLpNorm (φ ⋆[lsmul ℝ ℝ, μ] g) 2 μ ≤ eLpNorm g 2 μ := by
  set Φ : G → ℝ≥0∞ := fun t => ENNReal.ofReal (φ t) with hΦdef
  have hΦm : Measurable Φ := ENNReal.measurable_ofReal.comp hφm
  have hΦ1 : ∫⁻ t, Φ t ∂μ = 1 := by
    rw [hΦdef, ← ofReal_integral_eq_lintegral_ofReal hφi (Filter.Eventually.of_forall hφ0), hφ1]
    simp
  have hΨae : AEMeasurable (fun x => ‖g x‖ₑ) μ := hg.enorm
  set Ψ' : G → ℝ≥0∞ := hΨae.mk _ with hΨ'def
  have hΨ'm : Measurable Ψ' := hΨae.measurable_mk
  have hΨΨ' : (fun x => ‖g x‖ₑ) =ᵐ[μ] Ψ' := hΨae.ae_eq_mk
  have hpt : ∀ x : G, ‖(φ ⋆[lsmul ℝ ℝ, μ] g) x‖ₑ ≤ ∫⁻ t, Φ t * Ψ' (x - t) ∂μ := by
    intro x
    have h1 : ‖(φ ⋆[lsmul ℝ ℝ, μ] g) x‖ₑ ≤ ∫⁻ t, ‖φ t • g (x - t)‖ₑ ∂μ := by
      rw [convolution_def]
      simpa using enorm_integral_le_lintegral_enorm (fun t => (lsmul ℝ ℝ (φ t)) (g (x - t)))
    refine h1.trans (le_of_eq ?_)
    have hmp := (Measure.measurePreserving_sub_left μ x)
    have hae : (fun t => ‖g (x - t)‖ₑ) =ᵐ[μ] fun t => Ψ' (x - t) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hΨΨ'
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [enorm_smul, Real.enorm_eq_ofReal (hφ0 t), ht]
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
      (hφm.aestronglyMeasurable.convolution (lsmul ℝ ℝ) hg),
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg, eLpNorm', eLpNorm']
  have htr : (2:ℝ≥0∞).toReal = (2:ℝ) := by norm_num
  rw [htr]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc ∫⁻ x, ‖(φ ⋆[lsmul ℝ ℝ, μ] g) x‖ₑ ^ (2:ℝ) ∂μ
      ≤ ∫⁻ x, (∫⁻ t, Φ t * Ψ' (x - t) ∂μ) ^ (2:ℝ) ∂μ :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) (by norm_num)
    _ ≤ ∫⁻ x, Ψ' x ^ (2:ℝ) ∂μ := lintegral_lconv_rpow_two_le hΦm hΨ'm hΦ1
    _ = ∫⁻ x, ‖g x‖ₑ ^ (2:ℝ) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hΨΨ'] with x hx
        rw [hx]

end Bridge

/-! ## 3.  Mollification of continuous compactly supported functions -/

section Bump

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

/-- Mollification converges **uniformly** for a uniformly continuous function.  This is exactly
what `ContDiffBump.dist_normed_convolution_le` gives once one notices that the bound it
produces does not depend on the base point. -/
theorem unif_bump_conv {g : G → E'} (hg : UniformContinuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : G), φ.rOut ≤ δ →
      ∀ x, dist ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x) (g x) ≤ ε := by
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp hg ε hε
  refine ⟨δ, hδ, fun φ hφ x => ?_⟩
  refine ContDiffBump.dist_normed_convolution_le hg.continuous.aestronglyMeasurable ?_
  intro y hy
  rw [mem_ball] at hy
  exact (hδg (lt_of_lt_of_le hy hφ)).le

omit [CompleteSpace E'] in
theorem supp_bump_conv_subset {h : G → E'} {R : ℝ} (hR : tsupport h ⊆ closedBall 0 R)
    (φ : ContDiffBump (0 : G)) (hφ : φ.rOut ≤ 1) :
    support (φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) ⊆ closedBall (0:G) (R + 1) := by
  refine (support_convolution_subset _).trans ?_
  rw [φ.support_normed_eq]
  rintro y ⟨a, ha, b, hb, rfl⟩
  have h1 : ‖a‖ < φ.rOut := by simpa [mem_ball, dist_zero_right] using ha
  have h2 : ‖b‖ ≤ R := by
    simpa [mem_closedBall, dist_zero_right] using hR (subset_tsupport _ hb)
  simp only [mem_closedBall, dist_zero_right]
  calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
    _ ≤ 1 + R := add_le_add (h1.le.trans hφ) h2
    _ = R + 1 := add_comm _ _

/-- `L²` estimate for the mollification of a continuous compactly supported function. -/
theorem eLpNorm_bump_conv_sub_le {h : G → E'} (hcont : Continuous h) (hcs : HasCompactSupport h)
    {R : ℝ} (hR : tsupport h ⊆ closedBall 0 R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ φ : ContDiffBump (0 : G), φ.rOut ≤ δ →
      eLpNorm ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) 2 μ
        ≤ ENNReal.ofReal ε * μ (closedBall (0:G) (R + 1)) ^ (1 / (2:ℝ≥0∞).toReal) := by
  have hunif : UniformContinuous h := hcs.uniformContinuous_of_continuous hcont
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun φ hφ => ?_⟩
  have hφ1 : φ.rOut ≤ 1 := hφ.trans (min_le_right _ _)
  have hφδ : φ.rOut ≤ δ := hφ.trans (min_le_left _ _)
  have hdist : ∀ x, dist ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) x) (h x) ≤ ε := by
    intro x
    refine ContDiffBump.dist_normed_convolution_le hcont.aestronglyMeasurable ?_
    intro y hy
    rw [mem_ball] at hy
    exact (hδg (lt_of_lt_of_le hy hφδ)).le
  refine eLpNorm_sub_le_of_dist_bdd μ (by norm_num) measurableSet_closedBall.nullMeasurableSet hε.le
    (((φ.continuous_normed).aestronglyMeasurable.convolution (lsmul ℝ ℝ)
      hcont.aestronglyMeasurable).sub hcont.aestronglyMeasurable) hdist
    (supp_bump_conv_subset hR φ hφ1) ?_
  exact (subset_tsupport _).trans (hR.trans (closedBall_subset_closedBall (by linarith)))

end Bump

/-! ## 4.  The theorem: mollifications converge in `L²` -/

section Main

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

theorem tendsto_eLpNorm_bump_convolution_sub
    {ι : Type*} {φ : ι → ContDiffBump (0 : G)} {l : Filter ι}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {g : G → E'} (hg : MemLp g 2 μ) :
    Tendsto (fun i => eLpNorm (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) - g) 2 μ) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_top_or_lt_top ε with rfl | hεtop
  · exact Eventually.of_forall fun _ => le_top
  -- split `ε` into three
  set η : ℝ≥0∞ := ε / 3 with hηdef
  have hη0 : 0 < η := ENNReal.div_pos hε.ne' (by norm_num)
  have hηtop : η ≠ ∞ := (ENNReal.div_lt_top hεtop.ne (by norm_num)).ne
  have hsum : η + η + η = ε := by
    have h : (3:ℝ≥0∞) * (ε / 3) = ε := ENNReal.mul_div_cancel' (by simp) (by simp)
    calc η + η + η = 3 * (ε / 3) := by rw [hηdef]; ring
      _ = ε := h
  set e : ℝ := η.toReal with hedef
  have he0 : 0 < e := ENNReal.toReal_pos hη0.ne' hηtop
  have hee : ENNReal.ofReal e = η := ENNReal.ofReal_toReal hηtop
  -- density of `C_c^∞` in `L²`
  obtain ⟨h, hhcs, hhsmooth, hhbound⟩ :=
    hg.exist_eLpNorm_sub_le (p := 2) (by norm_num) (by norm_num) he0
  have hhcont : Continuous h := hhsmooth.continuous
  have hhmem : MemLp h 2 μ := hhcont.memLp_of_hasCompactSupport hhcs
  have hghmem : MemLp (g - h) 2 μ := hg.sub hhmem
  have hgloc : LocallyIntegrable g μ := hg.locallyIntegrable (by norm_num)
  have hhloc : LocallyIntegrable h μ := hhmem.locallyIntegrable (by norm_num)
  have hghloc : LocallyIntegrable (g - h) μ := hghmem.locallyIntegrable (by norm_num)
  have hghbound : eLpNorm (g - h) 2 μ ≤ η := hee ▸ hhbound
  -- a radius containing the support of `h`
  obtain ⟨R, hR⟩ := hhcs.isCompact.isBounded.subset_closedBall (0 : G)
  -- pick the real `c` for step (ii)
  set M : ℝ≥0∞ := μ (closedBall (0:G) (R + 1)) ^ (1 / (2:ℝ≥0∞).toReal) with hMdef
  have hMtop : M ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  set M' : ℝ≥0∞ := M + 1 with hM'def
  have hM'0 : M' ≠ 0 := by simp [hM'def]
  have hM'top : M' ≠ ∞ := by simp [hM'def, hMtop]
  have hdivtop : η / M' ≠ ∞ := ENNReal.div_ne_top hηtop hM'0
  have hdiv0 : 0 < η / M' := ENNReal.div_pos hη0.ne' hM'top
  set c : ℝ := (η / M').toReal with hcdef
  have hc0 : 0 < c := ENNReal.toReal_pos hdiv0.ne' hdivtop
  have hcofReal : ENNReal.ofReal c = η / M' := ENNReal.ofReal_toReal hdivtop
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := eLpNorm_bump_conv_sub_le (μ := μ) hhcont hhcs hR hc0
  filter_upwards [hφ.eventually (Iio_mem_nhds hδ0)] with i hi
  have hiδ : (φ i).rOut ≤ δ := le_of_lt hi
  -- convolution exists everywhere against a locally integrable function
  have hex : ∀ f : G → E', LocallyIntegrable f μ →
      ConvolutionExists ((φ i).normed μ) f (lsmul ℝ ℝ) μ := fun f hf =>
    ((φ i).hasCompactSupport_normed).convolutionExists_left _ (φ i).continuous_normed hf
  -- the three-term decomposition
  have hdecomp : ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) - g
      = ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h))
        + ((((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) + (h - g)) := by
    funext x
    have hd := (hex _ hghloc x).distrib_add (hex _ hhloc x)
    have hgh' : (g - h) + h = g := by funext y; simp
    rw [hgh'] at hd
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [hd]
    abel
  -- continuity (hence measurability) of the mollified pieces
  have hcA : Continuous ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h)) :=
    (((φ i).hasCompactSupport_normed).contDiff_convolution_left (n := 0) _
      (φ i).contDiff_normed hghloc).continuous
  have hcB : Continuous ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) :=
    (((φ i).hasCompactSupport_normed).contDiff_convolution_left (n := 0) _
      (φ i).contDiff_normed hhloc).continuous
  have hmA : AEStronglyMeasurable ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h)) μ :=
    hcA.aestronglyMeasurable
  have hmB : AEStronglyMeasurable (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) μ :=
    hcB.aestronglyMeasurable.sub hhcont.aestronglyMeasurable
  have hmC : AEStronglyMeasurable (h - g) μ :=
    hhcont.aestronglyMeasurable.sub hg.aestronglyMeasurable
  -- the three estimates
  have hA : eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h)) 2 μ ≤ η := by
    refine le_trans ?_ hghbound
    exact eLpNorm_convolution_two_le (φ i).continuous_normed.measurable
      (φ i).nonneg_normed (φ i).integrable_normed ((φ i).integral_normed)
      hghmem.aestronglyMeasurable
  have hB : eLpNorm (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) 2 μ ≤ η := by
    refine (hδ (φ i) hiδ).trans ?_
    rw [hcofReal]
    calc η / M' * M ≤ η / M' * M' := by gcongr; exact le_self_add
      _ = η := ENNReal.div_mul_cancel hM'0 hM'top
  have hC : eLpNorm (h - g) 2 μ ≤ η := by
    rw [eLpNorm_sub_comm]; exact hghbound
  calc eLpNorm (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) - g) 2 μ
      = eLpNorm (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h))
          + ((((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) + (h - g))) 2 μ := by rw [hdecomp]
    _ ≤ eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h)) 2 μ
          + eLpNorm ((((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) + (h - g)) 2 μ :=
        eLpNorm_add_le (by norm_num)
    _ ≤ eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h)) 2 μ
          + (eLpNorm (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) 2 μ + eLpNorm (h - g) 2 μ) := by
        gcongr
        exact eLpNorm_add_le (by norm_num)
    _ ≤ η + (η + η) := by gcongr
    _ = ε := by rw [← hsum]; ring

end Main

/-! ## 5.  The concrete `ε → 0` family (answering "which filter?") -/

section Family

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

/-- The standard family of bumps of outer radius `ε`, indexed by `ε ∈ Ioi 0`. -/
noncomputable def stdBump (ε : Ioi (0:ℝ)) : ContDiffBump (0 : G) :=
  ⟨(ε:ℝ) / 2, (ε:ℝ), half_pos ε.2, half_lt_self ε.2⟩

set_option linter.unusedSectionVars false in
theorem stdBump_rOut (ε : Ioi (0:ℝ)) : (stdBump (G := G) ε).rOut = (ε : ℝ) := rfl

set_option linter.unusedSectionVars false in
/-- With `l = comap (↑) (𝓝[>] 0)` on `Ioi 0` the outer radii tend to `0`. -/
theorem tendsto_stdBump_rOut :
    Tendsto (fun ε : Ioi (0:ℝ) => (stdBump (G := G) ε).rOut)
      (Filter.comap (Subtype.val) (𝓝[>] (0:ℝ))) (𝓝 0) :=
  (tendsto_comap.mono_right nhdsWithin_le_nhds)

/-- Mollification with the concrete family converges in `L²`. -/
theorem tendsto_eLpNorm_stdBump {g : G → E'} (hg : MemLp g 2 μ) :
    Tendsto (fun ε : Ioi (0:ℝ) =>
        eLpNorm (((stdBump ε).normed μ ⋆[lsmul ℝ ℝ, μ] g) - g) 2 μ)
      (Filter.comap (Subtype.val) (𝓝[>] (0:ℝ))) (𝓝 0) :=
  tendsto_eLpNorm_bump_convolution_sub tendsto_stdBump_rOut hg

end Family

end SteklovLean.Mollify

section AxiomCheck
/-- info: 'SteklovLean.Mollify.lintegral_lconv_rpow_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Mollify.lintegral_lconv_rpow_two_le
/-- info: 'SteklovLean.Mollify.eLpNorm_convolution_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Mollify.eLpNorm_convolution_two_le
/-- info: 'SteklovLean.Mollify.eLpNorm_bump_conv_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Mollify.eLpNorm_bump_conv_sub_le
/-- info: 'SteklovLean.Mollify.tendsto_eLpNorm_bump_convolution_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Mollify.tendsto_eLpNorm_bump_convolution_sub
/-- info: 'SteklovLean.Mollify.tendsto_eLpNorm_stdBump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Mollify.tendsto_eLpNorm_stdBump
end AxiomCheck
