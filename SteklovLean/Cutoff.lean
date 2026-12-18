module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ContGrad

@[expose] public section

/-!
# The Sobolev carrier is stable under a cutoff

A partition-of-unity argument multiplies a Sobolev function by a smooth compactly supported cutoff
and then works chart by chart, so the carrier of `SteklovLean.SobolevW12` has to survive that
multiplication.  It does, and the only step with content is the second term of the product rule.

`∇(χf) = χ∇f + f∇χ`.  The first term is bounded by a constant times `∇f`, which is in the `j = 1`
space by assumption.  The second is bounded by a constant times `f` — but `f` is only known to lie
in the `j = 0` space, whose weight is `ρ^{2δ}`, while the `j = 1` space carries `ρ^{2δ+2}`.  On the
compact support of `∇χ` the two weights are comparable, because `ρ` is continuous and strictly
and so bounded above there; that comparison (`wt_add_two_le_on_compact`) is the lemma
that makes the cutoff legal, and it is exactly the shift the paper's norm convention builds in.
-/

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold

open SteklovLean SteklovLean.Pointwise SteklovLean.MS SteklovLean.ContGrad

noncomputable section

namespace SteklovLean.Cutoff

/-! ## 0. A weighted-`L²` transfer lemma, at the level of the densities -/

/-- If the two weighted integrands are comparable POINTWISE (which is all one gets when the
comparison of the weights holds only on the support of `g`), membership in the weighted `L²`
transfers.  No measurability of the support set is needed. -/
theorem memLp_two_withDensity_of_pointwise {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {g : α → ℝ} (hg : Measurable g) {w₁ w₂ : α → ℝ≥0∞}
    (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hpt : ∀ x, ‖g x‖ₑ ^ (2:ℝ) * w₁ x ≤ C * (‖g x‖ₑ ^ (2:ℝ) * w₂ x))
    (h2 : MemLp g 2 (ν.withDensity w₂)) :
    MemLp g 2 (ν.withDensity w₁) := by
  apply memLp_iff.mpr
  have key : (eLpNorm g 2 (ν.withDensity w₁)) ^ (2:ℝ)
      ≤ C * (eLpNorm g 2 (ν.withDensity w₂)) ^ (2:ℝ) := by
    rw [eLpNorm_two_sq ν hg hw₁, eLpNorm_two_sq ν hg hw₂, ← lintegral_const_mul' _ _ hC]
    exact lintegral_mono hpt
  have hfin : C * (eLpNorm g 2 (ν.withDensity w₂)) ^ (2:ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top hC (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h2.eLpNorm_ne_top).ne
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.top_rpow_of_pos (by norm_num)] at key
  exact hfin (top_le_iff.mp key)

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)

set_option linter.unusedSectionVars false in
/-- **The Leibniz bound for `|df|_g`.**  An inequality, not an identity: the honest Leibniz rule is
`mvfderiv_mul`, and this is what survives the triangle inequality after taking norms. -/
theorem dfNorm_mul_le {f g : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) :
    dfNorm I (fun y ↦ f y * g y) x ≤ |f x| * dfNorm I g x + |g x| * dfNorm I f x := by
  have hmul : (fun y ↦ f y * g y) = f * g := rfl
  show ‖mvfderiv I (fun y ↦ f y * g y) x‖ ≤ _
  rw [hmul, mvfderiv_mul hf hg]
  refine le_trans (norm_add_le (f x • mvfderiv I g x) (g x • mvfderiv I f x)) ?_
  rw [dual_norm_smul I x (f x) (mvfderiv I g x), dual_norm_smul I x (g x) (mvfderiv I f x)]
  exact le_rfl

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
set_option linter.unusedSectionVars false in
/-- **On a compact set the `2δ + 2` slot is dominated by the `2δ` slot.**  Only this direction is
proved, and only it is needed: it is what lets a cutoff move mass from the `j = 0` term of the norm
into the `j = 1` term.  The comparison runs on an UPPER bound for `ρ` — `ρ^{2δ+2} = ρ^{2δ}·ρ²`, and
`ρ` is bounded above on a compact because it is continuous.  (The reverse also holds there, `ρ`
being bounded below by a positive constant, but nothing uses it.) -/
theorem wt_add_two_le_on_compact (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x)
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K,
      wt rho (2 * δ + 2) z ≤ ENNReal.ofReal C * wt rho (2 * δ) z := by
  obtain ⟨Mx, hMx⟩ := hK.exists_bound_of_continuousOn hrhoc.continuousOn
  have hMp0 : (0:ℝ) ≤ |Mx| := abs_nonneg _
  have hMpow : (0:ℝ) ≤ |Mx| ^ (2:ℝ) := Real.rpow_nonneg hMp0 _
  refine ⟨|Mx| ^ (2:ℝ) + 1, by linarith, fun z hz ↦ ?_⟩
  have hz0 : 0 < rho z := hrhop z
  have hzM : rho z ≤ |Mx| :=
    le_trans (le_abs_self _) (le_trans (by simpa using hMx z hz) (le_abs_self _))
  have hmz : rho z ^ (2:ℝ) ≤ |Mx| ^ (2:ℝ) := Real.rpow_le_rpow hz0.le hzM (by norm_num)
  have hsplit : rho z ^ (2 * δ + 2) = rho z ^ (2 * δ) * rho z ^ (2:ℝ) := by
    rw [show (2 * δ + 2 : ℝ) = 2 * δ + (2:ℝ) by ring, Real.rpow_add hz0]
  have key : rho z ^ (2 * δ + 2) ≤ (|Mx| ^ (2:ℝ) + 1) * rho z ^ (2 * δ) := by
    rw [hsplit, mul_comm (rho z ^ (2 * δ))]
    refine mul_le_mul_of_nonneg_right (le_trans hmz (by linarith))
      (Real.rpow_pos_of_pos hz0 _).le
  rw [wt_eq_ofReal_rpow hz0, wt_eq_ofReal_rpow hz0,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
set_option linter.unusedSectionVars false in
/-- On a compact set the j = 2 weight slot is dominated by the j = 0 slot. This is the exact density comparison needed for second-order cutoff estimates: rho^(2 delta + 4) equals rho^(2 delta) times rho^4. -/
theorem wt_add_four_le_on_compact (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x)
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K,
      wt rho (2 * δ + 4) z ≤ ENNReal.ofReal C * wt rho (2 * δ) z := by
  obtain ⟨Mx, hMx⟩ := hK.exists_bound_of_continuousOn hrhoc.continuousOn
  have hMp0 : (0 : ℝ) ≤ |Mx| := abs_nonneg _
  have hMpow : (0 : ℝ) ≤ |Mx| ^ (4 : ℝ) := Real.rpow_nonneg hMp0 _
  refine ⟨|Mx| ^ (4 : ℝ) + 1, by linarith, fun z hz ↦ ?_⟩
  have hz0 : 0 < rho z := hrhop z
  have hzM : rho z ≤ |Mx| :=
    le_trans (le_abs_self _) (le_trans (by simpa using hMx z hz) (le_abs_self _))
  have hmz : rho z ^ (4 : ℝ) ≤ |Mx| ^ (4 : ℝ) :=
    Real.rpow_le_rpow hz0.le hzM (by norm_num)
  have hsplit : rho z ^ (2 * δ + 4) = rho z ^ (2 * δ) * rho z ^ (4 : ℝ) := by
    rw [show (2 * δ + 4 : ℝ) = 2 * δ + (4 : ℝ) by ring, Real.rpow_add hz0]
  have key : rho z ^ (2 * δ + 4) ≤ (|Mx| ^ (4 : ℝ) + 1) * rho z ^ (2 * δ) := by
    rw [hsplit, mul_comm (rho z ^ (2 * δ))]
    refine mul_le_mul_of_nonneg_right (le_trans hmz (by linarith))
      (Real.rpow_pos_of_pos hz0 _).le
  rw [wt_eq_ofReal_rpow hz0, wt_eq_ofReal_rpow hz0,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

set_option linter.unusedSectionVars false in
/-- A compactly supported measurable function in the `mu0` slot moves into the `mu1` slot after
multiplication by a continuous cutoff.  The proof uses only the already proved compact density
comparison; it does not assert a global inclusion `W^{0,2}_δ ⊆ W^{0,2}_{δ+1}`. -/
theorem memLp_mul_compact_mu0_to_mu1 {chi f : M → ℝ} (hfmeas : Measurable f)
    (hf : MemLp f 2 (mu0 I μ b rho δ)) (hchi : Continuous chi)
    (hchic : HasCompactSupport chi) (hrhoc : Continuous rho)
    (hrhop : ∀ x, 0 < rho x) :
    MemLp (fun x ↦ chi x * f x) 2 (mu1 I μ b rho δ) := by
  obtain ⟨Cchi, hCchi⟩ := hchic.exists_bound_of_continuous hchi
  have hsource : MemLp (fun x ↦ chi x * f x) 2 (mu0 I μ b rho δ) := by
    refine MemLp.of_le (hf.const_mul Cchi)
      (hchi.measurable.mul hfmeas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have h1 : |chi x| ≤ Cchi := by
      simpa [Real.norm_eq_abs] using hCchi x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h1.trans (le_abs_self _)) (abs_nonneg _)
  obtain ⟨C, hC0, hCw⟩ := wt_add_two_le_on_compact (M := M) rho δ
    hrhoc hrhop hchic
  refine memLp_two_withDensity_of_pointwise _ (hchi.measurable.mul hfmeas)
    (measurable_wt hrhoc.measurable _) (measurable_wt hrhoc.measurable _)
    (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top (fun x ↦ ?_) hsource
  by_cases hx : x ∈ tsupport chi
  · calc
      ‖chi x * f x‖ₑ ^ (2 : ℝ) * wt rho (2 * δ + 2) x ≤
          ‖chi x * f x‖ₑ ^ (2 : ℝ) * (ENNReal.ofReal C * wt rho (2 * δ) x) := by
            gcongr
            exact hCw x hx
      _ = ENNReal.ofReal C *
          (‖chi x * f x‖ₑ ^ (2 : ℝ) * wt rho (2 * δ) x) := by
            rw [mul_left_comm]
  · have hzero : chi x = 0 := image_eq_zero_of_notMem_tsupport hx
    change ‖chi x * f x‖ₑ ^ (2 : ℝ) * wt rho (2 * δ + 2) x ≤
      ENNReal.ofReal C * (‖chi x * f x‖ₑ ^ (2 : ℝ) * wt rho (2 * δ) x)
    rw [hzero, zero_mul, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
    exact zero_le

set_option linter.unusedSectionVars false in
/-- A compactly supported measurable function in the `mu0` slot moves into the `mu2` slot after
multiplication by a continuous cutoff.  This is the two-step density shift supplied directly by
`wt_add_four_le_on_compact`; it is not a global inclusion between weighted spaces. -/
theorem memLp_mul_compact_mu0_to_mu2 {chi f : M → ℝ} (hfmeas : Measurable f)
    (hf : MemLp f 2 (mu0 I μ b rho δ)) (hchi : Continuous chi)
    (hchic : HasCompactSupport chi) (hrhoc : Continuous rho)
    (hrhop : ∀ x, 0 < rho x) :
    MemLp (fun x ↦ chi x * f x) 2 (mu2 I μ b rho δ) := by
  obtain ⟨Cchi, hCchi⟩ := hchic.exists_bound_of_continuous hchi
  have hsource : MemLp (fun x ↦ chi x * f x) 2 (mu0 I μ b rho δ) := by
    refine MemLp.of_le (hf.const_mul Cchi)
      (hchi.measurable.mul hfmeas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have h1 : |chi x| ≤ Cchi := by
      simpa [Real.norm_eq_abs] using hCchi x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h1.trans (le_abs_self _)) (abs_nonneg _)
  obtain ⟨C, hC0, hCw⟩ := wt_add_four_le_on_compact (M := M) rho δ
    hrhoc hrhop hchic
  refine memLp_two_withDensity_of_pointwise _ (hchi.measurable.mul hfmeas)
    (measurable_wt hrhoc.measurable _) (measurable_wt hrhoc.measurable _)
    (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top (fun x ↦ ?_) hsource
  by_cases hx : x ∈ tsupport chi
  · calc
      ‖chi x * f x‖ₑ ^ (2 : ℝ) * wt rho (2 * δ + 4) x ≤
          ‖chi x * f x‖ₑ ^ (2 : ℝ) * (ENNReal.ofReal C * wt rho (2 * δ) x) := by
            gcongr
            exact hCw x hx
      _ = ENNReal.ofReal C *
          (‖chi x * f x‖ₑ ^ (2 : ℝ) * wt rho (2 * δ) x) := by
            rw [mul_left_comm]
  · have hzero : chi x = 0 := image_eq_zero_of_notMem_tsupport hx
    change ‖chi x * f x‖ₑ ^ (2 : ℝ) * wt rho (2 * δ + 4) x ≤
      ENNReal.ofReal C * (‖chi x * f x‖ₑ ^ (2 : ℝ) * wt rho (2 * δ) x)
    rw [hzero, zero_mul, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
    exact zero_le

set_option linter.unusedSectionVars false in
/-- A compactly supported measurable function in the `mu1` slot moves into the `mu2` slot after
multiplication by a continuous cutoff.  The comparison is applied at the shifted parameter
`δ + 1`, so the theorem exposes the exact compact-support premise needed for this transfer. -/
theorem memLp_mul_compact_mu1_to_mu2 {chi f : M → ℝ} (hfmeas : Measurable f)
    (hf : MemLp f 2 (mu1 I μ b rho δ)) (hchi : Continuous chi)
    (hchic : HasCompactSupport chi) (hrhoc : Continuous rho)
    (hrhop : ∀ x, 0 < rho x) :
    MemLp (fun x ↦ chi x * f x) 2 (mu2 I μ b rho δ) := by
  obtain ⟨Cchi, hCchi⟩ := hchic.exists_bound_of_continuous hchi
  have hsource : MemLp (fun x ↦ chi x * f x) 2 (mu1 I μ b rho δ) := by
    refine MemLp.of_le (hf.const_mul Cchi)
      (hchi.measurable.mul hfmeas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have h1 : |chi x| ≤ Cchi := by
      simpa [Real.norm_eq_abs] using hCchi x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h1.trans (le_abs_self _)) (abs_nonneg _)
  obtain ⟨C, hC0, hCw⟩ := wt_add_two_le_on_compact (M := M) rho (δ + 1)
    hrhoc hrhop hchic
  have hCw' : ∀ z ∈ tsupport chi,
      wt rho (2 * δ + 4) z ≤ ENNReal.ofReal C * wt rho (2 * δ + 2) z := by
    intro z hz
    rw [show (2 * δ + 4 : ℝ) = 2 * (δ + 1) + 2 by ring,
      show (2 * δ + 2 : ℝ) = 2 * (δ + 1) by ring]
    exact hCw z hz
  refine memLp_two_withDensity_of_pointwise _ (hchi.measurable.mul hfmeas)
    (measurable_wt hrhoc.measurable _) (measurable_wt hrhoc.measurable _)
    (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top (fun x ↦ ?_) hsource
  by_cases hx : x ∈ tsupport chi
  · calc
      ‖chi x * f x‖ₑ ^ (2 : ℝ) * wt rho (2 * δ + 4) x ≤
          ‖chi x * f x‖ₑ ^ (2 : ℝ) * (ENNReal.ofReal C * wt rho (2 * δ + 2) x) := by
            gcongr
            exact hCw' x hx
      _ = ENNReal.ofReal C *
          (‖chi x * f x‖ₑ ^ (2 : ℝ) * wt rho (2 * δ + 2) x) := by
            rw [mul_left_comm]
  · have hzero : chi x = 0 := image_eq_zero_of_notMem_tsupport hx
    change ‖chi x * f x‖ₑ ^ (2 : ℝ) * wt rho (2 * δ + 4) x ≤
      ENNReal.ofReal C * (‖chi x * f x‖ₑ ^ (2 : ℝ) * wt rho (2 * δ + 2) x)
    rw [hzero, zero_mul, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
    exact zero_le

set_option linter.unusedSectionVars false in
/-- **The carrier is stable under multiplication by a `C¹` compactly supported cutoff.** -/
theorem mem_C1d_mul {chi f : M → ℝ} (hchi : ContMDiff I 𝓘(ℝ, ℝ) 1 chi)
    (hchic : HasCompactSupport chi) (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x)
    (hf : f ∈ C1d I μ b rho δ) :
    (fun x ↦ chi x * f x) ∈ C1d I μ b rho δ := by
  obtain ⟨hfg, hf0, hf1⟩ := hf
  -- the pieces of `chi`
  have hchiG : HasContGrad I chi := hasContGrad_of_contMDiff I hchi
  have hchiC : Continuous chi := hchi.continuous
  have hfC : Continuous f := hfg.1.continuous
  have hdfchiC : Continuous (dfNorm I chi) := continuous_dfNorm_of_contMDiff I hchi
  have hdffC : Continuous (dfNorm I f) := hfg.continuous_dfNorm I
  obtain ⟨Cchi, hCchi⟩ := hchic.exists_bound_of_continuous hchiC
  obtain ⟨Cg, hCg⟩ := (hasCompactSupport_dfNorm I hchic).exists_bound_of_continuous hdfchiC
  -- (a) the product rule for the carrier
  have hgrad : HasContGrad I (fun x ↦ chi x * f x) := HasContGrad.mul I hchiG hfg
  refine ⟨hgrad, ?_, ?_⟩
  · -- (b) the `L²_δ` term
    show MemLp (fun x ↦ chi x * f x) 2 (mu0 I μ b rho δ)
    refine MemLp.of_le (hf0.const_mul Cchi) ((hchiC.mul hfC).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have h1 : |chi x| ≤ Cchi := by simpa [Real.norm_eq_abs] using hCchi x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h1.trans (le_abs_self _)) (abs_nonneg _)
  · -- (c) the gradient term
    show MemLp (dfNorm I (fun x ↦ chi x * f x)) 2 (mu1 I μ b rho δ)
    -- the two majorants
    have hP : MemLp (fun x ↦ |chi x| * dfNorm I f x) 2 (mu1 I μ b rho δ) := by
      refine MemLp.of_le (hf1.const_mul Cchi) ((hchiC.abs.mul hdffC).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      have h1 : |chi x| ≤ Cchi := by simpa [Real.norm_eq_abs] using hCchi x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
        abs_of_nonneg (dfNorm_nonneg I f x)]
      exact mul_le_mul_of_nonneg_right (h1.trans (le_abs_self _)) (dfNorm_nonneg I f x)
    have hQmeas : Continuous (fun x ↦ |f x| * dfNorm I chi x) := hfC.abs.mul hdfchiC
    have hQ0 : MemLp (fun x ↦ |f x| * dfNorm I chi x) 2 (mu0 I μ b rho δ) := by
      refine MemLp.of_le (hf0.const_mul Cg) (hQmeas.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      have h1 : dfNorm I chi x ≤ Cg := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (dfNorm_nonneg I chi x)] using hCg x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
        abs_of_nonneg (dfNorm_nonneg I chi x), mul_comm |Cg|]
      exact mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (abs_nonneg _)
    -- the weight comparison on the compact support of `dχ`
    obtain ⟨C, hC0, hCw⟩ := wt_add_two_le_on_compact (M := M) rho δ hrhoc hrhop
      (hasCompactSupport_dfNorm I hchic)
    have hQ : MemLp (fun x ↦ |f x| * dfNorm I chi x) 2 (mu1 I μ b rho δ) := by
      refine memLp_two_withDensity_of_pointwise _ hQmeas.measurable
        (measurable_wt hrhoc.measurable _) (measurable_wt hrhoc.measurable _)
        (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top (fun x ↦ ?_) hQ0
      by_cases hx : x ∈ tsupport (dfNorm I chi)
      · calc ‖|f x| * dfNorm I chi x‖ₑ ^ (2:ℝ) * wt rho (2 * δ + 2) x
            ≤ ‖|f x| * dfNorm I chi x‖ₑ ^ (2:ℝ) * (ENNReal.ofReal C * wt rho (2 * δ) x) := by
              gcongr
              exact hCw x hx
          _ = ENNReal.ofReal C * (‖|f x| * dfNorm I chi x‖ₑ ^ (2:ℝ) * wt rho (2 * δ) x) := by
              rw [mul_left_comm]
      · have hz : dfNorm I chi x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hz, mul_zero, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
        exact zero_le
    -- and the pointwise product rule
    refine MemLp.of_le (hP.add hQ) ((hgrad.continuous_dfNorm I).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (dfNorm_nonneg I _ x)]
    refine le_trans (dfNorm_mul_le I (hchiG.1 x) (hfg.1 x)) ?_
    rw [Pi.add_apply, Real.norm_eq_abs]
    refine le_abs_self _ |>.trans_eq' ?_
    ring

end Manifold

end SteklovLean.Cutoff

section AxiomCheck
/-- info: 'SteklovLean.Cutoff.memLp_two_withDensity_of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Cutoff.memLp_two_withDensity_of_pointwise
/-- info: 'SteklovLean.Cutoff.dfNorm_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Cutoff.dfNorm_mul_le
/-- info: 'SteklovLean.Cutoff.wt_add_two_le_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Cutoff.wt_add_two_le_on_compact
/-- info: 'SteklovLean.Cutoff.wt_add_four_le_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Cutoff.wt_add_four_le_on_compact
/-- info: 'SteklovLean.Cutoff.memLp_mul_compact_mu0_to_mu1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Cutoff.memLp_mul_compact_mu0_to_mu1
/-- info: 'SteklovLean.Cutoff.memLp_mul_compact_mu0_to_mu2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Cutoff.memLp_mul_compact_mu0_to_mu2
/-- info: 'SteklovLean.Cutoff.memLp_mul_compact_mu1_to_mu2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Cutoff.memLp_mul_compact_mu1_to_mu2
/-- info: 'SteklovLean.Cutoff.mem_C1d_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Cutoff.mem_C1d_mul
#check @SteklovLean.Cutoff.wt_add_two_le_on_compact
#check @SteklovLean.Cutoff.mem_C1d_mul
end AxiomCheck
