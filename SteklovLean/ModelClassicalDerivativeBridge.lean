module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ModelSobolevEmbedding

@[expose] public section

/-!
# The classical-derivative bridge, for the constant-coefficient model

`SteklovLean.ModelLocalizedBootstrap` delivers, on the whole-space Bessel-potential model scale,
bounded continuous *representatives of the distributional derivatives* `∂_{m} f`, `∂_{m} ∂_{m} f` of a
localized weak solution.  The forward projection
`SteklovLean.CatenoidWeakHarmonicModeCompleteness.isSeparatedHarmonic_toAngularField`, however,
consumes *classical* joint differentiability: `HasDerivAt`/`HasLineDerivAt`-style pointwise relations
tying the representative of `∂_{m} f` to the honest classical derivative of the representative of `f`.

This file closes that gap — piece (a) of the rows-5/6 shared residual, the **classical-derivative
bridge** — on the same model scale (`TemperedDistribution.MemSobolev`, a finite-dimensional real
inner-product space `E`).

* `memSobolev_lineDeriv_hasClassicalLineDeriv` — **first order**: for `f` with `MemSobolev s 2 f`,
  `d/2 < s` and `d/2 < s - 1`, the representatives `g`, `g₁` of `f`, `∂_{m} f` satisfy
  `HasLineDerivAt ℝ g (g₁ x) x m` at every `x` — the continuous representative of the distributional
  derivative is the classical line derivative of the representative of `f`.
* `memSobolev_secondLineDeriv_hasClassicalLineDeriv` — **second order** (`d/2 < s - 1`, `d/2 < s - 2`):
  `g, g₁, g₂` form a classical `C²`-jet along `m` (`HasLineDerivAt` at both orders).
* `rep_of_fourier_eq`, `rep_unique` — the explicit inverse-Fourier representative and its uniqueness.
* `exists_fourierRep` — the weighted-`L¹` Fourier representative used to differentiate under the
  integral sign.
* `hasClassicalLineDeriv_of_schwartz` — non-vacuity: every Schwartz distribution meets the premises.

**Method.**  The Sobolev-embedding representative is the inverse-Fourier integral `g = 𝓕⁻ v` of the
`L¹` function `v = 𝓕 f`.  Because `ξ ↦ ‖ξ‖‖v ξ‖` is integrable (this is exactly where the one-order
margin `d/2 < s - 1` is spent), `g` is classically (Fréchet, hence line-) differentiable
(`Real.hasFDerivAt_fourier`), and its derivative in direction `m` is, on the Fourier side, the inverse
transform of `2πi⟪·,m⟫ v` — which by `TemperedDistribution.fourier_lineDerivOp_eq` is precisely the
representative of `∂_{m} f`.  Nothing is faked: every statement is a genuine implication over all such
`f`, with non-vacuity witnessed by `hasClassicalLineDeriv_of_schwartz`.

**LIMITATION (stated before the results).**  This is the *whole-space, constant-coefficient* model,
exactly as `SteklovLean.Elliptic` / `SteklovLean.ModelSobolevEmbedding` / `ModelLocalizedBootstrap`.
It is NOT the weighted `W²·²_δ` scale (the catenoid end uses `e^{(2δ+2)σ}`, `δ ∈ (−3,−2)`) and NOT
transported across the conformal cylinder chart onto `ℝ × S¹`: those two sub-pieces (b) and (c) remain
the surviving residual for rows 5/6, which therefore stay `reduction`.
-/

open TemperedDistribution FourierTransform MeasureTheory Real VectorFourier
open scoped Real SchwartzMap BoundedContinuousFunction LineDeriv Laplacian ContDiff

noncomputable section

namespace SteklovLean.ModelClassicalDerivativeBridge

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Fourier representative with a weighted-`L¹` gradient bound.**  A tempered distribution `f` in
the Sobolev space of order `s`, with `d/2 < s` (so `𝓕 f ∈ L¹`) and `d/2 < s - 1` (one order to spare)
has its Fourier transform represented by an `L¹` function `v` for which additionally
`ξ ↦ ‖ξ‖ * ‖v ξ‖` is integrable.  This is the ingredient that lets `𝓕⁻ v` be differentiated under
the integral sign. -/
theorem exists_fourierRep {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (hs1 : (Module.finrank ℝ E : ℝ) < 2 * (s - 1)) {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) :
    ∃ v : Lp F 1 (volume : Measure E), 𝓕 f = (v : 𝓢'(E, F)) ∧
      Integrable (fun ξ => ‖ξ‖ * ‖(v : E → F) ξ‖) := by
  obtain ⟨u, hu⟩ := memSobolev_iff_exists_smulLeftCLM_fourier.mp hf
  -- The weight `weight^{-s/2}` is in `L²` (`d < 2s`), giving `v := weight^{-s/2} • u ∈ L¹`.
  have hwcR : MemLp (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2)) 2 (volume : Measure E) := by
    have hm : AEStronglyMeasurable (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2)) volume := by
      have : (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2)).HasTemperateGrowth := by fun_prop
      exact this.1.continuous.aestronglyMeasurable
    change eLpNorm _ 2 volume < ⊤
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hm]
    suffices h : ∫⁻ a : E, ENNReal.ofReal ‖(1 + ‖a‖ ^ 2) ^ (-s)‖ < ⊤ from by
      norm_cast
      simp_rw [ofReal_norm] at h
      simp_rw [← enorm_pow]
      convert h
      rw [← Real.rpow_mul_natCast (by positivity)]
      simp
    apply ((integrable_rpow_neg_one_add_norm_sq hs).congr _).lintegral_lt_top
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_eq_self.mpr (by positivity)]
    congr
    ring
  have hwc : MemLp (fun x : E ↦ Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ)) 2 := hwcR.ofReal
  refine ⟨hwc.toLp _ • u, ?_, ?_⟩
  · rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq]
    · rw [← hu, smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop)]
      convert! (smulLeftCLM_const 1 (𝓕 f)).symm using 1
      · simp
      · congr
        ext x
        rw [Pi.mul_apply]
        norm_cast
        rw [← Real.rpow_add (by positivity)]
        ring_nf
        simp
    · fun_prop
  · -- Integrability of `ξ ↦ ‖ξ‖ * ‖v ξ‖`.
    -- `wpos := weight^{(1-s)/2}` is in `L²` (`d < 2(s-1)`), and `‖ξ‖·weight^{-s/2} ≤ wpos`.
    have hwpos : MemLp (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ ((1 - s) / 2)) 2 (volume : Measure E) := by
      have hm : AEStronglyMeasurable (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ ((1 - s) / 2)) volume := by
        have : (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ ((1 - s) / 2)).HasTemperateGrowth := by fun_prop
        exact this.1.continuous.aestronglyMeasurable
      change eLpNorm _ 2 volume < ⊤
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hm]
      suffices h : ∫⁻ a : E, ENNReal.ofReal ‖(1 + ‖a‖ ^ 2) ^ (1 - s)‖ < ⊤ from by
        norm_cast
        simp_rw [ofReal_norm] at h
        simp_rw [← enorm_pow]
        convert h
        rw [← Real.rpow_mul_natCast (by positivity)]
        simp
      have hint : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(2 * (s - 1)) / 2)) :=
        integrable_rpow_neg_one_add_norm_sq hs1
      apply (hint.congr _).lintegral_lt_top
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_eq_self.mpr (by positivity)]
      congr 1
      ring
    -- domination
    have huL2 : MemLp (fun x : E ↦ ‖(u : E → F) x‖) 2 (volume : Measure E) := by
      have := (Lp.memLp u).norm
      simpa using this
    have hprod : Integrable
        (fun ξ => (1 + ‖ξ‖ ^ 2) ^ ((1 - s) / 2) * ‖(u : E → F) ξ‖) (volume : Measure E) :=
      hwpos.integrable_mul huL2
    apply hprod.mono' ?_ ?_
    · -- measurability of `ξ ↦ ‖ξ‖ * ‖v ξ‖`
      exact (continuous_norm.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (hwc.toLp _ • u)).norm)
    · -- pointwise bound
      have hb : ∀ x : E, ‖x‖ * (1 + ‖x‖ ^ 2) ^ (-s / 2) ≤ (1 + ‖x‖ ^ 2) ^ ((1 - s) / 2) := by
        intro x
        have hnorm_le : ‖x‖ ≤ (1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
          have heq : ‖x‖ = (‖x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
            norm_num
          rw [heq]
          exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg x]) (by norm_num)
        calc ‖x‖ * (1 + ‖x‖ ^ 2) ^ (-s / 2)
            ≤ (1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
              mul_le_mul_of_nonneg_right hnorm_le (Real.rpow_nonneg (by positivity) _)
          _ = (1 + ‖x‖ ^ 2) ^ ((1 - s) / 2) := by
              rw [← Real.rpow_add (by positivity)]; ring_nf
      filter_upwards [Lp.coeFn_lpSMul (r := 1) (hwc.toLp _) u, hwc.coeFn_toLp] with x hg hg'
      have hvx : ‖((hwc.toLp _ • u : Lp F 1 (volume : Measure E)) : E → F) x‖
          = (1 + ‖x‖ ^ 2) ^ (-s / 2) * ‖(u : E → F) x‖ := by
        rw [hg, Pi.smul_apply', hg', norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hvx, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb (x := x)) (norm_nonneg _)

/-- **The continuous representative from an `L¹` Fourier transform.**  If `𝓕 f = v` for an `L¹`
function `v`, then `f` acts on every Schwartz test function as integration against the bounded
continuous inverse-Fourier integral `𝓕⁻ v`.  (This is the representative construction inside
`SteklovLean.ModelSobolevEmbedding.memSobolev_hasBoundedContinuousRepresentative`, made explicit in
`v`.) -/
theorem rep_of_fourier_eq {f : 𝓢'(E, F)} {v : Lp F 1 (volume : Measure E)}
    (hv : 𝓕 f = (v : 𝓢'(E, F))) (φ : 𝓢(E, ℂ)) :
    f φ = ∫ x, (φ : E → ℂ) x • (Real.Lp.fourierTransformInv v) x := by
  have hfeq : f = 𝓕⁻ ((v : 𝓢'(E, F))) := by rw [← hv, fourierInv_fourier_eq]
  rw [hfeq, fourierInv_apply, Lp.toTemperedDistribution_apply]
  simp only [SchwartzMap.fourierInv_coe]
  rw [SteklovLean.ModelSobolevEmbedding.integral_fourierInv_smul_integrable φ
    (MeasureTheory.L1.integrable_coeFn v)]
  simp only [Real.Lp.coe_fourierTransformInv]

/-- **The classical-derivative bridge (model, first order).**  Let `f` be a tempered distribution in
the Sobolev space of order `s`, with `d/2 < s` and `d/2 < s - 1`, and let `m` be a direction.  Then
`f` and its distributional derivative `∂_{m} f` have bounded continuous representatives `g`, `g₁`
(acting on Schwartz tests by integration), and — this is the content — those representatives satisfy
the *classical* pointwise relation: `g` is line-differentiable in the direction `m` at every point,
with `g₁` as its classical line derivative (`HasLineDerivAt ℝ g (g₁ x) x m`).  Equivalently, the
continuous representative of the distributional derivative `∂_{m} f` is the honest classical
derivative of the continuous representative of `f`.

The proof differentiates the inverse-Fourier-integral representative `g = 𝓕⁻ v` under the integral
sign (`Real.hasFDerivAt_fourier`, valid because `ξ ↦ ‖ξ‖‖v ξ‖` is integrable — this is where
`d/2 < s - 1` is used) and matches the resulting derivative, on the Fourier side, with the
representative of `∂_{m} f` produced by `TemperedDistribution.fourier_lineDerivOp_eq`.

LIMITATION: whole-space constant-coefficient model, not the weighted `W²·²_δ` scale nor the
conformal-cylinder chart transport that the catenoid end requires. -/
theorem memSobolev_lineDeriv_hasClassicalLineDeriv {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (hs1 : (Module.finrank ℝ E : ℝ) < 2 * (s - 1))
    {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) (m : E) :
    ∃ g g₁ : E →ᵇ F,
      (∀ φ : 𝓢(E, ℂ), f φ = ∫ x, (φ : E → ℂ) x • g x) ∧
      (∀ φ : 𝓢(E, ℂ), (∂_{m} f) φ = ∫ x, (φ : E → ℂ) x • g₁ x) ∧
      (∀ x, HasLineDerivAt ℝ (g : E → F) (g₁ x) x m) := by
  obtain ⟨v, hv, hgrad⟩ := exists_fourierRep hs hs1 hf
  set vfun : E → F := (v : E → F) with hvfun
  have hv_int : Integrable vfun := MeasureTheory.L1.integrable_coeFn v
  -- The `L¹` function representing `𝓕 (∂_{m} f)`.
  set v₁fun : E → F :=
    fun ξ => (2 * π * Complex.I) • (Complex.ofReal (inner ℝ ξ m) • vfun ξ) with hv₁fun
  have hmeas₁ : AEStronglyMeasurable v₁fun (volume : Measure E) := by
    refine AEStronglyMeasurable.const_smul ?_ (2 * π * Complex.I)
    refine AEStronglyMeasurable.smul ?_ (Lp.aestronglyMeasurable v)
    exact (Complex.continuous_ofReal.comp
      (by fun_prop : Continuous (fun ξ : E => inner ℝ ξ m))).aestronglyMeasurable
  have hint₁ : Integrable v₁fun := by
    apply (((hgrad.const_mul (2 * π * ‖m‖)).mono' hmeas₁ ?_) : Integrable v₁fun)
    filter_upwards with ξ
    rw [hv₁fun, norm_smul, norm_smul, Complex.norm_real]
    rw [show ‖(2 * π * Complex.I)‖ = 2 * π by
      rw [show (2 * π * Complex.I) = ((2 * π : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]]
    calc (2 * π) * (|inner ℝ ξ m| * ‖vfun ξ‖)
        ≤ (2 * π) * ((‖ξ‖ * ‖m‖) * ‖vfun ξ‖) := by
          gcongr
          exact abs_real_inner_le_norm ξ m
      _ = 2 * π * ‖m‖ * (‖ξ‖ * ‖vfun ξ‖) := by ring
  set v₁ : Lp F 1 (volume : Measure E) := (memLp_one_iff_integrable.mpr hint₁).toLp with hv₁
  have hv₁coe : (v₁ : E → F) =ᵐ[volume] v₁fun := (memLp_one_iff_integrable.mpr hint₁).coeFn_toLp
  -- `𝓕 (∂_{m} f) = v₁` as tempered distributions.
  have hg_m : (fun ξ : E => (Complex.ofReal (inner ℝ ξ m) : ℂ)).HasTemperateGrowth := by fun_prop
  have hv₁dist : 𝓕 (∂_{m} f) = (v₁ : 𝓢'(E, F)) := by
    rw [fourier_lineDerivOp_eq, hv]
    ext φ
    rw [smul_apply, smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    simp only [SchwartzMap.smulLeftCLM_apply_apply hg_m]
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hv₁coe] with x hx
    rw [hx, hv₁fun]
    simp only [smul_smul, smul_eq_mul]
    congr 1
    ring
  refine ⟨Real.Lp.fourierTransformInv v, Real.Lp.fourierTransformInv v₁, ?_, ?_, ?_⟩
  · exact rep_of_fourier_eq hv
  · exact rep_of_fourier_eq hv₁dist
  · -- The classical line-derivative relation.
    intro x
    have hgeq : (Real.Lp.fourierTransformInv v : E → F) = 𝓕⁻ vfun := by
      rw [Real.Lp.coe_fourierTransformInv]
    have hg₁eq : (Real.Lp.fourierTransformInv v₁ : E → F) x = 𝓕⁻ v₁fun x := by
      rw [Real.Lp.coe_fourierTransformInv]
      exact Real.fourierInv_congr_ae hv₁coe x
    -- differentiate `g = 𝓕⁻ vfun = (𝓕 vfun) ∘ neg`
    have hK_int : Integrable (fun ξ => fourierSMulRight (innerSL ℝ) vfun ξ) := by
      apply (((hgrad.const_mul (2 * π * ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖)).mono' ?_ ?_) :
        Integrable (fun ξ => fourierSMulRight (innerSL ℝ) vfun ξ))
      · exact (Lp.aestronglyMeasurable v).fourierSMulRight
      · filter_upwards with ξ
        exact (norm_fourierSMulRight_le (innerSL ℝ) vfun ξ).trans (le_of_eq (by ring))
    have hG : HasFDerivAt (fun w => 𝓕 vfun w)
        (𝓕 (fourierSMulRight (innerSL ℝ) vfun) (-x)) (-x) :=
      Real.hasFDerivAt_fourier hv_int hgrad (-x)
    have hneg : HasFDerivAt (fun w : E => -w) (-ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).neg
    have hcomp : HasFDerivAt (fun w => 𝓕 vfun (-w))
        ((𝓕 (fourierSMulRight (innerSL ℝ) vfun) (-x)).comp (-ContinuousLinearMap.id ℝ E)) x :=
      hG.comp x hneg
    have hgcomp : (Real.Lp.fourierTransformInv v : E → F) = fun w => 𝓕 vfun (-w) := by
      rw [hgeq]; funext w; exact fourierInv_eq_fourier_neg vfun w
    have hFD : HasFDerivAt (Real.Lp.fourierTransformInv v : E → F)
        ((𝓕 (fourierSMulRight (innerSL ℝ) vfun) (-x)).comp (-ContinuousLinearMap.id ℝ E)) x := by
      rw [hgcomp]; exact hcomp
    have hline := hFD.hasLineDerivAt m
    -- identify the derivative value with `g₁ x`
    have hneg_fourier : ∀ (h : E → F) (y : E), 𝓕 (fun ξ => -(h ξ)) y = -(𝓕 h y) := by
      intro h y
      simp_rw [fourier_eq, smul_neg]
      rw [integral_neg]
    have hKm : (fun ξ => fourierSMulRight (innerSL ℝ) vfun ξ m) = fun ξ => -(v₁fun ξ) := by
      funext ξ
      rw [fourierSMulRight_apply, innerSL_apply_apply, ← Complex.coe_smul, hv₁fun, neg_smul]
    have hval : ((𝓕 (fourierSMulRight (innerSL ℝ) vfun) (-x)).comp
        (-ContinuousLinearMap.id ℝ E)) m = (Real.Lp.fourierTransformInv v₁ : E → F) x := by
      rw [hg₁eq, ContinuousLinearMap.comp_apply,
        show (-ContinuousLinearMap.id ℝ E) m = -m from by simp,
        map_neg, fourier_continuousLinearMap_apply hK_int, hKm, hneg_fourier, neg_neg,
        fourierInv_eq_fourier_neg]
    rw [hval] at hline
    exact hline

/-- **Uniqueness of the continuous representative.**  Two bounded continuous functions that both
represent the same tempered distribution (acting on Schwartz tests by integration) are equal.  (Test
against smooth compactly supported functions — `ae_eq_of_integral_contDiff_smul_eq` — then use that a
locally-a.e.-equal pair of continuous functions is equal.) -/
theorem rep_unique {f : 𝓢'(E, F)} {g g' : E →ᵇ F}
    (hg : ∀ φ : 𝓢(E, ℂ), f φ = ∫ x, (φ : E → ℂ) x • g x)
    (hg' : ∀ φ : 𝓢(E, ℂ), f φ = ∫ x, (φ : E → ℂ) x • g' x) :
    (g : E → F) = g' := by
  have key : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, η x • (g : E → F) x = ∫ x, η x • (g' : E → F) x := by
    intro η hη hηc
    have hηℂc : HasCompactSupport (fun x => (η x : ℂ)) :=
      hηc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    have hηℂs : ContDiff ℝ ∞ (fun x => (η x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hη
    set φ : 𝓢(E, ℂ) := hηℂc.toSchwartzMap hηℂs with hφdef
    have hφ : (φ : E → ℂ) = fun x => (η x : ℂ) := rfl
    have hEq := (hg φ).symm.trans (hg' φ)
    rw [hφ] at hEq
    simpa only [Complex.coe_smul] using hEq
  have hae := ae_eq_of_integral_contDiff_smul_eq
    g.continuous.locallyIntegrable g'.continuous.locallyIntegrable key
  exact (g.continuous.ae_eq_iff_eq (volume : Measure E) g'.continuous).mp hae

/-- **The classical-derivative bridge (model, second order).**  Iterating the first-order bridge:
under `d/2 < s - 1` and `d/2 < s - 2`, the distribution `f`, its first derivative `∂_{m} f`, and its
second derivative `∂_{m} (∂_{m} f)` have bounded continuous representatives `g, g₁, g₂`, and these
satisfy the classical relations `HasLineDerivAt ℝ g (g₁ x) x m` and `HasLineDerivAt ℝ g₁ (g₂ x) x m`
at every point.  So the continuous representatives form a genuine classical `C²`-jet along `m`.

LIMITATION: whole-space constant-coefficient model, as for the first-order bridge. -/
theorem memSobolev_secondLineDeriv_hasClassicalLineDeriv {s : ℝ}
    (hs1 : (Module.finrank ℝ E : ℝ) < 2 * (s - 1)) (hs2 : (Module.finrank ℝ E : ℝ) < 2 * (s - 2))
    {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) (m : E) :
    ∃ g g₁ g₂ : E →ᵇ F,
      (∀ φ : 𝓢(E, ℂ), f φ = ∫ x, (φ : E → ℂ) x • g x) ∧
      (∀ φ : 𝓢(E, ℂ), (∂_{m} f) φ = ∫ x, (φ : E → ℂ) x • g₁ x) ∧
      (∀ φ : 𝓢(E, ℂ), (∂_{m} (∂_{m} f)) φ = ∫ x, (φ : E → ℂ) x • g₂ x) ∧
      (∀ x, HasLineDerivAt ℝ (g : E → F) (g₁ x) x m) ∧
      (∀ x, HasLineDerivAt ℝ (g₁ : E → F) (g₂ x) x m) := by
  have hs : (Module.finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨g, g₁, hg, hg₁, hgd⟩ := memSobolev_lineDeriv_hasClassicalLineDeriv hs hs1 hf m
  obtain ⟨g₁', g₂, hg₁', hg₂, hg₁d⟩ :=
    memSobolev_lineDeriv_hasClassicalLineDeriv (s := s - 1) hs1
      (by linarith : (Module.finrank ℝ E : ℝ) < 2 * (s - 1 - 1)) hf.lineDerivOp m
  have heq : (g₁ : E → F) = g₁' := rep_unique hg₁ hg₁'
  refine ⟨g, g₁, g₂, hg, hg₁, hg₂, hgd, ?_⟩
  intro x
  rw [heq]
  exact hg₁d x

/-- **Non-vacuity.**  Every Schwartz function `u`, viewed as a tempered distribution, satisfies the
hypotheses of the first-order bridge (at order `s = d + 2`, well inside the thresholds), so the
premise class is the genuine (infinite-dimensional) class of Schwartz distributions — not an
endpoint.  The bridge fires, producing the classical line-derivative relation for its continuous
representatives. -/
theorem hasClassicalLineDeriv_of_schwartz (u : 𝓢(E, F)) (m : E) :
    ∃ g g₁ : E →ᵇ F,
      (∀ φ : 𝓢(E, ℂ), (u : 𝓢'(E, F)) φ = ∫ x, (φ : E → ℂ) x • g x) ∧
      (∀ φ : 𝓢(E, ℂ), (∂_{m} (u : 𝓢'(E, F))) φ = ∫ x, (φ : E → ℂ) x • g₁ x) ∧
      (∀ x, HasLineDerivAt ℝ (g : E → F) (g₁ x) x m) :=
  memSobolev_lineDeriv_hasClassicalLineDeriv
    (s := (Module.finrank ℝ E : ℝ) + 2)
    (by have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by positivity
        linarith)
    (by have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by positivity
        linarith)
    u.memSobolev m

end SteklovLean.ModelClassicalDerivativeBridge

section AxiomCheck
open SteklovLean.ModelClassicalDerivativeBridge

/-- info: 'SteklovLean.ModelClassicalDerivativeBridge.exists_fourierRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelClassicalDerivativeBridge.exists_fourierRep

/-- info: 'SteklovLean.ModelClassicalDerivativeBridge.rep_of_fourier_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelClassicalDerivativeBridge.rep_of_fourier_eq

/-- info: 'SteklovLean.ModelClassicalDerivativeBridge.memSobolev_lineDeriv_hasClassicalLineDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelClassicalDerivativeBridge.memSobolev_lineDeriv_hasClassicalLineDeriv

/-- info: 'SteklovLean.ModelClassicalDerivativeBridge.rep_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelClassicalDerivativeBridge.rep_unique

/-- info: 'SteklovLean.ModelClassicalDerivativeBridge.memSobolev_secondLineDeriv_hasClassicalLineDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelClassicalDerivativeBridge.memSobolev_secondLineDeriv_hasClassicalLineDeriv

/-- info: 'SteklovLean.ModelClassicalDerivativeBridge.hasClassicalLineDeriv_of_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelClassicalDerivativeBridge.hasClassicalLineDeriv_of_schwartz

end AxiomCheck
