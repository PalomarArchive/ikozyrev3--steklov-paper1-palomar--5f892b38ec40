module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.IntrinsicBoundaryGagliardoSpectral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Sharp two-sided scaling of the one-mode Gagliardo kernel `K_n ∼ |n|^{2s}`

`IntrinsicBoundaryGagliardoSpectral` reduced the one-mode Gagliardo kernel
`gagliardoKernel s n = ∫_{S¹} ‖e^{inz} − 1‖² / ‖z‖^{1+2s} dz` to the honest 1-D interval integral
`K_n = (2π)⁻¹ ∫_{-π}^{π} ‖e^{ina} − 1‖² / |a|^{1+2s} da`, proved **finiteness** `K_n < ∞` for
`0 < s < 1`, and the crude `n²`-controlled bound.  This module proves the **sharp two-sided
scaling** the paper's crux rests on:

    c_s · |n|^{2s}  ≤  K_n  ≤  C_s · |n|^{2s},   with explicit `c_s, C_s > 0` depending only on `s`.

## What this establishes

* `norm_exp_I_sub_one_sq` — the exact identity `‖e^{it} − 1‖² = 2 − 2 cos t` (used both to bound the
  numerator above by `4` and below by `2` on a window where `cos ≤ 0`).

* `gagliardoKernel_eq_zeroToPi` — the even-symmetry halving `K_n = π⁻¹ ∫_0^π kernelIntegrand`.

* `gagliardoKernel_upper_bound` — `K_n ≤ π⁻¹ · (1/(2−2s) + 2/s) · |n|^{2s}` for `0 < s < 1`.
  Proved by splitting `∫_0^π` at `a₀ = |n|⁻¹`: on `[0, a₀]` the numerator `≤ (na)²` gives
  `≤ n²·a^{1−2s}` (integral `∼ |n|^{2s}` since `1−2s > −1`); on `[a₀, π]` the numerator `≤ 4` gives
  `≤ 4·a^{−1−2s}` (integral `∼ |n|^{2s}` via `integral_rpow`, `0 ∉ [a₀,π]`).

* `gagliardoKernel_lower_bound` — `π⁻¹ · π^{−2s} · |n|^{2s} ≤ K_n` for `0 < s < 1`.  Proved by
  restricting `∫_0^π` to the window `[π/(2|n|), π/|n|] ⊆ (0,π]`, on which `|n|·a ∈ [π/2, π]` forces
  `cos(na) ≤ 0` hence numerator `≥ 2`, and `a ≤ π/|n|` bounds the denominator; the window integral is
  exactly `|n|^{2s}·π^{−2s}`.

* `gagliardoKernel_two_sided` — the packaged existence statement
  `∃ c C > 0, ∀ n, c·|n|^{2s} ≤ K_n ≤ C·|n|^{2s}`.

## What this does NOT establish

* The **general-field Parseval reduction** `[g]²_{H^s} = ∑' n, K_n · ‖c_n‖²` (the `∑'/∫` swap, carrying
  the summability hypothesis explicitly) is not done here; it needs the `L²` Fourier expansion and the
  `lintegral_tsum` swap.  Consequently rows 24/25 are NOT promoted by this module — it supplies the
  sharp kernel estimate they reduce to, not the reduction itself.
* All estimates are for `0 < s < 1`; for `s ≥ 1` the naive double integral diverges on non-constant
  fields (row 24 routes through the `H^{1/2}` seminorm of the intrinsic derivative instead).
-/

open MeasureTheory Complex intervalIntegral
open scoped ComplexConjugate ENNReal Real

noncomputable section

namespace SteklovLean.BoundaryCircle.Gagliardo

/-- The exact squared modulus of the unit character difference: `‖e^{it} − 1‖² = 2 − 2 cos t`. -/
theorem norm_exp_I_sub_one_sq (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos t := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
  have h := Real.cos_two_mul_eq_one_sub (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h
  rw [h]; ring

/-- The 1-D integrand is even in `a`. -/
theorem kernelIntegrand_even (s : ℝ) (n : ℤ) (a : ℝ) :
    kernelIntegrand s n (-a) = kernelIntegrand s n a := by
  simp only [kernelIntegrand, abs_neg]
  rw [norm_exp_I_sub_one_sq, norm_exp_I_sub_one_sq,
      show (n : ℝ) * -a = -((n : ℝ) * a) by ring, Real.cos_neg]

/-- Interval integrability of the 1-D integrand on any subinterval of `[-π, π]`. -/
theorem kII_sub {s : ℝ} (hs1 : s < 1) (n : ℤ) {c d : ℝ}
    (hcd : c ≤ d) (hc : -Real.pi ≤ c) (hd : d ≤ Real.pi) :
    IntervalIntegrable (kernelIntegrand s n) volume c d :=
  (kernelIntegrand_intervalIntegrable hs1 n).mono_set (by
    rw [Set.uIcc_of_le hcd, Set.uIcc_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
    exact Set.Icc_subset_Icc hc hd)

/-- The `∫_{-π}^{π}` reduces to `2 ∫_0^π` by evenness of the integrand. -/
theorem intervalIntegral_kernelIntegrand_symm {s : ℝ} (hs1 : s < 1) (n : ℤ) :
    (∫ a in (-Real.pi)..Real.pi, kernelIntegrand s n a)
      = 2 * ∫ a in (0:ℝ)..Real.pi, kernelIntegrand s n a := by
  have hrefl : (∫ a in (-Real.pi)..(0:ℝ), kernelIntegrand s n a)
      = ∫ a in (0:ℝ)..Real.pi, kernelIntegrand s n a := by
    have hcn := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := Real.pi)
      (fun x => kernelIntegrand s n x)
    simp only [neg_zero] at hcn
    rw [← hcn]
    exact intervalIntegral.integral_congr (fun x _ => kernelIntegrand_even s n x)
  have IInπ0 : IntervalIntegrable (kernelIntegrand s n) volume (-Real.pi) 0 :=
    kII_sub hs1 n (by linarith [Real.pi_pos]) (le_refl _) (by linarith [Real.pi_pos])
  have II0π : IntervalIntegrable (kernelIntegrand s n) volume 0 Real.pi :=
    kII_sub hs1 n (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (le_refl _)
  rw [← intervalIntegral.integral_add_adjacent_intervals IInπ0 II0π, hrefl]; ring

/-- **Even-symmetry halving of the kernel:** `K_n = π⁻¹ ∫_0^π kernelIntegrand`. -/
theorem gagliardoKernel_eq_zeroToPi {s : ℝ} (hs1 : s < 1) (n : ℤ) :
    gagliardoKernel s n = Real.pi⁻¹ * ∫ a in (0:ℝ)..Real.pi, kernelIntegrand s n a := by
  rw [gagliardoKernel_eq_intervalIntegral, intervalIntegral_kernelIntegrand_symm hs1, mul_inv]
  ring

/-- The far-diagonal numerator bound: `kernelIntegrand s n a ≤ 4 · a^{−(1+2s)}` for `a > 0`, from
`‖e^{ina} − 1‖² = 2 − 2 cos(na) ≤ 4`. -/
theorem kernelIntegrand_le_four (s : ℝ) (n : ℤ) {a : ℝ} (ha : 0 < a) :
    kernelIntegrand s n a ≤ 4 * a ^ (-(1 + 2 * s)) := by
  have hnum : ‖Complex.exp (Complex.I * (((n : ℝ) * a : ℝ) : ℂ)) - 1‖ ^ 2 ≤ 4 := by
    rw [norm_exp_I_sub_one_sq]; nlinarith [Real.neg_one_le_cos ((n : ℝ) * a)]
  have hd : (0 : ℝ) < a ^ (1 + 2 * s) := Real.rpow_pos_of_pos ha _
  rw [kernelIntegrand, abs_of_pos ha, div_le_iff₀ hd]
  calc ‖Complex.exp (Complex.I * (((n : ℝ) * a : ℝ) : ℂ)) - 1‖ ^ 2
      ≤ 4 := hnum
    _ = 4 * a ^ (-(1 + 2 * s)) * a ^ (1 + 2 * s) := by
        rw [mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, mul_one]

/-- **Upper bound of the sharp two-sided kernel scaling.**  For `0 < s < 1`,
`K_n ≤ π⁻¹·(1/(2−2s) + 2/s)·|n|^{2s}`.  Split at `a₀ = |n|⁻¹`: numerator `≤ (na)²` near the diagonal,
`≤ 4` away from it. -/
theorem gagliardoKernel_upper_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (n : ℤ) :
    gagliardoKernel s n ≤ Real.pi⁻¹ * (1 / (2 - 2 * s) + 2 / s) * |(n : ℝ)| ^ (2 * s) := by
  have hsne : (2 * s : ℝ) ≠ 0 := ne_of_gt (by linarith)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [gagliardoKernel_zero, Real.zero_rpow hsne]
  -- abbreviations
  have hm0 : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hm1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hainv0 : (0 : ℝ) < |(n : ℝ)|⁻¹ := inv_pos.mpr hm0
  have h1π : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hainv1 : |(n : ℝ)|⁻¹ ≤ 1 := by
    have hmul : |(n : ℝ)|⁻¹ * |(n : ℝ)| = 1 := inv_mul_cancel₀ (ne_of_gt hm0)
    nlinarith [hm1, hainv0, mul_nonneg hainv0.le (sub_nonneg.mpr hm1)]
  have hainvπ : |(n : ℝ)|⁻¹ ≤ Real.pi := le_trans hainv1 h1π
  have hr1 : (-1 : ℝ) < 1 - 2 * s := by linarith
  -- key rpow identities
  have key1 : (n : ℝ) ^ 2 * (|(n : ℝ)|⁻¹) ^ (2 - 2 * s) = |(n : ℝ)| ^ (2 * s) := by
    rw [← sq_abs (n : ℝ), Real.inv_rpow (abs_nonneg _), ← div_eq_mul_inv,
        ← Real.rpow_two |(n : ℝ)|, ← Real.rpow_sub hm0, show (2 : ℝ) - (2 - 2 * s) = 2 * s by ring]
  have keyA0 : (|(n : ℝ)|⁻¹) ^ (-(2 * s)) = |(n : ℝ)| ^ (2 * s) := by
    rw [Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _) (-(2 * s)), neg_neg]
  -- integrability of the two dominating pieces
  have hInt1 : IntervalIntegrable (fun x => (n : ℝ) ^ 2 * x ^ (1 - 2 * s)) volume 0 (|(n : ℝ)|⁻¹) :=
    (intervalIntegrable_rpow' hr1).const_mul _
  have h0notin : (0 : ℝ) ∉ Set.uIcc (|(n : ℝ)|⁻¹) Real.pi := by
    rw [Set.uIcc_of_le hainvπ, Set.mem_Icc, not_and]
    intro h; exact absurd h (not_le.mpr hainv0)
  have hInt2 : IntervalIntegrable (fun x => 4 * x ^ (-(1 + 2 * s))) volume (|(n : ℝ)|⁻¹) Real.pi :=
    (intervalIntegrable_rpow (Or.inr h0notin)).const_mul _
  have hne : (-(1 + 2 * s) : ℝ) ≠ -1 := by
    intro h; exact hs0.ne' (by linarith)
  -- closed-form values of the two dominating integrals
  have hP1 : (∫ x in (0:ℝ)..(|(n : ℝ)|⁻¹), (n : ℝ) ^ 2 * x ^ (1 - 2 * s))
      = 1 / (2 - 2 * s) * |(n : ℝ)| ^ (2 * s) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr1),
        show (1 - 2 * s + 1 : ℝ) = 2 - 2 * s by ring,
        Real.zero_rpow (by linarith : (2 - 2 * s : ℝ) ≠ 0), sub_zero, ← mul_div_assoc, key1]
    ring
  have hP2 : (∫ x in (|(n : ℝ)|⁻¹)..Real.pi, 4 * x ^ (-(1 + 2 * s)))
      = 4 / (2 * s) * (|(n : ℝ)| ^ (2 * s) - Real.pi ^ (-(2 * s))) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hne, h0notin⟩),
        show (-(1 + 2 * s) + 1 : ℝ) = -(2 * s) by ring, keyA0, div_neg]
    field_simp
    ring
  -- pointwise domination on the two pieces
  have mono1 : (∫ x in (0:ℝ)..(|(n : ℝ)|⁻¹), kernelIntegrand s n x)
      ≤ ∫ x in (0:ℝ)..(|(n : ℝ)|⁻¹), (n : ℝ) ^ 2 * x ^ (1 - 2 * s) := by
    refine integral_mono_on hainv0.le (kII_sub hs1 n hainv0.le (by linarith [Real.pi_pos]) hainvπ)
      hInt1 (fun x hx => ?_)
    calc kernelIntegrand s n x ≤ (n : ℝ) ^ 2 * |x| ^ (1 - 2 * s) := kernelIntegrand_le n x
      _ = (n : ℝ) ^ 2 * x ^ (1 - 2 * s) := by rw [abs_of_nonneg hx.1]
  have mono2 : (∫ x in (|(n : ℝ)|⁻¹)..Real.pi, kernelIntegrand s n x)
      ≤ ∫ x in (|(n : ℝ)|⁻¹)..Real.pi, 4 * x ^ (-(1 + 2 * s)) := by
    refine integral_mono_on hainvπ (kII_sub hs1 n hainvπ (by linarith [Real.pi_pos]) (le_refl _))
      hInt2 (fun x hx => ?_)
    exact kernelIntegrand_le_four s n (lt_of_lt_of_le hainv0 hx.1)
  -- assemble
  have hsplitJ : (∫ x in (0:ℝ)..Real.pi, kernelIntegrand s n x)
      = (∫ x in (0:ℝ)..(|(n : ℝ)|⁻¹), kernelIntegrand s n x)
        + ∫ x in (|(n : ℝ)|⁻¹)..Real.pi, kernelIntegrand s n x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (kII_sub hs1 n hainv0.le (by linarith [Real.pi_pos]) hainvπ)
      (kII_sub hs1 n hainvπ (by linarith [Real.pi_pos]) (le_refl _))).symm
  have hJ : (∫ x in (0:ℝ)..Real.pi, kernelIntegrand s n x)
      ≤ 1 / (2 - 2 * s) * |(n : ℝ)| ^ (2 * s)
        + 4 / (2 * s) * (|(n : ℝ)| ^ (2 * s) - Real.pi ^ (-(2 * s))) := by
    rw [hsplitJ, ← hP1, ← hP2]; exact add_le_add mono1 mono2
  have hMnn : (0 : ℝ) ≤ |(n : ℝ)| ^ (2 * s) := Real.rpow_nonneg (abs_nonneg _) _
  have hπr : (0 : ℝ) ≤ Real.pi ^ (-(2 * s)) := Real.rpow_nonneg Real.pi_pos.le _
  have h42 : (4 : ℝ) / (2 * s) = 2 / s := by field_simp; ring
  have hc2 : (0 : ℝ) ≤ 2 / s := div_nonneg (by norm_num) hs0.le
  have hstep : 1 / (2 - 2 * s) * |(n : ℝ)| ^ (2 * s)
      + 4 / (2 * s) * (|(n : ℝ)| ^ (2 * s) - Real.pi ^ (-(2 * s)))
      ≤ (1 / (2 - 2 * s) + 2 / s) * |(n : ℝ)| ^ (2 * s) := by
    rw [h42]; nlinarith [mul_nonneg hc2 hπr]
  rw [gagliardoKernel_eq_zeroToPi hs1]
  have hπinv : (0 : ℝ) ≤ Real.pi⁻¹ := by positivity
  calc Real.pi⁻¹ * (∫ x in (0:ℝ)..Real.pi, kernelIntegrand s n x)
      ≤ Real.pi⁻¹ * ((1 / (2 - 2 * s) + 2 / s) * |(n : ℝ)| ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left (le_trans hJ hstep) hπinv
    _ = Real.pi⁻¹ * (1 / (2 - 2 * s) + 2 / s) * |(n : ℝ)| ^ (2 * s) := by ring

/-- **Lower bound of the sharp two-sided kernel scaling.**  For `0 < s < 1`,
`π⁻¹·π^{−2s}·|n|^{2s} ≤ K_n`.  Restrict to the window `[π/(2|n|), π/|n|]`, where `|n|·a ∈ [π/2, π]`
forces `cos(na) ≤ 0` hence `‖e^{ina} − 1‖² ≥ 2`, and `a ≤ π/|n|` bounds the denominator. -/
theorem gagliardoKernel_lower_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (n : ℤ) :
    Real.pi⁻¹ * Real.pi ^ (-(2 * s)) * |(n : ℝ)| ^ (2 * s) ≤ gagliardoKernel s n := by
  have hsne : (2 * s : ℝ) ≠ 0 := ne_of_gt (by linarith)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [gagliardoKernel_zero, Real.zero_rpow hsne]
  have hm0 : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hmne : |(n : ℝ)| ≠ 0 := ne_of_gt hm0
  -- window endpoints
  have hw2pos : (0 : ℝ) < Real.pi / |(n : ℝ)| := div_pos Real.pi_pos hm0
  have hw1pos : (0 : ℝ) < Real.pi / (2 * |(n : ℝ)|) := div_pos Real.pi_pos (by positivity)
  have hw12 : Real.pi / (2 * |(n : ℝ)|) ≤ Real.pi / |(n : ℝ)| := by
    have h2 : Real.pi / (2 * |(n : ℝ)|) = (Real.pi / |(n : ℝ)|) / 2 := by rw [div_div, mul_comm]
    rw [h2]; linarith [hw2pos]
  have hm1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hw2le : Real.pi / |(n : ℝ)| ≤ Real.pi := by
    rw [div_le_iff₀ hm0]; nlinarith [Real.pi_pos, hm1]
  have hw1nn : (0 : ℝ) ≤ Real.pi / (2 * |(n : ℝ)|) := hw1pos.le
  have hw2nn : (0 : ℝ) ≤ Real.pi / |(n : ℝ)| := hw2pos.le
  have hw1ge : -Real.pi ≤ Real.pi / (2 * |(n : ℝ)|) := by linarith [Real.pi_pos]
  have hw2ge : -Real.pi ≤ Real.pi / |(n : ℝ)| := by linarith [Real.pi_pos]
  -- numerator ≥ 2 on the window (cos(na) ≤ 0 there)
  have hnum_lower : ∀ x, Real.pi / (2 * |(n : ℝ)|) ≤ x → x ≤ Real.pi / |(n : ℝ)| →
      (2 : ℝ) ≤ ‖Complex.exp (Complex.I * (((n : ℝ) * x : ℝ) : ℂ)) - 1‖ ^ 2 := by
    intro x hx1 hx2
    rw [norm_exp_I_sub_one_sq]
    have hxpos : 0 < x := lt_of_lt_of_le hw1pos hx1
    have hcabs : Real.cos ((n : ℝ) * x) = Real.cos (|(n : ℝ)| * x) := by
      rw [← Real.cos_abs ((n : ℝ) * x), abs_mul, abs_of_pos hxpos]
    have hlo : Real.pi / 2 ≤ |(n : ℝ)| * x := by
      have h1 : |(n : ℝ)| * (Real.pi / (2 * |(n : ℝ)|)) ≤ |(n : ℝ)| * x :=
        mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
      have heq : |(n : ℝ)| * (Real.pi / (2 * |(n : ℝ)|)) = Real.pi / 2 := by field_simp
      linarith [heq ▸ h1]
    have hhi : |(n : ℝ)| * x ≤ Real.pi := by
      have h2 : |(n : ℝ)| * x ≤ |(n : ℝ)| * (Real.pi / |(n : ℝ)|) :=
        mul_le_mul_of_nonneg_left hx2 (abs_nonneg _)
      have heq2 : |(n : ℝ)| * (Real.pi / |(n : ℝ)|) = Real.pi := by field_simp
      linarith [heq2 ▸ h2]
    have hcos : Real.cos ((n : ℝ) * x) ≤ 0 := by
      rw [hcabs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hlo (by linarith [Real.pi_pos])
    linarith
  -- pointwise: on the window, kernelIntegrand ≥ 2·(π/|n|)^{−(1+2s)}
  have hpt_low : ∀ x ∈ Set.Icc (Real.pi / (2 * |(n : ℝ)|)) (Real.pi / |(n : ℝ)|),
      2 * (Real.pi / |(n : ℝ)|) ^ (-(1 + 2 * s)) ≤ kernelIntegrand s n x := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hxpos : 0 < x := lt_of_lt_of_le hw1pos hx1
    have hcpos : (0 : ℝ) < x ^ (1 + 2 * s) := Real.rpow_pos_of_pos hxpos _
    have hden : x ^ (1 + 2 * s) ≤ (Real.pi / |(n : ℝ)|) ^ (1 + 2 * s) :=
      Real.rpow_le_rpow hxpos.le hx2 (by linarith)
    calc 2 * (Real.pi / |(n : ℝ)|) ^ (-(1 + 2 * s))
        = 2 / (Real.pi / |(n : ℝ)|) ^ (1 + 2 * s) := by rw [Real.rpow_neg hw2pos.le]; ring
      _ ≤ 2 / x ^ (1 + 2 * s) := by gcongr
      _ ≤ ‖Complex.exp (Complex.I * (((n : ℝ) * x : ℝ) : ℂ)) - 1‖ ^ 2 / x ^ (1 + 2 * s) := by
          gcongr; exact hnum_lower x hx1 hx2
      _ = kernelIntegrand s n x := by rw [kernelIntegrand, abs_of_pos hxpos]
  -- window integral is exactly |n|^{2s}·π^{−2s}
  have hval : (Real.pi / |(n : ℝ)| - Real.pi / (2 * |(n : ℝ)|))
      * (2 * (Real.pi / |(n : ℝ)|) ^ (-(1 + 2 * s)))
      = |(n : ℝ)| ^ (2 * s) * Real.pi ^ (-(2 * s)) := by
    have e1 : Real.pi / |(n : ℝ)| - Real.pi / (2 * |(n : ℝ)|) = Real.pi / (2 * |(n : ℝ)|) := by
      field_simp; ring
    have e2 : Real.pi / (2 * |(n : ℝ)|) * (2 * (Real.pi / |(n : ℝ)|) ^ (-(1 + 2 * s)))
        = (Real.pi / |(n : ℝ)|) * (Real.pi / |(n : ℝ)|) ^ (-(1 + 2 * s)) := by
      field_simp
    rw [e1, e2]
    nth_rewrite 1 [← Real.rpow_one (Real.pi / |(n : ℝ)|)]
    rw [← Real.rpow_add hw2pos, show (1 : ℝ) + -(1 + 2 * s) = -(2 * s) by ring,
        Real.div_rpow Real.pi_pos.le (abs_nonneg _), Real.rpow_neg (abs_nonneg _), div_inv_eq_mul,
        mul_comm]
  -- window integral ≤ full integral
  have hwin_le : (Real.pi / |(n : ℝ)| - Real.pi / (2 * |(n : ℝ)|))
      * (2 * (Real.pi / |(n : ℝ)|) ^ (-(1 + 2 * s)))
      ≤ ∫ x in (Real.pi / (2 * |(n : ℝ)|))..(Real.pi / |(n : ℝ)|), kernelIntegrand s n x := by
    have hconst : (∫ _ in (Real.pi / (2 * |(n : ℝ)|))..(Real.pi / |(n : ℝ)|),
          (2 * (Real.pi / |(n : ℝ)|) ^ (-(1 + 2 * s))))
        = (Real.pi / |(n : ℝ)| - Real.pi / (2 * |(n : ℝ)|))
          * (2 * (Real.pi / |(n : ℝ)|) ^ (-(1 + 2 * s))) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact integral_mono_on hw12 intervalIntegrable_const (kII_sub hs1 n hw12 hw1ge hw2le) hpt_low
  have hwin_sub : (∫ x in (Real.pi / (2 * |(n : ℝ)|))..(Real.pi / |(n : ℝ)|), kernelIntegrand s n x)
      ≤ ∫ x in (0:ℝ)..Real.pi, kernelIntegrand s n x := by
    have e0w1 : (∫ x in (0:ℝ)..(Real.pi / (2 * |(n : ℝ)|)), kernelIntegrand s n x)
        + (∫ x in (Real.pi / (2 * |(n : ℝ)|))..(Real.pi / |(n : ℝ)|), kernelIntegrand s n x)
        + (∫ x in (Real.pi / |(n : ℝ)|)..Real.pi, kernelIntegrand s n x)
        = ∫ x in (0:ℝ)..Real.pi, kernelIntegrand s n x := by
      rw [intervalIntegral.integral_add_adjacent_intervals
            (kII_sub hs1 n hw1nn (by linarith [Real.pi_pos]) (le_trans hw12 hw2le))
            (kII_sub hs1 n hw12 hw1ge hw2le)]
      exact intervalIntegral.integral_add_adjacent_intervals
        (kII_sub hs1 n hw2nn (by linarith [Real.pi_pos]) hw2le)
        (kII_sub hs1 n hw2le hw2ge (le_refl _))
    have hnn_left : 0 ≤ ∫ x in (0:ℝ)..(Real.pi / (2 * |(n : ℝ)|)), kernelIntegrand s n x :=
      intervalIntegral.integral_nonneg hw1nn (fun u _ => kernelIntegrand_nonneg s n u)
    have hnn_right : 0 ≤ ∫ x in (Real.pi / |(n : ℝ)|)..Real.pi, kernelIntegrand s n x :=
      intervalIntegral.integral_nonneg hw2le (fun u _ => kernelIntegrand_nonneg s n u)
    linarith [e0w1, hnn_left, hnn_right]
  rw [gagliardoKernel_eq_zeroToPi hs1]
  have hJ_ge : |(n : ℝ)| ^ (2 * s) * Real.pi ^ (-(2 * s))
      ≤ ∫ x in (0:ℝ)..Real.pi, kernelIntegrand s n x := by
    rw [← hval]; exact le_trans hwin_le hwin_sub
  have hπinv : (0 : ℝ) ≤ Real.pi⁻¹ := by positivity
  calc Real.pi⁻¹ * Real.pi ^ (-(2 * s)) * |(n : ℝ)| ^ (2 * s)
      = Real.pi⁻¹ * (|(n : ℝ)| ^ (2 * s) * Real.pi ^ (-(2 * s))) := by ring
    _ ≤ Real.pi⁻¹ * (∫ x in (0:ℝ)..Real.pi, kernelIntegrand s n x) :=
        mul_le_mul_of_nonneg_left hJ_ge hπinv

/-- **The sharp two-sided kernel scaling, packaged.**  For `0 < s < 1` there are positive constants
`c_s, C_s` (depending only on `s`) with `c_s·|n|^{2s} ≤ K_n ≤ C_s·|n|^{2s}` for every mode `n`. -/
theorem gagliardoKernel_two_sided {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℤ,
      c * |(n : ℝ)| ^ (2 * s) ≤ gagliardoKernel s n
        ∧ gagliardoKernel s n ≤ C * |(n : ℝ)| ^ (2 * s) := by
  refine ⟨Real.pi⁻¹ * Real.pi ^ (-(2 * s)), Real.pi⁻¹ * (1 / (2 - 2 * s) + 2 / s), ?_, ?_,
    fun n => ⟨gagliardoKernel_lower_bound hs0 hs1 n, gagliardoKernel_upper_bound hs0 hs1 n⟩⟩
  · positivity
  · have hC : (0 : ℝ) < 1 / (2 - 2 * s) + 2 / s :=
      add_pos (div_pos one_pos (by linarith)) (div_pos two_pos hs0)
    exact mul_pos (by positivity) hC

end SteklovLean.BoundaryCircle.Gagliardo

section AxiomCheck

open SteklovLean.BoundaryCircle.Gagliardo

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.norm_exp_I_sub_one_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_exp_I_sub_one_sq

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.kernelIntegrand_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelIntegrand_even

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.kII_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kII_sub

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.intervalIntegral_kernelIntegrand_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intervalIntegral_kernelIntegrand_symm

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoKernel_eq_zeroToPi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardoKernel_eq_zeroToPi

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.kernelIntegrand_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelIntegrand_le_four

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoKernel_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardoKernel_upper_bound

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoKernel_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardoKernel_lower_bound

/-- info: 'SteklovLean.BoundaryCircle.Gagliardo.gagliardoKernel_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardoKernel_two_sided

end AxiomCheck
