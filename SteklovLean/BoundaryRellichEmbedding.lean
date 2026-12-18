module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ActualBoundarySobolevScale
public import SteklovLean.BoundaryFourierCompleteness

@[expose] public section

/-!
# The geometric boundary Rellich embedding is a compact operator

## What this file is, and what it is not

`BoundaryCircle.rellich_circle_finset` proves Rellich–Kondrachov *in the flat Fourier model*:
the diagonal `⟨n⟩⁻¹` multiplier on the real `ℓ²(κ × ℤ)` is a compact operator.  What was missing
was the **transfer** of that model compactness onto the intrinsic boundary carriers used by the
Paper 1 interface — the genuine `H¹(∂Σ) ↪ L²(∂Σ)` inclusion `emb`.

This file supplies that transfer, and only that.  It does **not** re-derive any analysis: it takes
the already-constructed coefficient carriers `ConjugateSymmetricFiniteHs κ s` (the genuine real
Fourier data of the finite disjoint union of round circles) and the already-constructed real
Fourier realisation `BoundaryL2 κ = ⊕_κ L²(S¹)`, and shows that the coefficient-preserving
inclusion between them is a compact operator, by identifying it with the reciprocal
Japanese-bracket multiplier on `ℓ²`.

The identification of these coefficient carriers with the *intrinsic* Sobolev spaces of a curved
geometric boundary (the collar transfer, the metric two-sided bound) is **still not** supplied
here — that is the same open obligation recorded for the sibling field `emb` (ledger row 21).  What
*is* new is that, granting the existing Fourier realisation of `∂Σ` as a finite union of round
circles, the compactness of `H¹ ↪ L²` no longer has to be assumed: it is proved.

## Main results

* `isCompactOperator_cdiagCLM` — the diagonal multiplier by a real bounded null sequence is a
  compact operator on the **complex** sequence space `ℓ²(I; ℂ)`.  (The real analogue lives in
  `HalfCylinder`; this is the complex-fibre port needed for the Fourier realisation.)
* `norm_sq_finiteHs_eq_tsum`, `summable_finiteHs_weight` — the weighted-coefficient `ℓ²`
  description of the norm of the finite-component Fourier Sobolev carrier `FiniteHs κ s`.
* `isCompactOperator_finiteHsInclusion` — the coefficient-preserving inclusion
  `FiniteHs κ 1 →L[ℝ] FiniteHs κ 0` (complex weighted `L²`) is a compact operator, obtained by
  writing it as `⟨n⟩⁻¹`-multiplier ∘ weighted embedding into `ℓ²`.
* `isCompactOperator_conjugateSymmetricFiniteHsInclusion` — the same on the genuine real Fourier
  carriers `ConjugateSymmetricFiniteHs κ 1 → ConjugateSymmetricFiniteHs κ 0`.
* `isCompactOperator_paper1EmbField` — for **every** Fourier-equivalence package `h`, the exact
  emb field `paper1EmbField h : V →L[ℝ] H` is a compact operator.  No identification is assumed;
  the map is the one already consumed by ledger row 21.
* `ActualBoundarySobolevScale.isCompactOperator_emb` — the specialisation to the genuine real
  boundary carrier `BoundaryL2 κ`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

noncomputable section
set_option maxHeartbeats 1000000

namespace SteklovLean.BoundaryCircle

/-! ## 1. The diagonal multiplier on the complex sequence space `ℓ²(I; ℂ)`

This is the exact complex-fibre analogue of `HalfCylinder.diagCLM` and
`HalfCylinder.isCompactOperator_diagCLM`.  The weights are still real (they are the reciprocal
Japanese brackets), acting on complex coordinates by the real scalar action; the compactness proof
is the same finite-rank norm-approximation argument. -/

namespace ComplexDiag

variable {I : Type*}

/-- The coordinatewise real-scalar product `i ↦ w i • v i`, before it is known to stay in `ℓ²`. -/
def cdiagFun (w : I → ℝ) (v : lp (fun _ : I => ℂ) 2) : I → ℂ := fun i ↦ w i • v i

theorem norm_smul_coord (w : I → ℝ) (v : lp (fun _ : I => ℂ) 2) (i : I) :
    ‖cdiagFun w v i‖ = |w i| * ‖(v : I → ℂ) i‖ := by
  rw [cdiagFun, norm_smul, Real.norm_eq_abs]

theorem memℓp_cdiagFun {w : I → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C) (v : lp (fun _ : I => ℂ) 2) :
    Memℓp (cdiagFun w v) 2 := by
  refine memℓp_gen ?_
  have hv : Summable fun i ↦ ‖(v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal :=
    (lp.hasSum_norm (by norm_num) v).summable
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) (hv.mul_left (C ^ (2:ℝ)))
  have hC : 0 ≤ C := le_trans (abs_nonneg (w i)) (hw i)
  have h1 : ‖cdiagFun w v i‖ ≤ C * ‖(v : I → ℂ) i‖ := by
    rw [norm_smul_coord]
    exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
  calc ‖cdiagFun w v i‖ ^ ((2 : ℝ≥0∞)).toReal
      ≤ (C * ‖(v : I → ℂ) i‖) ^ ((2 : ℝ≥0∞)).toReal :=
        Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
    _ = C ^ (2:ℝ) * ‖(v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal := by
        rw [show ((2 : ℝ≥0∞)).toReal = 2 by norm_num, Real.mul_rpow hC (norm_nonneg _)]

/-- the complex diagonal operator `v ↦ (w i • v i)` as an `ℝ`-linear map -/
def cdiagLM (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) :
    lp (fun _ : I => ℂ) 2 →ₗ[ℝ] lp (fun _ : I => ℂ) 2 where
  toFun v := ⟨cdiagFun w v, memℓp_cdiagFun hw v⟩
  map_add' x y := by
    refine lp.ext ?_
    funext i
    simp only [cdiagFun, Pi.add_apply, lp.coeFn_add]
    rw [smul_add]
  map_smul' c x := by
    refine lp.ext ?_
    funext i
    simp only [cdiagFun, Pi.smul_apply, lp.coeFn_smul, RingHom.id_apply]
    rw [smul_comm]

theorem cdiagLM_apply (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) (v : lp (fun _ : I => ℂ) 2)
    (i : I) : (cdiagLM w C hw v : I → ℂ) i = w i • (v : I → ℂ) i := rfl

theorem norm_cdiagLM_le {w : I → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C)
    (v : lp (fun _ : I => ℂ) 2) : ‖cdiagLM w C hw v‖ ≤ C * ‖v‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) ?_
  intro s
  have hle : ∀ i ∈ s, ‖(cdiagLM w C hw v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal
      ≤ C ^ (2:ℝ) * ‖(v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal := by
    intro i _
    have h1 : ‖(cdiagLM w C hw v : I → ℂ) i‖ ≤ C * ‖(v : I → ℂ) i‖ := by
      rw [cdiagLM_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
    calc ‖(cdiagLM w C hw v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal
        ≤ (C * ‖(v : I → ℂ) i‖) ^ ((2 : ℝ≥0∞)).toReal :=
          Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
      _ = C ^ (2:ℝ) * ‖(v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal := by
          rw [show ((2 : ℝ≥0∞)).toReal = 2 by norm_num, Real.mul_rpow hC (norm_nonneg _)]
  calc ∑ i ∈ s, ‖(cdiagLM w C hw v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal
      ≤ ∑ i ∈ s, C ^ (2:ℝ) * ‖(v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal := Finset.sum_le_sum hle
    _ = C ^ (2:ℝ) * ∑ i ∈ s, ‖(v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal := by rw [Finset.mul_sum]
    _ ≤ C ^ (2:ℝ) * ‖v‖ ^ ((2 : ℝ≥0∞)).toReal := by
        have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) v s
        exact mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hC _)
    _ = (C * ‖v‖) ^ ((2 : ℝ≥0∞)).toReal := by
        rw [show ((2 : ℝ≥0∞)).toReal = 2 by norm_num, Real.mul_rpow hC (norm_nonneg _)]

/-- the complex diagonal operator on `ℓ²(I; ℂ)` with real bounded weights -/
def cdiagCLM (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C) :
    lp (fun _ : I => ℂ) 2 →L[ℝ] lp (fun _ : I => ℂ) 2 :=
  (cdiagLM w C hw).mkContinuous C (norm_cdiagLM_le hw hC)

@[simp] theorem cdiagCLM_apply (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C)
    (v : lp (fun _ : I => ℂ) 2) (i : I) :
    (cdiagCLM w C hw hC v : I → ℂ) i = w i • (v : I → ℂ) i := rfl

theorem norm_sub_cdiagCLM_le {w w' : I → ℝ} {C C' D : ℝ} (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C)
    (hw' : ∀ i, |w' i| ≤ C') (hC' : 0 ≤ C') (hD : 0 ≤ D) (h : ∀ i, |w i - w' i| ≤ D) :
    ‖cdiagCLM w C hw hC - cdiagCLM w' C' hw' hC'‖ ≤ D := by
  refine ContinuousLinearMap.opNorm_le_bound _ hD (fun v ↦ ?_)
  have hEq : (cdiagCLM w C hw hC - cdiagCLM w' C' hw' hC') v
      = cdiagCLM (fun i ↦ w i - w' i) D h hD v := by
    refine lp.ext (funext fun i ↦ ?_)
    simp only [ContinuousLinearMap.sub_apply, lp.coeFn_sub, Pi.sub_apply, cdiagCLM_apply]
    rw [sub_smul]
  rw [hEq]
  have := norm_cdiagLM_le h hD v
  simpa [cdiagCLM] using this

theorem finiteDimensional_range_cdiagCLM [DecidableEq I] {w : I → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C)
    (hC : 0 ≤ C) (s : Finset I) (hsupp : ∀ i, i ∉ s → w i = 0) :
    FiniteDimensional ℝ
      (LinearMap.range ((cdiagCLM w C hw hC : lp (fun _ : I => ℂ) 2 →L[ℝ] lp (fun _ : I => ℂ) 2)
        : lp (fun _ : I => ℂ) 2 →ₗ[ℝ] lp (fun _ : I => ℂ) 2)) := by
  haveI : Fintype ↥(s : Set I) := FinsetCoe.fintype s
  set R := LinearMap.range ((cdiagCLM w C hw hC : lp (fun _ : I => ℂ) 2 →L[ℝ] lp (fun _ : I => ℂ) 2)
    : lp (fun _ : I => ℂ) 2 →ₗ[ℝ] lp (fun _ : I => ℂ) 2) with hRdef
  set ev : lp (fun _ : I => ℂ) 2 →ₗ[ℝ] (↥(s : Set I) → ℂ) :=
    { toFun := fun v i ↦ (v : I → ℂ) i.1
      map_add' := fun x y ↦ by funext i; simp
      map_smul' := fun c x ↦ by funext i; simp } with hev
  refine FiniteDimensional.of_injective (ev.comp R.subtype) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨x, hx⟩ hker
  obtain ⟨v, hv⟩ := hx
  have hzero : (x : I → ℂ) = 0 := by
    funext i
    by_cases hi : i ∈ s
    · have := congrFun (congrArg (fun z : (↥(s : Set I) → ℂ) ↦ z) hker) ⟨i, hi⟩
      simpa [hev] using this
    · have hxi : (x : I → ℂ) i = w i • (v : I → ℂ) i := by
        rw [← hv]; rfl
      rw [hxi, hsupp i hi, zero_smul]
      rfl
  exact Submodule.coe_eq_zero.1 (lp.ext hzero)

theorem isCompactOperator_of_finiteDimensional_range {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    (h : FiniteDimensional ℝ (LinearMap.range (T : E →ₗ[ℝ] F))) :
    IsCompactOperator (T : E → F) := by
  set R := LinearMap.range (T : E →ₗ[ℝ] F) with hR
  have : FiniteDimensional ℝ R := h
  set T' : E →L[ℝ] R := T.codRestrict R (fun x ↦ LinearMap.mem_range_self _ x) with hT'
  have h1 : IsCompactOperator (T' : E → R) := isCompactOperator_of_locallyCompactSpace_dom T'
  exact h1.clm_comp R.subtypeL

/-- **The complex diagonal multiplier with weights tending to `0` is a compact operator.**  The
proof is the norm-approximation by finite-rank truncations, exactly as in the real
`HalfCylinder.isCompactOperator_diagCLM`. -/
theorem isCompactOperator_cdiagCLM [DecidableEq I] {w : I → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C)
    (hC : 0 ≤ C) (h0 : Tendsto w cofinite (𝓝 0)) :
    IsCompactOperator ((cdiagCLM w C hw hC : lp (fun _ : I => ℂ) 2 →L[ℝ] lp (fun _ : I => ℂ) 2)
      : lp (fun _ : I => ℂ) 2 → lp (fun _ : I => ℂ) 2) := by
  have hset : IsClosed {f : lp (fun _ : I => ℂ) 2 →L[ℝ] lp (fun _ : I => ℂ) 2 |
      IsCompactOperator (f : lp (fun _ : I => ℂ) 2 → lp (fun _ : I => ℂ) 2)} :=
    isClosed_setOfPred_isCompactOperator
  suffices hmem : cdiagCLM w C hw hC ∈
      closure {f : lp (fun _ : I => ℂ) 2 →L[ℝ] lp (fun _ : I => ℂ) 2 |
        IsCompactOperator (f : lp (fun _ : I => ℂ) 2 → lp (fun _ : I => ℂ) 2)} by
    rwa [hset.closure_eq] at hmem
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hfin : {i | ¬ |w i| < ε / 2}.Finite := by
    have hev : ∀ᶠ i in cofinite, |w i| < ε / 2 := by
      have hb := h0 (Metric.ball_mem_nhds (0:ℝ) (by linarith : (0:ℝ) < ε / 2))
      filter_upwards [hb] with i hi
      simpa [Real.dist_eq] using hi
    exact eventually_cofinite.1 hev
  obtain ⟨s, hs⟩ : ∃ s : Finset I, ∀ i, i ∉ s → |w i| ≤ ε / 2 := by
    refine ⟨hfin.toFinset, fun i hi ↦ ?_⟩
    by_contra hcon
    exact hi (hfin.mem_toFinset.2 (fun hlt ↦ hcon hlt.le))
  have hw'bd : ∀ i, |(if i ∈ s then w i else 0)| ≤ C := by
    intro i
    by_cases hi : i ∈ s
    · simpa [hi] using hw i
    · simpa [hi] using hC
  refine ⟨cdiagCLM (fun i ↦ if i ∈ s then w i else 0) C hw'bd hC, ?_, ?_⟩
  · refine isCompactOperator_of_finiteDimensional_range _
      (finiteDimensional_range_cdiagCLM hw'bd hC s ?_)
    intro i hi
    simp [hi]
  · have hdiff : ∀ i, |w i - (if i ∈ s then w i else 0)| ≤ ε / 2 := by
      intro i
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte, sub_self, abs_zero]; linarith
      · simpa [hi] using hs i hi
    have hle := norm_sub_cdiagCLM_le hw hC hw'bd hC (by linarith : (0:ℝ) ≤ ε / 2) hdiff
    rw [dist_eq_norm]
    linarith

end ComplexDiag

/-! ## 2. The weighted-coefficient description of the Fourier Sobolev norm

The measure of `FiniteHs κ s` is `⟨n⟩^{2s}` times counting measure, so the `L²` norm is the
weighted `ℓ²` sum of the Fourier coefficients.  We record the summability and the exact norm
identity; both are needed to build the weighted `ℓ²` embedding below. -/

variable {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]

/-- The real mass of every weighted Fourier atom is the density value `⟨n⟩^{2s}`. -/
theorem finiteHsMeasureReal_singleton {s : ℝ} (p : κ × ℤ) :
    (finiteHsMeasure κ s).real {p} = (1 + (p.2 : ℝ) ^ 2) ^ s := by
  have hval : finiteHsMeasure κ s {p} = ENNReal.ofReal ((1 + (p.2 : ℝ) ^ 2) ^ s) := by
    rw [show finiteHsMeasure κ s = Measure.count.withDensity (finiteJapDensity κ s) from rfl,
      withDensity_apply _ (measurableSet_singleton p), lintegral_singleton]
    simp [finiteJapDensity]
  rw [Measure.real, hval, ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)]

/-- Summability of the weighted Fourier coefficient squares of any element of `FiniteHs κ s`. -/
theorem summable_finiteHs_weight {s : ℝ} (f : FiniteHs κ s) :
    Summable fun p : κ × ℤ ↦ (1 + (p.2 : ℝ) ^ 2) ^ s * ‖f p‖ ^ 2 := by
  have hmem : MemLp (fun p ↦ f p) 2 (finiteHsMeasure κ s) := Lp.memLp f
  have hint : Integrable (fun p ↦ ‖f p‖ ^ 2) (finiteHsMeasure κ s) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 hmem
  have hint2 : Integrable
      (fun p ↦ ‖f p‖ ^ 2 * (finiteJapDensity κ s p).toReal) Measure.count :=
    (integrable_withDensity_iff (μ := Measure.count) (f := finiteJapDensity κ s) (by fun_prop)
      (by filter_upwards [] with n; exact ENNReal.ofReal_lt_top)).1 hint
  rw [integrable_count_iff] at hint2
  refine hint2.congr ?_
  intro p
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [finiteJapDensity]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _), mul_comm]

/-- **The Fourier Sobolev norm is the weighted `ℓ²` sum of the coefficients.** -/
theorem norm_sq_finiteHs_eq_tsum {s : ℝ} (f : FiniteHs κ s) :
    ‖f‖ ^ 2 = ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ s * ‖f p‖ ^ 2 := by
  have hsum := summable_finiteHs_weight f
  have hInt : Integrable (fun p ↦ inner ℂ (f p) (f p)) (finiteHsMeasure κ s) :=
    L2.integrable_inner f f
  -- every atom contributes the real weighted coefficient square
  have hterm : ∀ p : κ × ℤ, ((finiteHsMeasure κ s).real {p}) • inner ℂ (f p) (f p)
      = (((1 + (p.2 : ℝ) ^ 2) ^ s * ‖f p‖ ^ 2 : ℝ) : ℂ) := by
    intro p
    have hi : inner ℂ (f p) (f p) = Complex.ofReal (‖f p‖ ^ 2) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [finiteHsMeasureReal_singleton, hi, Complex.real_smul, ← Complex.ofReal_mul]
  have key : inner ℂ f f = (((∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ s * ‖f p‖ ^ 2 : ℝ)) : ℂ) := by
    rw [L2.inner_def, integral_countable hInt]
    rw [Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hre : ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [hre, key]
  simp

/-! ## 3. The weighted `ℓ²` embedding of `FiniteHs κ 1`

Multiplying a coefficient by `⟨n⟩ = (1 + n²)^{1/2}` sends `FiniteHs κ 1` isometrically into the
plain complex `ℓ²`; composed with the reciprocal-bracket multiplier it reproduces the
coefficient-preserving inclusion into `FiniteHs κ 0`. -/

/-- The Japanese bracket `⟨n⟩ = (1 + n²)^{1/2}` as a function of the boundary Fourier index. -/
def brk (p : κ × ℤ) : ℝ := (1 + (p.2 : ℝ) ^ 2) ^ ((1 : ℝ) / 2)

theorem brk_nonneg (p : κ × ℤ) : 0 ≤ brk p := Real.rpow_nonneg (by positivity) _

theorem brk_sq (p : κ × ℤ) : brk p ^ 2 = (1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) := by
  rw [brk, ← Real.rpow_natCast ((1 + (p.2 : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) 2,
    ← Real.rpow_mul (by positivity)]
  norm_num

theorem brk_mul_japInv (p : κ × ℤ) : brk p * japInv p.2 = 1 := by
  rw [brk, japInv, ← Real.rpow_add (by positivity)]
  norm_num

/-- The weighted coefficient sequence of an `H¹` Fourier element. -/
def wembFun (f : FiniteHs κ 1) : κ × ℤ → ℂ := fun p ↦ brk p • f p

/-- The pointwise norm-square of a weighted coefficient is the `H¹` summand `⟨n⟩² |c|²`. -/
theorem norm_brk_smul_sq (f : FiniteHs κ 1) (p : κ × ℤ) :
    ‖brk p • (f p : ℂ)‖ ^ 2 = (1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖f p‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (brk_nonneg p), mul_pow, brk_sq]

theorem memℓp_wembFun (f : FiniteHs κ 1) : Memℓp (wembFun f) 2 := by
  refine memℓp_gen ?_
  refine (summable_finiteHs_weight f).congr (fun p ↦ ?_)
  rw [show ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simpa only [wembFun] using (norm_brk_smul_sq f p).symm

/-- The weighted embedding of an `H¹` Fourier element as an element of the complex `ℓ²`. -/
def wemb (f : FiniteHs κ 1) : lp (fun _ : κ × ℤ => ℂ) 2 := ⟨wembFun f, memℓp_wembFun f⟩

theorem wemb_coe (f : FiniteHs κ 1) (p : κ × ℤ) : (wemb f : κ × ℤ → ℂ) p = brk p • f p := rfl

/-- The weighted embedding as an `ℝ`-linear map into complex `ℓ²`. -/
def wembLM (κ : Type*) [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ] :
    FiniteHs κ 1 →ₗ[ℝ] lp (fun _ : κ × ℤ => ℂ) 2 where
  toFun := wemb
  map_add' x y := by
    apply lp.ext
    funext p
    have hxy := finiteHs_ae_eq_pointwise_functions (s := (1 : ℝ)) (Lp.coeFn_add x y) p
    simp only [lp.coeFn_add, Pi.add_apply, wemb_coe]
    rw [hxy, Pi.add_apply, smul_add]
  map_smul' c x := by
    apply lp.ext
    funext p
    have hsmul := finiteHs_ae_eq_pointwise_functions (s := (1 : ℝ)) (Lp.coeFn_smul c x) p
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, wemb_coe]
    rw [hsmul, Pi.smul_apply, smul_comm]

theorem wembLM_apply (f : FiniteHs κ 1) (p : κ × ℤ) :
    (wembLM κ f : κ × ℤ → ℂ) p = brk p • f p := rfl

theorem norm_wembLM_le (f : FiniteHs κ 1) : ‖wembLM κ f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (fun t ↦ ?_)
  have hsum := summable_finiteHs_weight f
  have hterm : ∀ p ∈ t, ‖(wembLM κ f : κ × ℤ → ℂ) p‖ ^ ((2 : ℝ≥0∞)).toReal
      = (1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖f p‖ ^ 2 := by
    intro p _
    rw [show ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, wembLM_apply]
    exact norm_brk_smul_sq f p
  calc ∑ p ∈ t, ‖(wembLM κ f : κ × ℤ → ℂ) p‖ ^ ((2 : ℝ≥0∞)).toReal
      = ∑ p ∈ t, (1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖f p‖ ^ 2 := Finset.sum_congr rfl hterm
    _ ≤ ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖f p‖ ^ 2 :=
        Summable.sum_le_tsum t (fun p _ ↦ by positivity) hsum
    _ = ‖f‖ ^ 2 := by rw [← norm_sq_finiteHs_eq_tsum]
    _ = ‖f‖ ^ ((2 : ℝ≥0∞)).toReal := by
        rw [show ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The weighted embedding `H¹ Fourier data → complex ℓ²` as a continuous linear map. -/
def wembCLM (κ : Type*) [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ]
    [DecidableEq κ] : FiniteHs κ 1 →L[ℝ] lp (fun _ : κ × ℤ => ℂ) 2 :=
  (wembLM κ).mkContinuous 1 norm_wembLM_le

@[simp] theorem wembCLM_apply (f : FiniteHs κ 1) (p : κ × ℤ) :
    (wembCLM κ f : κ × ℤ → ℂ) p = brk p • f p := by
  rw [wembCLM, LinearMap.mkContinuous_apply]
  exact wembLM_apply f p

/-! ## 4. Compactness of the coefficient-preserving inclusion -/

/-- The reciprocal Japanese-bracket multiplier on the complex boundary `ℓ²`. -/
def japInvCLM (κ : Type*) :
    lp (fun _ : κ × ℤ => ℂ) 2 →L[ℝ] lp (fun _ : κ × ℤ => ℂ) 2 :=
  ComplexDiag.cdiagCLM (fun p : κ × ℤ ↦ japInv p.2) 1 (fun p ↦ japInv_le_one p.2) zero_le_one

@[simp] theorem japInvCLM_apply (κ : Type*) (v : lp (fun _ : κ × ℤ => ℂ) 2) (p : κ × ℤ) :
    (japInvCLM κ v : κ × ℤ → ℂ) p = japInv p.2 • v p := rfl

theorem isCompactOperator_japInvCLM (κ : Type*) [Finite κ] [DecidableEq κ] :
    IsCompactOperator ((japInvCLM κ : lp (fun _ : κ × ℤ => ℂ) 2 →L[ℝ] lp (fun _ : κ × ℤ => ℂ) 2)
      : lp (fun _ : κ × ℤ => ℂ) 2 → lp (fun _ : κ × ℤ => ℂ) 2) := by
  unfold japInvCLM
  exact ComplexDiag.isCompactOperator_cdiagCLM (w := fun p : κ × ℤ ↦ japInv p.2) (C := 1)
    (fun p ↦ japInv_le_one p.2) zero_le_one tendsto_japInv_component

/-- The complex coefficient-preserving inclusion `FiniteHs κ 1 → FiniteHs κ 0` factors as
reciprocal-bracket multiplier ∘ weighted embedding, once transported to `ℓ²` by the canonical
counting-measure isometry. -/
theorem finiteHsZeroEquivLp_comp_inclusion (f : FiniteHs κ 1) (p : κ × ℤ) :
    (finiteHsZeroEquivLp κ (finiteHsInclusion (by norm_num : (0:ℝ) ≤ 1) f)) p
      = (japInvCLM κ (wembCLM κ f)) p := by
  rw [finiteHsZeroEquivLp_apply, finiteHsInclusion_apply, japInvCLM_apply, wembCLM_apply,
    smul_smul, mul_comm, brk_mul_japInv, one_smul]

/-- **The coefficient-preserving inclusion `FiniteHs κ 1 →L[ℝ] FiniteHs κ 0` is a compact
operator.**  This is the complex weighted-`L²` Rellich embedding of the Fourier model. -/
theorem isCompactOperator_finiteHsInclusion :
    IsCompactOperator
      ((finiteHsInclusion (κ := κ) (by norm_num : (0:ℝ) ≤ 1) : FiniteHs κ 1 →L[ℝ] FiniteHs κ 0)
        : FiniteHs κ 1 → FiniteHs κ 0) := by
  -- Ψ = japInv-multiplier ∘ weighted embedding is compact
  have hΨ : IsCompactOperator (⇑(japInvCLM κ) ∘ ⇑(wembCLM κ)) :=
    (isCompactOperator_japInvCLM κ).comp_clm (wembCLM κ)
  -- postcompose with the inverse counting-measure isometry
  set g : lp (fun _ : κ × ℤ => ℂ) 2 →L[ℝ] FiniteHs κ 0 :=
    ((finiteHsZeroEquivLp κ).symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
      with hg
  have hcomp : IsCompactOperator (⇑g ∘ (⇑(japInvCLM κ) ∘ ⇑(wembCLM κ))) := hΨ.clm_comp g
  have hfun : (⇑(finiteHsInclusion (κ := κ) (by norm_num : (0:ℝ) ≤ 1)))
      = (⇑g ∘ (⇑(japInvCLM κ) ∘ ⇑(wembCLM κ))) := by
    funext f
    apply (finiteHsZeroEquivLp κ).injective
    refine lp.ext (funext fun p ↦ ?_)
    have hgg : (finiteHsZeroEquivLp κ) (g (japInvCLM κ (wembCLM κ f)))
        = japInvCLM κ (wembCLM κ f) := by
      change (finiteHsZeroEquivLp κ) ((finiteHsZeroEquivLp κ).symm (japInvCLM κ (wembCLM κ f))) = _
      rw [(finiteHsZeroEquivLp κ).apply_symm_apply]
    have h1 := congrFun (congrArg (fun z : lp (fun _ : κ × ℤ => ℂ) 2 => (z : κ × ℤ → ℂ)) hgg) p
    have h2 := finiteHsZeroEquivLp_comp_inclusion (κ := κ) f p
    -- h1 : (E0 (g (...))) p = (japInvCLM ...) p  ; h2 : (E0 (incl f)) p = (japInvCLM ...) p
    show (finiteHsZeroEquivLp κ (finiteHsInclusion (by norm_num : (0:ℝ) ≤ 1) f) : κ × ℤ → ℂ) p
      = (finiteHsZeroEquivLp κ (g (japInvCLM κ (wembCLM κ f))) : κ × ℤ → ℂ) p
    rw [h2, ← h1]
  rw [hfun]
  exact hcomp

/-- The compact inclusion restricted to the genuine real Fourier carriers. -/
theorem isCompactOperator_conjugateSymmetricFiniteHsInclusion :
    IsCompactOperator
      ((conjugateSymmetricFiniteHsInclusion (κ := κ) (by norm_num : (0:ℝ) ≤ 1)
          : ConjugateSymmetricFiniteHs κ 1 →L[ℝ] ConjugateSymmetricFiniteHs κ 0)
        : ConjugateSymmetricFiniteHs κ 1 → ConjugateSymmetricFiniteHs κ 0) := by
  have hbase : IsCompactOperator
      (⇑(finiteHsInclusion (κ := κ) (by norm_num : (0:ℝ) ≤ 1))
        ∘ ⇑(conjugateSymmetricSubmodule (κ := κ) (s := (1 : ℝ))).subtypeL) :=
    (isCompactOperator_finiteHsInclusion).comp_clm _
  have hcod := hbase.codRestrict (V := conjugateSymmetricSubmodule (κ := κ) (s := (0 : ℝ)))
    (fun x ↦ conjugateSymmetricFiniteHsInclusion_mem (by norm_num : (0:ℝ) ≤ 1) x)
    isClosed_conjugateSymmetricSubmodule
  exact hcod

end SteklovLean.BoundaryCircle

/-! ## 5. Compactness of the abstract emb field and the actual boundary carrier -/

namespace SteklovLean.BoundaryCircle

variable {B32 B12 V H κ : Type*}
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Finite κ] [DecidableEq κ] [Nonempty κ]

/-- **The exact emb field of every Fourier-equivalence package is a compact operator.**  This is
the Rellich–Kondrachov input `emb : H¹(∂Σ) ↪ L²(∂Σ)` (ledger row 22) transported to the actual
boundary carrier by the *same* package that supplies row 21's `emb`; no `H¹`/`L²` identification is
assumed here beyond that package. -/
theorem isCompactOperator_paper1EmbField
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    IsCompactOperator ((paper1EmbField h : V →L[ℝ] H) : V → H) := by
  have hc := isCompactOperator_conjugateSymmetricFiniteHsInclusion (κ := κ)
  have h1 := hc.comp_clm h.v1.toContinuousLinearMap
  have h2 := h1.clm_comp h.h0.symm.toContinuousLinearMap
  have hfun : ((paper1EmbField h : V →L[ℝ] H) : V → H)
      = ⇑h.h0.symm.toContinuousLinearMap
          ∘ (⇑(conjugateSymmetricFiniteHsInclusion (κ := κ) (by norm_num : (0:ℝ) ≤ 1))
              ∘ ⇑h.v1.toContinuousLinearMap) := by
    simp only [paper1EmbField, ContinuousLinearMap.coe_comp]
  rw [hfun]
  exact h2

end SteklovLean.BoundaryCircle

namespace SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

open SteklovLean.BoundaryRealL2

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-- **The genuine boundary Rellich embedding `emb : H¹(∂Σ) ↪ L²(∂Σ)` is a compact operator** on the
actual real boundary carrier `BoundaryL2 κ`, with no `H¹`/`L²` identification assumed beyond the
already-constructed real Fourier realisation of `∂Σ` as a finite union of round circles. -/
theorem isCompactOperator_emb :
    IsCompactOperator ((emb (κ := κ) : V1 κ →L[ℝ] BoundaryL2 κ) : V1 κ → BoundaryL2 κ) :=
  isCompactOperator_paper1EmbField (fourierEquivalences κ)

end SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

section AxiomCheck

/-- info: 'SteklovLean.BoundaryCircle.ComplexDiag.isCompactOperator_cdiagCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.ComplexDiag.isCompactOperator_cdiagCLM

/-- info: 'SteklovLean.BoundaryCircle.norm_sq_finiteHs_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.norm_sq_finiteHs_eq_tsum

/-- info: 'SteklovLean.BoundaryCircle.summable_finiteHs_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.summable_finiteHs_weight

/-- info: 'SteklovLean.BoundaryCircle.isCompactOperator_finiteHsInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.isCompactOperator_finiteHsInclusion

/-- info: 'SteklovLean.BoundaryCircle.isCompactOperator_conjugateSymmetricFiniteHsInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.isCompactOperator_conjugateSymmetricFiniteHsInclusion

/-- info: 'SteklovLean.BoundaryCircle.isCompactOperator_paper1EmbField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.isCompactOperator_paper1EmbField

/-- info: 'SteklovLean.BoundaryCircle.ActualBoundarySobolevScale.isCompactOperator_emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.ActualBoundarySobolevScale.isCompactOperator_emb

end AxiomCheck
