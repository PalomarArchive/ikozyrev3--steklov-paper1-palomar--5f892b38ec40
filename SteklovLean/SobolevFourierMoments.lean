module

public import SteklovLean.ModelClassicalDerivativeBridge

@[expose] public section

/-! # Fourier moments from arbitrary Sobolev order

The true Fourier representative has a weighted L1 moment of order n whenever
its Sobolev order exceeds n plus half the dimension.
-/
noncomputable section
open TemperedDistribution FourierTransform MeasureTheory Real VectorFourier
open scoped Real SchwartzMap BoundedContinuousFunction ContDiff
namespace SteklovLean.SobolevFourierMoments

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Sobolev regularity gives the actual L1 Fourier representative and its
weighted norm moment of any prescribed natural order. -/
theorem exists_fourierRep_moment (n : ℕ) {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (hsn : (Module.finrank ℝ E : ℝ) < 2 * (s - (n : ℝ))) {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) :
    ∃ v : Lp F 1 (volume : Measure E), 𝓕 f = (v : 𝓢'(E, F)) ∧
      Integrable (fun ξ => ‖ξ‖ ^ n * ‖(v : E → F) ξ‖) := by
  obtain ⟨u, hu⟩ := memSobolev_iff_exists_smulLeftCLM_fourier.mp hf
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
    ring_nf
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
  · -- Integrability of `ξ ↦ ‖ξ‖ ^ n * ‖v ξ‖`.
    have hwpos : MemLp (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (((n : ℝ) - s) / 2)) 2 (volume : Measure E) := by
      have hm : AEStronglyMeasurable (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (((n : ℝ) - s) / 2)) volume := by
        have : (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (((n : ℝ) - s) / 2)).HasTemperateGrowth := by fun_prop
        exact this.1.continuous.aestronglyMeasurable
      change eLpNorm _ 2 volume < ⊤
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hm]
      suffices h : ∫⁻ a : E, ENNReal.ofReal ‖(1 + ‖a‖ ^ 2) ^ ((n : ℝ) - s)‖ < ⊤ from by
        norm_cast
        simp_rw [ofReal_norm] at h
        simp_rw [← enorm_pow]
        convert h
        rw [← Real.rpow_mul_natCast (by positivity)]
        simp
      have hint : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(2 * (s - (n : ℝ))) / 2)) :=
        integrable_rpow_neg_one_add_norm_sq hsn
      apply (hint.congr _).lintegral_lt_top
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_eq_self.mpr (by positivity)]
      congr 1
      ring_nf
    have huL2 : MemLp (fun x : E ↦ ‖(u : E → F) x‖) 2 (volume : Measure E) := by
      have := (Lp.memLp u).norm
      simpa using this
    have hprod : Integrable
        (fun ξ => (1 + ‖ξ‖ ^ 2) ^ (((n : ℝ) - s) / 2) * ‖(u : E → F) ξ‖) (volume : Measure E) :=
      hwpos.integrable_mul huL2
    apply hprod.mono' ?_ ?_
    · -- measurability of `ξ ↦ ‖ξ‖ ^ n * ‖v ξ‖`
      exact ((continuous_norm.pow n).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (hwc.toLp _ • u)).norm)
    · -- pointwise bound
      have hb : ∀ x : E, ‖x‖ ^ n * (1 + ‖x‖ ^ 2) ^ (-s / 2) ≤ (1 + ‖x‖ ^ 2) ^ (((n : ℝ) - s) / 2) := by
        intro x
        have hnorm_one : ‖x‖ ≤ (1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
          have heq : ‖x‖ = (‖x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
            norm_num
          rw [heq]
          exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg x]) (by norm_num)
        have hnorm_le : ‖x‖ ^ n ≤ (1 + ‖x‖ ^ 2) ^ ((n : ℝ) / 2) := by
          have h := pow_le_pow_left₀ (norm_nonneg x) hnorm_one n
          rw [← Real.rpow_mul_natCast (by positivity)] at h
          convert h using 1
          congr 1
          ring_nf
        calc ‖x‖ ^ n * (1 + ‖x‖ ^ 2) ^ (-s / 2)
            ≤ (1 + ‖x‖ ^ 2) ^ ((n : ℝ) / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
              mul_le_mul_of_nonneg_right hnorm_le (Real.rpow_nonneg (by positivity) _)
          _ = (1 + ‖x‖ ^ 2) ^ (((n : ℝ) - s) / 2) := by
              rw [← Real.rpow_add (by positivity)]; ring_nf
      filter_upwards [Lp.coeFn_lpSMul (r := 1) (hwc.toLp _) u, hwc.coeFn_toLp] with x hg hg'
      have hvx : ‖((hwc.toLp _ • u : Lp F 1 (volume : Measure E)) : E → F) x‖
          = (1 + ‖x‖ ^ 2) ^ (-s / 2) * ‖(u : E → F) x‖ := by
        rw [hg, Pi.smul_apply', hg', norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hvx, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb (x := x)) (norm_nonneg _)


end SteklovLean.SobolevFourierMoments

/-- info: 'SteklovLean.SobolevFourierMoments.exists_fourierRep_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SobolevFourierMoments.exists_fourierRep_moment
