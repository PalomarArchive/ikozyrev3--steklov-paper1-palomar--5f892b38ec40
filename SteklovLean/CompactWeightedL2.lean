module

public import SteklovLean.WeakW12ScalarClasses

@[expose] public section

/-! # Local physical L² control from the original positive weights

Every compact set admits one measure comparison constant, chosen before all
functions. The result applies to arbitrary a.e. representatives and every real
weight exponent; it makes no assertion of an unweighted global inclusion.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SteklovLean.CompactWeightedL2
open GenuineWeakW22 SteklovLean.Pointwise

/-- The real L² Cauchy--Schwarz estimate for arbitrary a.e. representatives. -/
theorem integral_mul_le_terms {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {f g : Y → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (∫ p, f p * g p ∂ν) ≤ weakLpTerm f ν * weakLpTerm g ν := by
  have he : (∫ p, f p * g p ∂ν) = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    simp only [Real.inner_apply]
    exact integral_congr_ae ((hf.coeFn_toLp.mul hg.coeFn_toLp).symm)
  rw [he]
  have hn := norm_inner_le_norm (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  rw [Real.norm_eq_abs] at hn
  have h := (le_abs_self (inner ℝ (hf.toLp f) (hg.toLp g))).trans hn
  simpa only [Lp.norm_toLp, weakLpTerm] using h

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]

/-- Compactness and strict positivity compare physical area to the old weighted measure. -/
theorem exists_measure_bound (ν : Measure Y) {rho : Y → ℝ}
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (s : ℝ)
    {K : Set Y} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ν.restrict K ≤ ENNReal.ofReal C • ν.withDensity (wt rho s) := by
  have hc : Continuous (fun p ↦ rho p ^ (-s)) :=
    hrho.rpow_const (fun p ↦ Or.inl (hpos p).ne')
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  let C := |B| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hpt (p : Y) (hp : p ∈ K) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C * wt rho s p := by
    have hb : rho p ^ (-s) ≤ C := by
      have h := hB p hp
      have hb : |rho p ^ (-s)| ≤ B := by simpa only [Real.norm_eq_abs] using h
      dsimp [C]
      exact (le_abs_self _).trans (hb.trans (by linarith [le_abs_self B]))
    have hinv : rho p ^ (-s) * rho p ^ s = 1 := by
      rw [← Real.rpow_add (hpos p), neg_add_cancel, Real.rpow_zero]
    have hm : 1 ≤ C * rho p ^ s := by
      rw [← hinv]
      exact mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos (hpos p) s).le
    rw [wt_eq_ofReal_rpow (hpos p), ← ENNReal.ofReal_mul hC.le]
    exact_mod_cast ENNReal.ofReal_le_ofReal hm
  refine ⟨C, hC, ?_⟩
  rw [← withDensity_indicator_one hK.measurableSet,
    ← withDensity_smul (ENNReal.ofReal C) (measurable_wt hrho.measurable s)]
  apply withDensity_mono (Eventually.of_forall fun p ↦ ?_)
  by_cases hp : p ∈ K
  · simpa only [indicator_of_mem hp, Pi.one_apply, Pi.smul_apply, smul_eq_mul] using hpt p hp
  · simp only [indicator_of_notMem hp, zero_le]

/-- One constant controls the physical L² norm of every weighted scalar on this compact. -/
theorem exists_norm_bound (ν : Measure Y) {rho : Y → ℝ}
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (s : ℝ)
    {K : Set Y} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : Y → ℝ,
      MemLp f 2 (ν.withDensity (wt rho s)) →
      MemLp f 2 (ν.restrict K) ∧
        weakLpTerm f (ν.restrict K) ≤ B * weakLpTerm f (ν.withDensity (wt rho s)) := by
  obtain ⟨C, hC, hm⟩ := exists_measure_bound ν hrho hpos s hK
  let c : ℝ≥0∞ := (ENNReal.ofReal C) ^ ((1 / (2 : ℝ≥0∞)).toReal)
  have hct : c ≠ ⊤ := by dsimp [c]; finiteness
  refine ⟨c.toReal + 1, by positivity, fun f hf ↦ ⟨hf.of_measure_le_smul (by finiteness) hm, ?_⟩⟩
  have hn : eLpNorm f 2 (ν.restrict K) ≤ c * eLpNorm f 2 (ν.withDensity (wt rho s)) :=
    eLpNorm_le_of_measure_le_smul hm
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hct hf.eLpNorm_ne_top) hn
  rw [ENNReal.toReal_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)

end SteklovLean.CompactWeightedL2

/-- info: 'SteklovLean.CompactWeightedL2.integral_mul_le_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeightedL2.integral_mul_le_terms

/-- info: 'SteklovLean.CompactWeightedL2.exists_measure_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeightedL2.exists_measure_bound

/-- info: 'SteklovLean.CompactWeightedL2.exists_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeightedL2.exists_norm_bound
