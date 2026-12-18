module

public import SteklovLean.WeakW12CutoffEstimates
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

/-! # Weighted cutoff errors for arbitrary finite L2 representatives
Only a.e. measurability of the weak input is used. The shifted weighted
gradient term is paid for by the original value slot, with finite norms proved.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace SteklovLean.WeakW12WeightedLimits
open GenuineWeakW22 SteklovLean.Pointwise WeakW12CutoffEstimates

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Dominated convergence of finite L2 errors needs only the actual a.e.
measurability of the representatives, on an arbitrary measure space. -/
theorem tendsto_eLpNorm_zero_of_dominated {F : ℕ → X → ℝ} {g : X → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) ν) (hg : MemLp g 2 ν)
    (hb : ∀ n, ∀ᵐ x ∂ν, ‖F n x‖ ≤ ‖g x‖)
    (hz : ∀ᵐ x ∂ν, Tendsto (fun n ↦ F n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (F n) 2 ν) atTop (𝓝 0) := by
  have hi : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂ν) ≠ ⊤ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hg.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofNat] using h.ne
  have ht : Tendsto (fun n ↦ ∫⁻ x, ‖F n x‖ₑ ^ (2 : ℝ) ∂ν) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := ν)
      (F := fun n x ↦ ‖F n x‖ₑ ^ (2 : ℝ)) (f := fun _ ↦ (0 : ℝ≥0∞))
      (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ))
      (fun n ↦ (hF n).enorm.pow_const _) (fun n ↦ ?_) hi (hz.mono fun x hx ↦ ?_)
    · simpa only [lintegral_zero] using h
    · filter_upwards [hb n] with x hx
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      simpa only [enorm_eq_nnnorm, ENNReal.coe_le_coe] using (show ‖F n x‖₊ ≤ ‖g x‖₊ from hx)
    · simpa only [enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
        hx.enorm.ennrpow_const (2 : ℝ)
  have h := ht.ennrpow_const (1 / (2 : ℝ))
  simpa only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hF _), ENNReal.toReal_ofNat,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h

/-- Cutoff value tails of every finite L2 representative have finite norm
at every index and tend to zero. Continuity of the weak scalar is not assumed. -/
theorem cutoff_tail {χ : ℕ → X → ℝ} (hχ : ∀ n, Measurable (χ n))
    (hχ0 : ∀ n x, 0 ≤ χ n x) (hχ1 : ∀ n x, χ n x ≤ 1)
    (hχlim : ∀ x, Tendsto (fun n ↦ χ n x) atTop (𝓝 1))
    {f : X → ℝ} (hf : MemLp f 2 ν) :
    (∀ n, MemLp (fun x ↦ (χ n x - 1) * f x) 2 ν) ∧
      Tendsto (fun n ↦ weakLpTerm (fun x ↦ (χ n x - 1) * f x) ν) atTop (𝓝 0) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun x ↦ (χ n x - 1) * f x) ν :=
    ((hχ n).sub measurable_const).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hb (n : ℕ) (x : X) : ‖(χ n x - 1) * f x‖ ≤ ‖f x‖ := by
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hχ0 n x], by linarith [hχ1 n x]⟩
  refine ⟨fun n ↦ hf.of_le (hm n) (Eventually.of_forall (hb n)), ?_⟩
  have hz : ∀ᵐ x ∂ν, Tendsto (fun n ↦ (χ n x - 1) * f x) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro x
    simpa only [sub_self, zero_mul] using
      ((hχlim x).sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const (f x)
  have ht := tendsto_eLpNorm_zero_of_dominated hm hf (fun n ↦ Eventually.of_forall (hb n)) hz
  simpa only [Function.comp_def, weakLpTerm, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal (by simp)).comp ht

/-- The weighted square-integral identity for the original a.e. representative. -/
theorem eLpNorm_two_sq_ae (ν : Measure X) {f : X → ℝ} (hf : AEStronglyMeasurable f ν)
    {w : X → ℝ≥0∞} (hw : Measurable w) :
    (eLpNorm f 2 (ν.withDensity w)) ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (hf.mono_ac (withDensity_absolutelyContinuous _ _)), ← ENNReal.rpow_mul]
  norm_num
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable (hf.enorm.pow_const _)]
  exact lintegral_congr fun x ↦ mul_comm _ _

/-- Multiplication by a coefficient with bounded rho-weighted size transfers
the original value L2 slot to the shifted first slot, for every weak scalar.
Both membership and the real norm bound are derived with a finite RHS. -/
theorem weighted_mul_bound (ν : Measure X) {rho ψ f : X → ℝ} (t : ℝ)
    (hrho : Measurable rho) (hpos : ∀ x, 0 < rho x) (hψ : Measurable ψ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, rho x * ‖ψ x‖ ≤ C)
    (hf : MemLp f 2 (ν.withDensity (wt rho t))) :
    MemLp (fun x ↦ ψ x * f x) 2 (ν.withDensity (wt rho (t + 2))) ∧
      weakLpTerm (fun x ↦ ψ x * f x) (ν.withDensity (wt rho (t + 2))) ≤
        C * weakLpTerm f (ν.withDensity (wt rho t)) := by
  have hac : ν ≪ ν.withDensity (wt rho t) := withDensity_absolutelyContinuous'
    (measurable_wt hrho t).aemeasurable (Eventually.of_forall fun x ↦ (wt_pos (hpos x) t).ne')
  have hfbase := hf.aestronglyMeasurable.mono_ac hac
  have hm : AEStronglyMeasurable (fun x ↦ ψ x * f x) ν := hψ.aestronglyMeasurable.mul hfbase
  have hsq : (eLpNorm (fun x ↦ ψ x * f x) 2 (ν.withDensity (wt rho (t + 2)))) ^ (2 : ℝ) ≤
      (ENNReal.ofReal C * eLpNorm f 2 (ν.withDensity (wt rho t))) ^ (2 : ℝ) := by
    rw [eLpNorm_two_sq_ae ν hm (measurable_wt hrho _),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      eLpNorm_two_sq_ae ν hfbase (measurable_wt hrho _),
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
    apply lintegral_mono
    intro x
    dsimp only
    have hw : wt rho (t + 2) x = wt rho t x * ENNReal.ofReal (rho x) ^ (2 : ℝ) := by
      simp only [wt_apply]
      exact ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr (hpos x)).ne' ENNReal.ofReal_ne_top
    have hk : ‖ψ x‖ₑ * ENNReal.ofReal (rho x) ≤ ENNReal.ofReal C := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [mul_comm] using hb x)
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hw]
    calc
      (‖ψ x‖ₑ ^ (2 : ℝ) * ‖f x‖ₑ ^ (2 : ℝ)) *
          (wt rho t x * ENNReal.ofReal (rho x) ^ (2 : ℝ)) =
          (‖ψ x‖ₑ * ENNReal.ofReal (rho x)) ^ (2 : ℝ) *
            (‖f x‖ₑ ^ (2 : ℝ) * wt rho t x) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        ac_rfl
      _ ≤ ENNReal.ofReal C ^ (2 : ℝ) * (‖f x‖ₑ ^ (2 : ℝ) * wt rho t x) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hk (by norm_num)) le_rfl
  have hn := (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq
  have hfin : ENNReal.ofReal C * eLpNorm f 2 (ν.withDensity (wt rho t)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top
  refine ⟨memLp_iff.mpr (hn.trans_lt hfin.lt_top), ?_⟩
  have h := ENNReal.toReal_mono hfin hn
  simpa only [weakLpTerm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using h

/-- A vanishing rho-weighted coefficient makes the actual shifted error
vanish in norm for every input in the original value slot. -/
theorem tendsto_weighted_mul_zero (ν : Measure X) {rho : X → ℝ} (t : ℝ)
    (hrho : Measurable rho) (hpos : ∀ x, 0 < rho x)
    {ψ : ℕ → X → ℝ} (hψ : ∀ n, Measurable (ψ n)) {C : ℕ → ℝ}
    (hC : ∀ n, 0 ≤ C n) (hb : ∀ n x, rho x * ‖ψ n x‖ ≤ C n)
    (hlim : Tendsto C atTop (𝓝 0)) {f : X → ℝ}
    (hf : MemLp f 2 (ν.withDensity (wt rho t))) :
    (∀ n, MemLp (fun x ↦ ψ n x * f x) 2 (ν.withDensity (wt rho (t + 2)))) ∧
      Tendsto (fun n ↦ weakLpTerm (fun x ↦ ψ n x * f x)
        (ν.withDensity (wt rho (t + 2)))) atTop (𝓝 0) := by
  have h n := weighted_mul_bound ν t hrho hpos (hψ n) (hC n) (hb n) hf
  refine ⟨fun n ↦ (h n).1, squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ (h n).2) ?_⟩
  simpa only [zero_mul] using hlim.mul_const (weakLpTerm f (ν.withDensity (wt rho t)))

end SteklovLean.WeakW12WeightedLimits

/-- info: 'SteklovLean.WeakW12WeightedLimits.tendsto_eLpNorm_zero_of_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12WeightedLimits.tendsto_eLpNorm_zero_of_dominated

/-- info: 'SteklovLean.WeakW12WeightedLimits.cutoff_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12WeightedLimits.cutoff_tail

/-- info: 'SteklovLean.WeakW12WeightedLimits.eLpNorm_two_sq_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12WeightedLimits.eLpNorm_two_sq_ae

/-- info: 'SteklovLean.WeakW12WeightedLimits.weighted_mul_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12WeightedLimits.weighted_mul_bound

/-- info: 'SteklovLean.WeakW12WeightedLimits.tendsto_weighted_mul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12WeightedLimits.tendsto_weighted_mul_zero
