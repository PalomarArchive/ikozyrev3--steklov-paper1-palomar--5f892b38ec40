module

public import SteklovLean.WeakW12FieldLimits

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace SteklovLean.CovectorEvaluationLimit
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  {F : X → Type*} [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℝ (F x)]

/-- Evaluation on a bounded measurable component transfers intrinsic L2 control
without requiring a measurable structure on the total cotangent bundle. -/
theorem bound (G : ∀ x, F x →L[ℝ] ℝ) (v : ∀ x, F x)
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ C)
    (hG : MemLp (fun x ↦ ‖G x‖) 2 μ)
    (hm : AEStronglyMeasurable (fun x ↦ G x (v x)) μ) :
    MemLp (fun x ↦ G x (v x)) 2 μ ∧
      (eLpNorm (fun x ↦ G x (v x)) 2 μ).toReal ≤
        C * (eLpNorm (fun x ↦ ‖G x‖) 2 μ).toReal := by
  have hb : ∀ᵐ x ∂μ, ‖G x (v x)‖ ≤ C * ‖G x‖ := hv.mono fun x hx ↦
    ((G x).le_opNorm (v x)).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hd : MemLp (fun x ↦ C * ‖G x‖) 2 μ := hG.const_mul C
  have hmem := hd.of_le hm (hb.mono (fun x hx ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (norm_nonneg _))] using hx))
  refine ⟨hmem, ?_⟩
  have h := ENNReal.toReal_mono hd.eLpNorm_ne_top (eLpNorm_mono_ae_real hm hb)
  have he : eLpNorm (fun x ↦ C * ‖G x‖) 2 μ =
      ENNReal.ofReal C * eLpNorm (fun x ↦ ‖G x‖) 2 μ := by
    change eLpNorm (C • (fun x ↦ ‖G x‖)) 2 μ = _
    simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg hC] using
      (eLpNorm_const_smul C (fun x ↦ ‖G x‖) (p := 2) (μ := μ))
  rw [he, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h
  exact h

/-- An ae convergent subsequence supplies measurability of the limiting
component; global intrinsic L2 convergence supplies component L2 convergence. -/
theorem tendsto (A : ℕ → ∀ x, F x →L[ℝ] ℝ) (G : ∀ x, F x →L[ℝ] ℝ)
    (v : ∀ x, F x) {C : ℝ} (hC : 0 ≤ C) (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ C)
    (hm : ∀ n, AEStronglyMeasurable (fun x ↦ A n x (v x)) μ)
    (hG : MemLp (fun x ↦ ‖G x‖) 2 μ)
    (hd : ∀ n, MemLp (fun x ↦ ‖A n x - G x‖) 2 μ)
    {a : ℕ → ℕ}
    (ha : ∀ᵐ x ∂μ, Tendsto (fun k ↦ A (a k) x) atTop (𝓝 (G x)))
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖A n x - G x‖) 2 μ).toReal) atTop (𝓝 0)) :
    MemLp (fun x ↦ G x (v x)) 2 μ ∧
      (∀ n, MemLp (fun x ↦ A n x (v x) - G x (v x)) 2 μ) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ A n x (v x) - G x (v x)) 2 μ).toReal)
        atTop (𝓝 0) := by
  have he (x : X) : Continuous (fun L : F x →L[ℝ] ℝ ↦ L (v x)) :=
    continuous_id.clm_apply continuous_const
  have hg : AEStronglyMeasurable (fun x ↦ G x (v x)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ hm (a k))
      (ha.mono (fun x hx ↦ ((he x).tendsto (G x)).comp hx))
  have H (n : ℕ) := bound μ (fun x ↦ A n x - G x) v hC hv (hd n) ((hm n).sub hg)
  refine ⟨(bound μ G v hC hv hG hg).1, fun n ↦ (H n).1, ?_⟩
  have hzero := ht.const_mul C
  simp only [mul_zero] at hzero
  exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ (H n).2) hzero

end SteklovLean.CovectorEvaluationLimit

/-- info: 'SteklovLean.CovectorEvaluationLimit.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovectorEvaluationLimit.bound

/-- info: 'SteklovLean.CovectorEvaluationLimit.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovectorEvaluationLimit.tendsto
