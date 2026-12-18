module

public import SteklovLean.SobolevCompactMultiplier
public import SteklovLean.HarmonicCutoffLocalization

@[expose] public section

/-! # Every compact localization of an original weak harmonic graph has all orders

Nested actual cutoffs keep the outer Laplacian source away from the inner
support. The argument never assumes a globally harmonic L2 distribution.
-/
noncomputable section
open TemperedDistribution MeasureTheory Set Filter
open scoped ContDiff SchwartzMap LineDeriv Laplacian Topology BigOperators
namespace SteklovLean.HarmonicCutoffAllOrders
open ModelLocalizationLeibniz CatenoidSobolevMultiplierOrderGain SobolevCompactMultiplier
open WeakDeriv CompactWeakSchwartz HarmonicCutoffLocalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A vanishing localized Laplacian gains one order beyond the outer field. -/
theorem localized_gain (n : ℕ) {χ : E → ℂ} (hc : HasCompactSupport χ)
    (hs : ContDiff ℝ ∞ χ) {f : 𝓢'(E, ℂ)} (hf : MemSobolev ((n : ℝ) + 1) 2 f)
    (hz : smulLeftCLM ℂ χ (Δ f) = 0) :
    MemSobolev ((n : ℝ) + 2) 2 (smulLeftCLM ℂ χ f) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have hf0 : MemSobolev (n : ℝ) 2 f := hf.mono (by linarith)
  have h0 := memSobolev_mul n hc hs hf0
  have hΔ : MemSobolev (n : ℝ) 2 (Δ (smulLeftCLM ℂ χ f)) := by
    rw [laplacian_smulLeftCLM hc hs, hz, add_zero]
    have hd2c : HasCompactSupport (fun x ↦ ∑ i, fderiv ℝ
        (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) := by
      have H := HasCompactSupport.finset_sum (s := Finset.univ)
        (f := fun i x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i))
        (fun i _ ↦ hasCompactSupport_fderiv_dir (hasCompactSupport_fderiv_dir hc (b i)) (b i))
      have heq : (∑ i, fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) =
          (fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) := by
        ext x
        exact Finset.sum_apply x Finset.univ _
      rwa [heq] at H
    have hd2s : ContDiff ℝ ∞ (fun x ↦ ∑ i, fderiv ℝ
        (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) :=
      ContDiff.sum fun i _ ↦ contDiff_fderiv_dir (contDiff_fderiv_dir hs (b i)) (b i)
    apply (memSobolev_mul n hd2c hd2s hf0).add
    apply MemSobolev.smul
    apply memSobolev_finset_sum
    intro i _
    apply memSobolev_mul n (hasCompactSupport_fderiv_dir hc (b i)) (contDiff_fderiv_dir hs (b i))
    simpa only [add_sub_cancel_right] using hf.lineDerivOp (m := b i)
  simpa only [add_comm (2 : ℝ)] using Elliptic.memSobolev_of_laplacian h0 hΔ

private theorem localized_source_zero {ψ q : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hq : MemLp q 2 (volume : Measure E)) (hz : ∀ x ∈ tsupport ψ, q x = 0) :
    smulLeftCLM ℂ (fun x ↦ (ψ x : ℂ)) (complexDistribution hq) = 0 := by
  have ht : (fun x ↦ (ψ x : ℂ)).HasTemperateGrowth := (hψc.comp_left (g := Complex.ofReal) rfl).hasTemperateGrowth
    (Complex.ofRealCLM.contDiff.comp hψ)
  ext φ
  simp only [smulLeftCLM_apply_apply, complexDistribution_apply, zero_apply]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change (SchwartzMap.smulLeftCLM ℂ (fun y ↦ (ψ y : ℂ)) φ) x * (q x : ℂ) = 0
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]
  by_cases hx : x ∈ tsupport ψ
  · simp only [hz x hx, Complex.ofReal_zero, mul_zero]
  · simp only [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul]

/-- Every original compact cutoff has arbitrarily high Sobolev order.
The outer cutoff source is constructed from the actual weak harmonic graph. -/
theorem cutoff_order (n : ℕ) (b : OrthonormalBasis (Fin 2) ℝ E)
    {ψ f : E → ℝ} {g : Fin 2 → E → ℝ} {U : Set E}
    (hU : IsOpen U) (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (g i) (b i) U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (b i)) = 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hf : MemLp (fun x ↦ ψ x * f x) 2 (volume : Measure E)) :
    MemSobolev ((n : ℝ) + 2) 2 (complexDistribution hf) := by
  induction n generalizing ψ with
  | zero =>
    obtain ⟨_, _, _, _, _, h2⟩ := HarmonicCutoffH2.cutoff_h2 b hU H hh hψ hψc hψU
    simpa only [Nat.cast_zero, zero_add] using h2
  | succ n ih =>
    obtain ⟨ξ, hξ, hξc, hξU, hξone, _⟩ :=
      SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_open hψc hU hψU
    obtain ⟨hF, _, hQ, _, hΔ, _⟩ := HarmonicCutoffH2.cutoff_h2 b hU H hh hξ hξc hξU
    have houter : MemSobolev (((n + 1 : ℕ) : ℝ) + 1) 2 (complexDistribution hF) := by
      convert ih hξ hξc hξU hF using 1
      push_cast
      ring
    have hzero : smulLeftCLM ℂ (fun x ↦ (ψ x : ℂ)) (Δ (complexDistribution hF)) = 0 := by
      rw [hΔ]
      apply localized_source_zero hψ hψc hQ
      intro x hx
      exact source_eq_zero_of_eventually_one b (eventually_nhdsSet_iff_forall.mp hξone x hx)
    have hhigh := localized_gain (n + 1) (hψc.comp_left (g := Complex.ofReal) rfl)
      (Complex.ofRealCLM.contDiff.comp hψ) houter hzero
    have heq : (fun x ↦ ψ x * (ξ x * f x)) = (fun x ↦ ψ x * f x) := by
      funext x
      by_cases hx : x ∈ tsupport ψ
      · rw [hξone.self_of_nhdsSet x hx, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
    have hp : MemLp (fun x ↦ ψ x * (ξ x * f x)) 2 volume := by rwa [heq]
    change MemSobolev (((n + 1 : ℕ) : ℝ) + 2) 2
      (smulLeftCLM ℂ (fun x ↦ (ψ x : ℂ)) (complexDistribution hF)) at hhigh
    rw [smul_complexDistribution hψ hψc hF hp] at hhigh
    have hd : complexDistribution hp = complexDistribution hf := by
      ext φ
      simp only [complexDistribution_apply]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ congrArg (fun r : ℝ ↦ φ x * (r : ℂ)) (congrFun heq x)
    rwa [hd] at hhigh

end SteklovLean.HarmonicCutoffAllOrders

/-- info: 'SteklovLean.HarmonicCutoffAllOrders.localized_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicCutoffAllOrders.localized_gain

/-- info: 'SteklovLean.HarmonicCutoffAllOrders.cutoff_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicCutoffAllOrders.cutoff_order
