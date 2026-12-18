module

public import SteklovLean.CatenoidSobolevMultiplierOrderGain

@[expose] public section

/-! # Compact smooth multiplication at every natural Sobolev order

The induction uses the true distributional product rule. First derivatives
at order n control the Laplacian at order n-1; ellipticity recovers order n+1.
-/
noncomputable section
open TemperedDistribution MeasureTheory
open scoped ContDiff SchwartzMap LineDeriv Laplacian
namespace SteklovLean.SobolevCompactMultiplier
open ModelLocalizationLeibniz CatenoidSobolevMultiplierOrderGain

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Compact smooth multiplication preserves every natural Sobolev order for
an arbitrary actual tempered distribution, without a harmonicity premise. -/
theorem memSobolev_mul (n : ℕ) {χ : E → ℂ} (hc : HasCompactSupport χ)
    (hs : ContDiff ℝ ∞ χ) {f : 𝓢'(E, F)} (hf : MemSobolev (n : ℝ) 2 f) :
    MemSobolev (n : ℝ) 2 (smulLeftCLM F χ f) := by
  induction n generalizing χ f with
  | zero =>
    simp only [Nat.cast_zero] at hf ⊢
    exact smulLeftCLM_memSobolev_zero hc hs hf
  | succ n ih =>
    classical
    have hf0 : MemSobolev (n : ℝ) 2 f := hf.mono (by push_cast; linarith)
    have h0 : MemSobolev (n : ℝ) 2 (smulLeftCLM F χ f) := ih hc hs hf0
    have hd (m : E) : MemSobolev (n : ℝ) 2 (∂_{m} (smulLeftCLM F χ f)) := by
      rw [lineDerivOp_smulLeftCLM m hc hs]
      have hfm : MemSobolev (n : ℝ) 2 (∂_{m} f) := by
        simpa only [Nat.cast_succ, add_sub_cancel_right] using hf.lineDerivOp (m := m)
      exact (ih (hasCompactSupport_fderiv_dir hc m) (contDiff_fderiv_dir hs m) hf0).add (ih hc hs hfm)
    have hlap : MemSobolev ((n : ℝ) - 1) 2 (Δ (smulLeftCLM F χ f)) := by
      rw [laplacian_eq_sum (stdOrthonormalBasis ℝ E)]
      exact memSobolev_finset_sum _ (fun i _ ↦ (hd (stdOrthonormalBasis ℝ E i)).lineDerivOp)
    have h := Elliptic.memSobolev_of_laplacian (h0.mono (by linarith)) hlap
    convert h using 1
    push_cast
    ring

end SteklovLean.SobolevCompactMultiplier

/-- info: 'SteklovLean.SobolevCompactMultiplier.memSobolev_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SobolevCompactMultiplier.memSobolev_mul
