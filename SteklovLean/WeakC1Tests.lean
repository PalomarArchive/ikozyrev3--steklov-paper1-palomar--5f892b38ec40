module

public import SteklovLean.WeakC1TestApprox
public import SteklovLean.HalfSpaceGreenDensityTransfer

@[expose] public section

/-! # The original weak first identity admits compact C1 tests
Both pairings are genuinely integrable. The identity follows from constructed
smooth tests in one compact subset of the original open domain.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal
namespace SteklovLean.WeakC1Tests
open WeakDeriv EuclideanClosable HalfSpaceGreenDensityTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- The derivative pairing with a compact C1 test is integrable using only
the original compact-local L2 value slot. -/
theorem integrable_mul_fderiv_test {f φ : E → ℝ} {K : Set E} (v : E)
    (hf : MemLp f 2 (μ.restrict K)) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφK : tsupport φ ⊆ K) :
    Integrable (fun x ↦ f x * fderiv ℝ φ x v) μ :=
  integrable_mul_test_of_memLp_restrict hf
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hasCompactSupport_fderiv_apply hφc v) ((tsupport_fderiv_apply_subset v).trans hφK)

/-- Every original compact-locally L2 weak identity holds for every compact
C1 test supported in its open domain; the admissible smooth test class is unchanged. -/
theorem weak_identity {f g φ : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (hU : IsOpen U)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    (∫ x, f x * fderiv ℝ φ x v ∂μ) = -(∫ x, g x * φ x ∂μ) := by
  obtain ⟨K, hK, hKU, hφK, s, hs, hval, hfirst⟩ :=
    WeakC1TestApprox.exists_approx μ hφ hφc hU hφU
  have hsc (n : ℕ) : HasCompactSupport (s n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs n).2
  have hv (n : ℕ) : MemLp (s n) 2 (μ.restrict K) :=
    ((hs n).1.continuous.memLp_of_hasCompactSupport (μ := μ) (hsc n)).restrict K
  have hd (n : ℕ) : MemLp (fun x ↦ fderiv ℝ (s n) x v) 2 (μ.restrict K) :=
    ((contDiff_fderiv_apply (hs n).1 v).continuous.memLp_of_hasCompactSupport (μ := μ)
      (hasCompactSupport_fderiv_apply (hsc n) v)).restrict K
  have hvφ := (hφ.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2) hφc).restrict K
  have hdφ := (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const :
    Continuous (fun x ↦ fderiv ℝ φ x v)).memLp_of_hasCompactSupport (μ := μ) (p := 2)
      (hasCompactSupport_fderiv_apply hφc v)).restrict K
  have hrestrict {a : ℕ → E → ℝ} (ha : Tendsto (fun n ↦ eLpNorm (a n) 2 μ) atTop (𝓝 0)) :
      Tendsto (fun n ↦ (eLpNorm (a n) 2 (μ.restrict K)).toReal) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ eLpNorm (a n) 2 (μ.restrict K)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
        (fun _ ↦ bot_le) (fun n ↦ eLpNorm_restrict_le (a n) _ _ _)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp)).comp ht
  have hre (q ψ : E → ℝ) (hψK : tsupport ψ ⊆ K) :
      (∫ x, ψ x * q x ∂μ.restrict K) = ∫ x, q x * ψ x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ ?_)]
    · exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hψK h)), zero_mul]
  have hl := integral_mul_tendsto (H.2 K hK hKU).1 hd hdφ (hrestrict (hfirst v))
  have hr := integral_mul_tendsto (H.2 K hK hKU).2 hv hvφ (hrestrict hval)
  rw [hre f _ ((tsupport_fderiv_apply_subset v).trans hφK)] at hl
  rw [hre g _ hφK] at hr
  have hl' := hl.congr (fun n ↦ hre f _ ((tsupport_fderiv_apply_subset v).trans (hs n).2))
  have hr' := hr.congr (fun n ↦ hre g _ (hs n).2)
  exact tendsto_nhds_unique hl'
    (hr'.neg.congr (fun n ↦ (H.1 (s n) (hs n).1 (hsc n) ((hs n).2.trans hKU)).symm))

end SteklovLean.WeakC1Tests

/-- info: 'SteklovLean.WeakC1Tests.integrable_mul_fderiv_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1Tests.integrable_mul_fderiv_test

/-- info: 'SteklovLean.WeakC1Tests.weak_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1Tests.weak_identity
