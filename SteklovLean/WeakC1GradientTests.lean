module

public import SteklovLean.WeakC1Tests

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal BigOperators
namespace SteklovLean.WeakC1GradientTests
open WeakDeriv EuclideanClosable HalfSpaceGreenDensityTransfer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A homogeneous gradient identity on C2 tests extends to C1 tests by actual
compactly supported smooth approximation and local L2 control of each field. -/
theorem gradient_identity {g : Fin 2 → E → ℝ} {v : Fin 2 → E} {U : Set E}
    (hU : IsOpen U)
    (hg : ∀ K : Set E, IsCompact K → K ⊆ U → ∀ i, MemLp (g i) 2 (μ.restrict K))
    (H : ∀ ψ : E → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ x, ∑ i, g i x * fderiv ℝ ψ x (v i) ∂μ) = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x ↦ ∑ i, g i x * fderiv ℝ φ x (v i)) μ ∧
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (v i) ∂μ) = 0 := by
  obtain ⟨K, hK, hKU, hφK, s, hs, _, hfirst⟩ :=
    WeakC1TestApprox.exists_approx μ hφ hφc hU hφU
  have hsc (n : ℕ) : HasCompactSupport (s n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs n).2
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
  have hcomp (i : Fin 2) : Tendsto
      (fun n ↦ ∫ x, g i x * fderiv ℝ (s n) x (v i) ∂μ) atTop
      (𝓝 (∫ x, g i x * fderiv ℝ φ x (v i) ∂μ)) := by
    have hd (n : ℕ) : MemLp (fun x ↦ fderiv ℝ (s n) x (v i)) 2 (μ.restrict K) :=
      ((contDiff_fderiv_apply (hs n).1 (v i)).continuous.memLp_of_hasCompactSupport (μ := μ)
        (hasCompactSupport_fderiv_apply (hsc n) (v i))).restrict K
    have hdφ := (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const :
      Continuous (fun x ↦ fderiv ℝ φ x (v i))).memLp_of_hasCompactSupport (μ := μ) (p := 2)
        (hasCompactSupport_fderiv_apply hφc (v i))).restrict K
    have hl := integral_mul_tendsto (hg K hK hKU i) hd hdφ (hrestrict (hfirst (v i)))
    rw [hre (g i) _ ((tsupport_fderiv_apply_subset (v i)).trans hφK)] at hl
    exact hl.congr (fun n ↦ hre (g i) _ ((tsupport_fderiv_apply_subset (v i)).trans (hs n).2))
  have hp (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hψK : tsupport ψ ⊆ K) :
      Integrable (fun x ↦ ∑ i, g i x * fderiv ℝ ψ x (v i)) μ ∧
      (∫ x, ∑ i, g i x * fderiv ℝ ψ x (v i) ∂μ) =
        (∫ x, g 0 x * fderiv ℝ ψ x (v 0) ∂μ) + (∫ x, g 1 x * fderiv ℝ ψ x (v 1) ∂μ) := by
    have hi i := WeakC1Tests.integrable_mul_fderiv_test (v i) (hg K hK hKU i) hψ hc hψK
    simp only [Fin.sum_univ_two]
    exact ⟨(hi 0).add (hi 1), integral_add (hi 0) (hi 1)⟩
  refine ⟨(hp φ hφ hφc hφK).1, ?_⟩
  rw [(hp φ hφ hφc hφK).2]
  have ht := (hcomp 0).add (hcomp 1)
  have hzero (n : ℕ) :
      (∫ x, g 0 x * fderiv ℝ (s n) x (v 0) ∂μ) +
        (∫ x, g 1 x * fderiv ℝ (s n) x (v 1) ∂μ) = 0 := by
    rw [← (hp (s n) ((hs n).1.of_le (by simp)) (hsc n) (hs n).2).2]
    exact H (s n) ((hs n).1.of_le (by simp)) (hsc n) ((hs n).2.trans hKU)
  have hz := ht.congr hzero
  exact tendsto_nhds_unique hz tendsto_const_nhds

/-- An inhomogeneous local divergence identity extends from smooth tests to
compact `C¹` tests when the flux components and the source are `L²` on every
compact subset of the open test domain. -/
theorem divergence_identity
    {g : Fin 2 → E → ℝ} {ρ : E → ℝ} {v : Fin 2 → E} {U : Set E}
    (hU : IsOpen U)
    (hg : ∀ K : Set E, IsCompact K → K ⊆ U →
      ∀ i, MemLp (g i) 2 (μ.restrict K))
    (hρ : ∀ K : Set E, IsCompact K → K ⊆ U →
      MemLp ρ 2 (μ.restrict K))
    (H : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      (∫ x, ∑ i, g i x * fderiv ℝ ψ x (v i) ∂μ) =
        ∫ x, ρ x * ψ x ∂μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x ↦ ∑ i, g i x * fderiv ℝ φ x (v i)) μ ∧
    Integrable (fun x ↦ ρ x * φ x) μ ∧
    (∫ x, ∑ i, g i x * fderiv ℝ φ x (v i) ∂μ) =
      ∫ x, ρ x * φ x ∂μ := by
  obtain ⟨K, hK, hKU, hφK, s, hs, hval, hfirst⟩ :=
    WeakC1TestApprox.exists_approx μ hφ hφc hU hφU
  have hsc (n : ℕ) : HasCompactSupport (s n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs n).2
  have hrestrict {a : ℕ → E → ℝ}
      (ha : Tendsto (fun n ↦ eLpNorm (a n) 2 μ) atTop (𝓝 0)) :
      Tendsto (fun n ↦ (eLpNorm (a n) 2 (μ.restrict K)).toReal)
        atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ eLpNorm (a n) 2 (μ.restrict K))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
        (fun _ ↦ bot_le) (fun n ↦ eLpNorm_restrict_le (a n) _ _ _)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp)).comp ht
  have hre (q ψ : E → ℝ) (hψK : tsupport ψ ⊆ K) :
      (∫ x, ψ x * q x ∂μ.restrict K) = ∫ x, q x * ψ x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ ?_)]
    · exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hψK h)), zero_mul]
  have hcomp (i : Fin 2) : Tendsto
      (fun n ↦ ∫ x, g i x * fderiv ℝ (s n) x (v i) ∂μ) atTop
      (𝓝 (∫ x, g i x * fderiv ℝ φ x (v i) ∂μ)) := by
    have hd (n : ℕ) : MemLp (fun x ↦ fderiv ℝ (s n) x (v i)) 2
        (μ.restrict K) :=
      ((contDiff_fderiv_apply (hs n).1 (v i)).continuous.memLp_of_hasCompactSupport
        (μ := μ) (hasCompactSupport_fderiv_apply (hsc n) (v i))).restrict K
    have hdφ := (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const :
      Continuous (fun x ↦ fderiv ℝ φ x (v i))).memLp_of_hasCompactSupport
        (μ := μ) (p := 2) (hasCompactSupport_fderiv_apply hφc (v i))).restrict K
    have hl := integral_mul_tendsto (hg K hK hKU i) hd hdφ
      (hrestrict (hfirst (v i)))
    rw [hre (g i) _ ((tsupport_fderiv_apply_subset (v i)).trans hφK)] at hl
    exact hl.congr fun n ↦
      hre (g i) _ ((tsupport_fderiv_apply_subset (v i)).trans (hs n).2)
  have hsourceComp : Tendsto
      (fun n ↦ ∫ x, ρ x * s n x ∂μ) atTop
      (𝓝 (∫ x, ρ x * φ x ∂μ)) := by
    have hsLp (n : ℕ) : MemLp (s n) 2 (μ.restrict K) :=
      ((hs n).1.continuous.memLp_of_hasCompactSupport (μ := μ) (hsc n)).restrict K
    have hφLp := (hφ.continuous.memLp_of_hasCompactSupport
      (μ := μ) (p := 2) hφc).restrict K
    have hr := integral_mul_tendsto (hρ K hK hKU) hsLp hφLp
      (hrestrict hval)
    rw [hre ρ φ hφK] at hr
    exact hr.congr fun n ↦ hre ρ (s n) (hs n).2
  have hp (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ)
      (hc : HasCompactSupport ψ) (hψK : tsupport ψ ⊆ K) :
      Integrable (fun x ↦ ∑ i, g i x * fderiv ℝ ψ x (v i)) μ ∧
      (∫ x, ∑ i, g i x * fderiv ℝ ψ x (v i) ∂μ) =
        (∫ x, g 0 x * fderiv ℝ ψ x (v 0) ∂μ) +
          ∫ x, g 1 x * fderiv ℝ ψ x (v 1) ∂μ := by
    have hi i := WeakC1Tests.integrable_mul_fderiv_test
      (v i) (hg K hK hKU i) hψ hc hψK
    simp only [Fin.sum_univ_two]
    exact ⟨(hi 0).add (hi 1), integral_add (hi 0) (hi 1)⟩
  have hright : Integrable (fun x ↦ ρ x * φ x) μ :=
    integrable_mul_test_of_memLp_restrict (hρ K hK hKU)
      hφ.continuous hφc hφK
  refine ⟨(hp φ hφ hφc hφK).1, hright, ?_⟩
  rw [(hp φ hφ hφc hφK).2]
  have hleftT := (hcomp 0).add (hcomp 1)
  have heq (n : ℕ) :
      (∫ x, g 0 x * fderiv ℝ (s n) x (v 0) ∂μ) +
        (∫ x, g 1 x * fderiv ℝ (s n) x (v 1) ∂μ) =
          ∫ x, ρ x * s n x ∂μ := by
    rw [← (hp (s n) ((hs n).1.of_le (by simp)) (hsc n) (hs n).2).2]
    exact H (s n) (hs n).1 (hsc n) ((hs n).2.trans hKU)
  exact tendsto_nhds_unique hleftT (hsourceComp.congr fun n ↦ (heq n).symm)

end SteklovLean.WeakC1GradientTests

/-- info: 'SteklovLean.WeakC1GradientTests.gradient_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1GradientTests.gradient_identity

/-- info: 'SteklovLean.WeakC1GradientTests.divergence_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1GradientTests.divergence_identity
