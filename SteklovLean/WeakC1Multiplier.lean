module

public import SteklovLean.WeakC1Tests
public import SteklovLean.WeakLocalMultiplier

@[expose] public section

/-! # Actual weak Leibniz rule for coefficients C1 only on the open test domain
The original smooth-test weak relation is retained. Compact C1 tests are
justified by constructed smooth approximation, so no second derivative of
the multiplier or strengthened geometric regularity is needed.
-/
noncomputable section
open MeasureTheory Filter Set Function
open scoped Topology ContDiff ENNReal
namespace SteklovLean.WeakC1Multiplier
open WeakDeriv WeakLocalMultiplier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem eventually_zero_outside_tsupport {φ : E → ℝ} {x : E}
    (hx : x ∉ tsupport φ) : φ =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A compact C1 test supported in the open domain makes its local
C1 multiplier globally C1, even when the multiplier is wild outside. -/
theorem contDiff_mul_test {ψ φ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) (hφ : ContDiff ℝ 1 φ) (hφU : tsupport φ ⊆ U) :
    ContDiff ℝ 1 (fun x ↦ ψ x * φ x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hψ.contDiffAt (hU.mem_nhds hx)).mul hφ.contDiffAt
  · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : E ↦ (0 : ℝ))
    filter_upwards [eventually_zero_outside_tsupport (fun ht ↦ hx (hφU ht))] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, mul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The exact first derivative of the admissible test product is valid also
outside the open domain, where the test and its derivative both vanish. -/
theorem fderiv_mul_test {ψ φ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) (hφ : ContDiff ℝ 1 φ) (hφU : tsupport φ ⊆ U)
    (x v : E) :
    fderiv ℝ (fun y ↦ ψ y * φ y) x v =
      ψ x * fderiv ℝ φ x v + fderiv ℝ ψ x v * φ x := by
  by_cases hx : x ∈ U
  · have hmul := ((hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.mul
      (hφ.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (ψ * φ) x v = _
    simpa only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm, Pi.mul_apply] using
      congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hmul.fderiv
  · have hz := eventually_zero_outside_tsupport (fun ht ↦ hx (hφU ht))
    have hpz : (fun y ↦ ψ y * φ y) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hz] with y hy
      simp only [Pi.zero_apply] at hy
      simp only [hy, mul_zero]
    have hφd := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hz
    have hpd := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hpz
    simp only [hpd.fderiv, hφd.fderiv, zero_apply,
      hz.self_of_nhds, Pi.zero_apply, mul_zero, zero_add]

/-- Local C1 multiplication preserves both genuine compact-local L²
slots and proves the weak Leibniz identity on the same open domain. -/
theorem mul_contDiffOn
    {f g ψ : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) :
    HasWeakLineDerivAtOnLocallyL2 μ (fun x ↦ ψ x * f x)
      (fun x ↦ ψ x * g x + f x * fderiv ℝ ψ x v) v U := by
  have hdψ : ContinuousOn (fun x ↦ fderiv ℝ ψ x v) U :=
    (hψ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hlocal (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :=
    memLp_mul_continuousOn_restrict_compact (H.2 K hK hKU).1 hK (hdψ.mono hKU)
  refine ⟨?_, ?_⟩
  · intro φ hφ hφc hφU
    have hf := (H.2 (tsupport φ) hφc hφU).1
    have hg := (H.2 (tsupport φ) hφc hφU).2
    have hpf := memLp_mul_continuousOn_restrict_compact hf hφc
      (hψ.continuousOn.mono hφU)
    have hpg := memLp_mul_continuousOn_restrict_compact hg hφc
      (hψ.continuousOn.mono hφU)
    have hpd : MemLp (fun x ↦ f x * fderiv ℝ ψ x v) 2 (μ.restrict (tsupport φ)) := by
      simpa only [mul_comm] using hlocal (tsupport φ) hφc hφU
    have hi1 := integrable_mul_fderiv_test_of_memLp_restrict v hpf hφ hφc Subset.rfl
    have hi2 := integrable_mul_test_of_memLp_restrict hpd hφ.continuous hφc Subset.rfl
    have hi3 := integrable_mul_test_of_memLp_restrict hpg hφ.continuous hφc Subset.rfl
    have hw := WeakC1Tests.weak_identity H hU
      (contDiff_mul_test hU hψ (hφ.of_le (by simp)) hφU)
      hφc.mul_left (tsupport_mul_subset_right.trans hφU)
    have he : (∫ x, f x * fderiv ℝ (fun y ↦ ψ y * φ y) x v ∂μ) =
        (∫ x, ψ x * f x * fderiv ℝ φ x v ∂μ) +
          ∫ x, f x * fderiv ℝ ψ x v * φ x ∂μ := by
      rw [← integral_add hi1 hi2]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        dsimp only
        rw [fderiv_mul_test hU hψ (hφ.of_le (by simp)) hφU]
        ring
    rw [he] at hw
    have hr : (∫ x, (ψ x * g x + f x * fderiv ℝ ψ x v) * φ x ∂μ) =
        (∫ x, ψ x * g x * φ x ∂μ) + ∫ x, f x * fderiv ℝ ψ x v * φ x ∂μ := by
      rw [← integral_add hi3 hi2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have hc : (∫ x, g x * (ψ x * φ x) ∂μ) = ∫ x, ψ x * g x * φ x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [hc] at hw
    rw [hr]
    linarith [hw]
  · intro K hK hKU
    exact ⟨memLp_mul_continuousOn_restrict_compact (H.2 K hK hKU).1 hK
        (hψ.continuousOn.mono hKU),
      (memLp_mul_continuousOn_restrict_compact (H.2 K hK hKU).2 hK
        (hψ.continuousOn.mono hKU)).add (by simpa only [mul_comm] using hlocal K hK hKU)⟩

end SteklovLean.WeakC1Multiplier

/-- info: 'SteklovLean.WeakC1Multiplier.contDiff_mul_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1Multiplier.contDiff_mul_test

/-- info: 'SteklovLean.WeakC1Multiplier.fderiv_mul_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1Multiplier.fderiv_mul_test

/-- info: 'SteklovLean.WeakC1Multiplier.mul_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1Multiplier.mul_contDiffOn
