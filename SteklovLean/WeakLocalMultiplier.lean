module

public import SteklovLean.WeakDeriv

@[expose] public section

/-! # Weak multiplication by a coefficient smooth only on the test domain

The coefficient need not admit a smooth zero extension across the chart edge.
Multiplying it by a compact test gives a global smooth test. All three
integral pairings follow from actual compact-local L2 membership.
-/
noncomputable section
open MeasureTheory Filter Set Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.WeakLocalMultiplier
open WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

private theorem eventually_zero_outside_tsupport {φ : E → ℝ} {x : E}
    (hx : x ∉ tsupport φ) : φ =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

/-- A multiplier continuous only on the compact set preserves its L² slot. -/
theorem memLp_mul_continuousOn_restrict_compact {f ψ : E → ℝ} {K : Set E}
    (hf : MemLp f 2 (μ.restrict K)) (hK : IsCompact K) (hψ : ContinuousOn ψ K) :
    MemLp (fun x ↦ ψ x * f x) 2 (μ.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ
  have hm : AEStronglyMeasurable ψ (μ.restrict K) :=
    (hψ.aemeasurable hK.measurableSet).aestronglyMeasurable
  have hb : MemLp ψ (⊤ : ℝ≥0∞) (μ.restrict K) :=
    memLp_top_of_bound hm C (ae_restrict_of_forall_mem hK.measurableSet hC)
  have hmul := hf.mul hb (p := 2) (q := (⊤ : ℝ≥0∞)) (r := 2)
  convert hmul using 1
  ext x
  simp only [Pi.mul_apply, mul_comm]

/-- Multiplication by a coefficient continuous on a compact set has a finite quantitative
`L²` bound.  The constant is chosen independently of the `L²` function. -/
theorem exists_norm_toLp_mul_le {ψ : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hψ : ContinuousOn ψ K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : E → ℝ} (hf : MemLp f 2 (μ.restrict K)),
        ‖(memLp_mul_continuousOn_restrict_compact hf hK hψ).toLp
            (fun x ↦ ψ x * f x)‖ ≤ C * ‖hf.toLp f‖ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ
  let C₀ := max C 0
  refine ⟨C₀, le_max_right C 0, ?_⟩
  intro f hf
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [
      (memLp_mul_continuousOn_restrict_compact hf hK hψ).coeFn_toLp,
      hf.coeFn_toLp, ae_restrict_mem hK.measurableSet] with x hprod hfx hx
  rw [hprod, hfx]
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left C 0)) (abs_nonneg _)

/-- Pointwise multiplication by a coefficient continuous on `K`, first as a linear map on the
restricted `L²` space. -/
public def compactMultiplierLinear {ψ : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hψ : ContinuousOn ψ K) :
    Lp ℝ 2 (μ.restrict K) →ₗ[ℝ] Lp ℝ 2 (μ.restrict K) where
  toFun f := (memLp_mul_continuousOn_restrict_compact (Lp.memLp f) hK hψ).toLp
    (fun x ↦ ψ x * f x)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [
        (memLp_mul_continuousOn_restrict_compact (Lp.memLp (f + g)) hK hψ).coeFn_toLp,
        Lp.coeFn_add f g,
        (memLp_mul_continuousOn_restrict_compact (Lp.memLp f) hK hψ).coeFn_toLp,
        (memLp_mul_continuousOn_restrict_compact (Lp.memLp g) hK hψ).coeFn_toLp,
        Lp.coeFn_add
          ((memLp_mul_continuousOn_restrict_compact (Lp.memLp f) hK hψ).toLp
            (fun x ↦ ψ x * f x))
          ((memLp_mul_continuousOn_restrict_compact (Lp.memLp g) hK hψ).toLp
            (fun x ↦ ψ x * g x))] with x hleft hfg hf hg hright
    rw [hleft, hright, hfg]
    simp only [Pi.add_apply]
    rw [hf, hg]
    ring
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [
        (memLp_mul_continuousOn_restrict_compact (Lp.memLp (c • f)) hK hψ).coeFn_toLp,
        Lp.coeFn_smul c f,
        (memLp_mul_continuousOn_restrict_compact (Lp.memLp f) hK hψ).coeFn_toLp,
        Lp.coeFn_smul c
          ((memLp_mul_continuousOn_restrict_compact (Lp.memLp f) hK hψ).toLp
            (fun x ↦ ψ x * f x))] with x hleft hcf hf hright
    rw [hleft]
    change ψ x * (c • f : Lp ℝ 2 (μ.restrict K)) x =
      (c • (memLp_mul_continuousOn_restrict_compact (Lp.memLp f) hK hψ).toLp
        (fun x ↦ ψ x * f x) : Lp ℝ 2 (μ.restrict K)) x
    rw [hright, hcf]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hf]
    ring

/-- Multiplication by a coefficient continuous on a compact set, as a bounded operator on the
restricted `L²` space. -/
def compactMultiplier {ψ : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hψ : ContinuousOn ψ K) :
    Lp ℝ 2 (μ.restrict K) →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (compactMultiplierLinear (μ := μ) hK hψ).mkContinuous
    (exists_norm_toLp_mul_le (μ := μ) hK hψ).choose fun f ↦ by
      have h := (exists_norm_toLp_mul_le (μ := μ) hK hψ).choose_spec.2 (Lp.memLp f)
      change ‖(memLp_mul_continuousOn_restrict_compact (Lp.memLp f) hK hψ).toLp
        (fun x ↦ ψ x * f x)‖ ≤ _
      simpa only [Lp.toLp_coeFn] using h

/-- The bounded compact multiplier has the expected pointwise representative. -/
theorem compactMultiplier_coe_ae {ψ : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hψ : ContinuousOn ψ K) (f : Lp ℝ 2 (μ.restrict K)) :
    (compactMultiplier hK hψ f : E → ℝ) =ᵐ[μ.restrict K] fun x ↦ ψ x * f x :=
  (memLp_mul_continuousOn_restrict_compact (Lp.memLp f) hK hψ).coeFn_toLp

/-- A compact smooth test supported in the open domain makes its local
smooth multiplier globally smooth, even when the multiplier is wild outside. -/
theorem contDiff_mul_test {ψ φ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (hφ : ContDiff ℝ ∞ φ) (hφU : tsupport φ ⊆ U) :
    ContDiff ℝ ∞ (fun x ↦ ψ x * φ x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hψ.contDiffAt (hU.mem_nhds hx)).mul hφ.contDiffAt
  · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : E ↦ (0 : ℝ))
    filter_upwards [eventually_zero_outside_tsupport (fun ht ↦ hx (hφU ht))] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, mul_zero]

/-- The exact first derivative of the admissible test product is valid also
outside the open domain, where the test and its derivative both vanish. -/
theorem fderiv_mul_test {ψ φ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (hφ : ContDiff ℝ ∞ φ) (hφU : tsupport φ ⊆ U)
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
    simp only [hpd.fderiv, hφd.fderiv, ContinuousLinearMap.zero_apply,
      hz.self_of_nhds, Pi.zero_apply, mul_zero, zero_add]

/-- Local smooth multiplication preserves both genuine compact-local L²
slots and proves the weak Leibniz identity on the same open domain. -/
theorem mul_contDiffOn [IsFiniteMeasureOnCompacts μ]
    {f g ψ : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) :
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
    have hw := H.1 (fun x ↦ ψ x * φ x) (contDiff_mul_test hU hψ hφ hφU)
      hφc.mul_left (tsupport_mul_subset_right.trans hφU)
    have he : (∫ x, f x * fderiv ℝ (fun y ↦ ψ y * φ y) x v ∂μ) =
        (∫ x, ψ x * f x * fderiv ℝ φ x v ∂μ) +
          ∫ x, f x * fderiv ℝ ψ x v * φ x ∂μ := by
      rw [← integral_add hi1 hi2]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        dsimp only
        rw [fderiv_mul_test hU hψ hφ hφU]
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

end SteklovLean.WeakLocalMultiplier

/-- info: 'SteklovLean.WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact

/-- info: 'SteklovLean.WeakLocalMultiplier.exists_norm_toLp_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLocalMultiplier.exists_norm_toLp_mul_le

/-- info: 'SteklovLean.WeakLocalMultiplier.compactMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLocalMultiplier.compactMultiplier

/-- info: 'SteklovLean.WeakLocalMultiplier.compactMultiplier_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLocalMultiplier.compactMultiplier_coe_ae

/-- info: 'SteklovLean.WeakLocalMultiplier.contDiff_mul_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLocalMultiplier.contDiff_mul_test

/-- info: 'SteklovLean.WeakLocalMultiplier.fderiv_mul_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLocalMultiplier.fderiv_mul_test

/-- info: 'SteklovLean.WeakLocalMultiplier.mul_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLocalMultiplier.mul_contDiffOn
