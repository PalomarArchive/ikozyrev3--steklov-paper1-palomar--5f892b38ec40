module

public import SteklovLean.WeakDeriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

/-!
# Weak differentiation under a genuine one-dimensional diffeomorphism

Tests are transported by the actual inverse and extended by zero. The
locally constant orientation cancels the absolute Jacobian, so decreasing
and increasing components obey the same signed chain rule.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ContDiff

namespace SteklovLean.WeakLineDiffeomorphism

open WeakDeriv

private def orientation (a : ℝ) : ℝ := if 0 < a then 1 else -1

private theorem orientation_mul (a : ℝ) : orientation a * a = |a| := by
  by_cases ha : 0 < a
  · simp [orientation, ha, abs_of_pos ha]
  · simp [orientation, ha, abs_of_nonpos (le_of_not_gt ha)]

private theorem orientation_eventually {f : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousAt f x) (hx : f x ≠ 0) :
    (fun y ↦ orientation (f y)) =ᶠ[𝓝 x] fun _ ↦ orientation (f x) := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · filter_upwards [hf.eventually_lt_const hn] with y hy
    simp [orientation, not_lt_of_gt hn, not_lt_of_gt hy]
  · filter_upwards [hf.eventually_const_lt hp] with y hy
    simp [orientation, hp, hy]

variable (e : OpenPartialHomeomorph ℝ ℝ)
  (he : ∀ x ∈ e.source, ContDiffAt ℝ ∞ e x)
  (hi : ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y)

include he hi in
private theorem inverse_deriv_mul {x : ℝ} (hx : x ∈ e.source) :
    deriv e.symm (e x) * deriv e x = 1 := by
  have heq : (e.symm ∘ e) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have H := (((hi (e x) (e.map_source hx)).differentiableAt (by simp)).hasDerivAt.comp x
    ((he x hx).differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq heq.symm
  exact H.unique (hasDerivAt_id x)

include he hi in
private theorem inverse_deriv_ne_zero {y : ℝ} (hy : y ∈ e.target) : deriv e.symm y ≠ 0 := by
  have H := inverse_deriv_mul e he hi (e.map_target hy)
  rw [e.right_inv hy] at H
  intro h
  rw [h, zero_mul] at H
  exact zero_ne_one H

private def transportedTest (ψ : ℝ → ℝ) : ℝ → ℝ :=
  e.target.indicator (fun y ↦ orientation (deriv e.symm y) * ψ (e.symm y))

private theorem test_support {ψ : ℝ → ℝ} (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ e.source) :
    tsupport (transportedTest e ψ) ⊆ e '' tsupport ψ := by
  have hc : IsCompact (e '' tsupport ψ) := hψc.image_of_continuousOn (e.continuousOn.mono hψU)
  apply closure_minimal _ hc.isClosed
  intro y hy
  by_cases hyV : y ∈ e.target
  · have hψ : ψ (e.symm y) ≠ 0 := by
      intro hz
      apply hy
      simp only [transportedTest, indicator_of_mem hyV, hz, mul_zero]
    exact ⟨e.symm y, subset_tsupport ψ hψ, e.right_inv hyV⟩
  · exact False.elim (hy (indicator_of_notMem hyV _))

include he hi in
private theorem test_eventually {ψ : ℝ → ℝ} {y : ℝ} (hy : y ∈ e.target) :
    transportedTest e ψ =ᶠ[𝓝 y]
      fun z ↦ orientation (deriv e.symm y) * ψ (e.symm z) := by
  have hd : ContinuousAt (deriv e.symm) y :=
    ((hi y hy).derivWithin (m := 1) (by simp)).continuousAt
  filter_upwards [e.open_target.mem_nhds hy,
    orientation_eventually hd (inverse_deriv_ne_zero e he hi hy)] with z hz hs
  simp only [transportedTest, indicator_of_mem hz, hs]

include he hi in
private theorem test_smooth {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ e.source) :
    ContDiff ℝ ∞ (transportedTest e ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ e.target
  · exact (contDiffAt_const.mul (hψ.contDiffAt.comp y (hi y hy))).congr_of_eventuallyEq
      (test_eventually e he hi hy)
  · have hnot : y ∉ tsupport (transportedTest e ψ) := by
      intro H
      obtain ⟨x, hx, rfl⟩ := test_support e hψc hψU H
      exact hy (e.map_source (hψU hx))
    have hz : transportedTest e ψ =ᶠ[𝓝 y] 0 :=
      (notMem_tsupport_iff_eventuallyEq).mp hnot
    exact contDiffAt_const.congr_of_eventuallyEq hz

include he hi in
private theorem test_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {y : ℝ} (hy : y ∈ e.target) :
    deriv (transportedTest e ψ) y =
      orientation (deriv e.symm y) * deriv ψ (e.symm y) * deriv e.symm y := by
  have H := (((hψ.differentiable (by simp)) (e.symm y)).hasDerivAt.comp y
    ((hi y hy).differentiableAt (by simp)).hasDerivAt).const_mul (orientation (deriv e.symm y))
  have H' := H.congr_of_eventuallyEq (test_eventually e he hi hy)
  simpa only [mul_assoc] using H'.deriv

include he hi in
private theorem abs_deriv_orientation {x : ℝ} (hx : x ∈ e.source) :
    |deriv e x| * orientation (deriv e.symm (e x)) = deriv e x := by
  have H := inverse_deriv_mul e he hi hx
  have hn := inverse_deriv_ne_zero e he hi (e.map_source hx)
  apply mul_right_cancel₀ hn
  calc
    _ = |deriv e x| * |deriv e.symm (e x)| := by rw [mul_assoc, orientation_mul]
    _ = |deriv e.symm (e x) * deriv e x| := by rw [abs_mul]; ring
    _ = deriv e x * deriv e.symm (e x) := by rw [H, abs_one]; nlinarith [H]

include he hi in
/-- The genuine one-dimensional weak chain rule on the portion of the
diffeomorphism source mapping into the original weak test domain. The
formula includes the signed derivative and does not require monotonicity
or a smooth representative of the input. -/
theorem weakLine_comp {f g : ℝ → ℝ} {W : Set ℝ}
    (h : HasWeakLineDerivAtOn volume f g 1 W) :
    HasWeakLineDerivAtOn volume (f ∘ e)
      (fun x ↦ deriv e x * g (e x)) 1 (e.source ∩ e ⁻¹' W) := by
  intro ψ hψ hψc hψU
  have hψS : tsupport ψ ⊆ e.source := fun x hx ↦ (hψU hx).1
  have hts := test_support e hψc hψS
  have hηc : HasCompactSupport (transportedTest e ψ) :=
    (hψc.image_of_continuousOn (e.continuousOn.mono hψS)).of_isClosed_subset
      (isClosed_tsupport _) hts
  have hηW : tsupport (transportedTest e ψ) ⊆ W := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hts hy
    exact (hψU hx).2
  have hηV : tsupport (transportedTest e ψ) ⊆ e.target := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hts hy
    exact e.map_source (hψS hx)
  have hchange (v : ℝ → ℝ) : (∫ y in e.target, v y) =
      ∫ x in e.source, |deriv e x| * v (e x) := by
    rw [← e.image_source_eq_target]
    simpa only [smul_eq_mul] using integral_image_eq_integral_abs_deriv_smul
      e.open_source.measurableSet (fun x hx ↦
        ((he x hx).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt) e.injOn v
  have hrestrict (v η : ℝ → ℝ) (hη : tsupport η ⊆ e.target) :
      (∫ y, v y * η y) = ∫ y in e.target, v y * η y := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun H ↦ hy (hη H)), mul_zero]
  have H := h (transportedTest e ψ) (test_smooth e he hi hψ hψc hψS) hηc hηW
  simp only [fderiv_apply_one_eq_deriv] at H ⊢
  rw [hrestrict f _ (tsupport_deriv_subset.trans hηV), hrestrict g _ hηV,
    hchange, hchange] at H
  have hleft : (∫ x in e.source, |deriv e x| * (f (e x) * deriv (transportedTest e ψ) (e x))) =
      ∫ x, (f ∘ e) x * deriv ψ x := by
    calc
      _ = ∫ x in e.source, f (e x) * deriv ψ x := by
        apply setIntegral_congr_fun e.open_source.measurableSet
        intro x hx
        dsimp only
        rw [test_deriv e he hi hψ (e.map_source hx), e.left_inv hx]
        have hA := abs_deriv_orientation e he hi hx
        have hD := inverse_deriv_mul e he hi hx
        calc
          _ = f (e x) * deriv ψ x *
            ((|deriv e x| * orientation (deriv e.symm (e x))) * deriv e.symm (e x)) := by ring
          _ = _ := by rw [hA, mul_comm (deriv e x), hD, mul_one]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [deriv_of_notMem_tsupport (fun H ↦ hx (hψS H)), mul_zero]
  have hright : (∫ x in e.source, |deriv e x| * (g (e x) * transportedTest e ψ (e x))) =
      ∫ x, (deriv e x * g (e x)) * ψ x := by
    calc
      _ = ∫ x in e.source, (deriv e x * g (e x)) * ψ x := by
        apply setIntegral_congr_fun e.open_source.measurableSet
        intro x hx
        dsimp only
        rw [transportedTest, indicator_of_mem (e.map_source hx), e.left_inv hx]
        calc
          _ = (|deriv e x| * orientation (deriv e.symm (e x))) * g (e x) * ψ x := by ring
          _ = _ := by rw [abs_deriv_orientation e he hi hx]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun H ↦ hx (hψS H)), mul_zero]
  rwa [hleft, hright] at H

end SteklovLean.WeakLineDiffeomorphism

section AxiomCheck

/-- info: 'SteklovLean.WeakLineDiffeomorphism.weakLine_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLineDiffeomorphism.weakLine_comp

end AxiomCheck
