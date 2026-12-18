module

public import SteklovLean.SmoothBoundaryFourierTrace

@[expose] public section

/-! # Scalar H¹/² trace controlled by first derivatives alone

Parseval is applied separately to the scalar and its two first derivatives.
The resulting finite-width trace estimate contains no second derivative and
has no summability or trace-estimate premise.
-/
noncomputable section
open Set Function MeasureTheory
open scoped ContDiff Topology

namespace SteklovLean.SmoothFirstFourierTrace
open HalfSpaceW22Extension SmoothBoundaryFourierJet SmoothBoundaryFourierTrace
open CircleFourierL2 BoundaryCircle

def firstEnergy (f : CoordinatePlane → ℝ) (scale s : ℝ) : ℝ :=
  sliceL2Energy f scale s + scale ^ 2 * sliceL2Energy (coordDeriv f 1) scale s +
    sliceL2Energy (coordDeriv f 0) scale s

def modeDensity (f : CoordinatePlane → ℝ) (scale : ℝ) (n : ℤ) (s : ℝ) : ℝ :=
  (1 + (n : ℝ) ^ 2) * ‖coeff f scale n s‖ ^ 2 +
    ‖coeff (coordDeriv f 0) scale n s‖ ^ 2

def modeEnergy (f : CoordinatePlane → ℝ) (scale a : ℝ) (n : ℤ) : ℝ :=
  (1 + (n : ℝ) ^ 2) * (∫ s in (0 : ℝ)..a, ‖coeff f scale n s‖ ^ 2) +
    ∫ s in (0 : ℝ)..a, ‖deriv (coeff f scale n) s‖ ^ 2

variable {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
  {R scale a : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
  (hfit : R < scale * Real.pi)

include hf hs hfit

theorem summable_coeff_sq (s : ℝ) : Summable (fun n : ℤ ↦ ‖coeff f scale n s‖ ^ 2) := by
  simpa only [circleLp_fourierCoeff] using summable_sq_circle_fourierCoeff (circleLp hf hs hfit s)

theorem tsum_coeff_sq (s : ℝ) :
    (∑' n : ℤ, ‖coeff f scale n s‖ ^ 2) = sliceL2Energy f scale s := by
  have H := tsum_sq_circle_fourierCoeff (circleLp hf hs hfit s)
  simp only [circleLp_fourierCoeff] at H
  refine H.trans (integral_congr_ae ?_)
  filter_upwards [circleLp_coe_ae hf hs hfit s] with θ hθ
  rw [hθ]

theorem modeDensity_eq (n : ℤ) (s : ℝ) :
    modeDensity f scale n s = ‖coeff f scale n s‖ ^ 2 +
      scale ^ 2 * ‖coeff (coordDeriv f 1) scale n s‖ ^ 2 +
      ‖coeff (coordDeriv f 0) scale n s‖ ^ 2 := by
  have H := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (coeff_tangential hf hs hfit s n)
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, one_mul,
    Complex.norm_intCast, Real.norm_eq_abs, mul_pow, sq_abs] at H
  unfold modeDensity
  nlinarith

theorem summable_modeDensity (s : ℝ) : Summable (fun n : ℤ ↦ modeDensity f scale n s) := by
  simp_rw [modeDensity_eq hf hs hfit]
  exact ((summable_coeff_sq hf hs hfit s).add
    ((summable_coeff_sq (coordDeriv_contDiff hf 1)
      ((coordDeriv_support_subset f 1).trans hs) hfit s).mul_left _)).add
        (summable_coeff_sq (coordDeriv_contDiff hf 0)
          ((coordDeriv_support_subset f 0).trans hs) hfit s)

theorem tsum_modeDensity (s : ℝ) :
    (∑' n : ℤ, modeDensity f scale n s) = firstEnergy f scale s := by
  have hv := summable_coeff_sq hf hs hfit s
  have ht := (summable_coeff_sq (coordDeriv_contDiff hf 1)
    ((coordDeriv_support_subset f 1).trans hs) hfit s).mul_left (scale ^ 2)
  have hn := summable_coeff_sq (coordDeriv_contDiff hf 0)
    ((coordDeriv_support_subset f 0).trans hs) hfit s
  simp_rw [modeDensity_eq hf hs hfit]
  rw [(hv.add ht).tsum_add hn, hv.tsum_add ht, tsum_mul_left,
    tsum_coeff_sq hf hs hfit,
    tsum_coeff_sq (coordDeriv_contDiff hf 1) ((coordDeriv_support_subset f 1).trans hs) hfit,
    tsum_coeff_sq (coordDeriv_contDiff hf 0) ((coordDeriv_support_subset f 0).trans hs) hfit]
  rfl

theorem firstEnergy_continuous : Continuous (firstEnergy f scale) :=
  ((sliceL2Energy_continuous hf hs hfit).add
    (continuous_const.mul (sliceL2Energy_continuous (coordDeriv_contDiff hf 1)
      ((coordDeriv_support_subset f 1).trans hs) hfit))).add
        (sliceL2Energy_continuous (coordDeriv_contDiff hf 0)
          ((coordDeriv_support_subset f 0).trans hs) hfit)

private theorem continuous_mode (n : ℤ) : Continuous (modeDensity f scale n) :=
  (continuous_const.mul ((coeff_contDiff_one hf hs hfit n).continuous.norm.pow 2)).add
    ((coeff_contDiff_one (coordDeriv_contDiff hf 0)
      ((coordDeriv_support_subset f 0).trans hs) hfit n).continuous.norm.pow 2)

theorem modeEnergy_eq_integral (n : ℤ) :
    modeEnergy f scale a n = ∫ s in (0 : ℝ)..a, modeDensity f scale n s := by
  have hv : IntervalIntegrable (fun s ↦ (1 + (n : ℝ) ^ 2) *
      ‖coeff f scale n s‖ ^ 2) volume 0 a := (continuous_const.mul
    ((coeff_contDiff_one hf hs hfit n).continuous.norm.pow 2)).intervalIntegrable _ _
  have hn : IntervalIntegrable (fun s ↦ ‖coeff (coordDeriv f 0) scale n s‖ ^ 2)
      volume 0 a := ((coeff_contDiff_one (coordDeriv_contDiff hf 0)
    ((coordDeriv_support_subset f 0).trans hs) hfit n).continuous.norm.pow 2).intervalIntegrable
      (μ := volume) 0 a
  rw [modeEnergy, deriv_coeff hf hs hfit, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hv hn]
  rfl

omit hf hs hfit in
private theorem modeEnergy_nonneg (ha : 0 ≤ a) (n : ℤ) : 0 ≤ modeEnergy f scale a n := by
  unfold modeEnergy
  exact add_nonneg
    (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ha (fun _ _ ↦ sq_nonneg _)))
    (intervalIntegral.integral_nonneg ha (fun _ _ ↦ sq_nonneg _))

private theorem sum_modeEnergy_le (ha : 0 ≤ a) (u : Finset ℤ) :
    (∑ n ∈ u, modeEnergy f scale a n) ≤ ∫ s in (0 : ℝ)..a, firstEnergy f scale s := by
  simp_rw [modeEnergy_eq_integral hf hs hfit]
  rw [← intervalIntegral.integral_finsetSum
    (fun n _ ↦ (continuous_mode hf hs hfit n).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on ha
    ((continuous_finsetSum u (fun n _ ↦ continuous_mode hf hs hfit n)).intervalIntegrable _ _)
    ((firstEnergy_continuous hf hs hfit).intervalIntegrable _ _)
  intro s _
  rw [← tsum_modeDensity hf hs hfit s]
  exact Summable.sum_le_tsum u (fun n _ ↦ by unfold modeDensity; positivity)
    (summable_modeDensity hf hs hfit s)

theorem summable_modeEnergy (ha : 0 ≤ a) : Summable (modeEnergy f scale a) :=
  summable_of_sum_le (modeEnergy_nonneg ha) (sum_modeEnergy_le hf hs hfit ha)

theorem tsum_modeEnergy_le (ha : 0 ≤ a) :
    (∑' n : ℤ, modeEnergy f scale a n) ≤ ∫ s in (0 : ℝ)..a, firstEnergy f scale s :=
  (summable_modeEnergy hf hs hfit ha).tsum_le_of_sum_le (sum_modeEnergy_le hf hs hfit ha)

theorem summable_boundary_half (ha : 0 < a) :
    Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖coeff f scale n 0‖ ^ 2) :=
  summable_trace_collar_fourier_complex ha (coeff f scale)
    (coeff_contDiff_one hf hs hfit) (summable_modeEnergy hf hs hfit ha.le)

/-- The scalar boundary half-derivative energy is bounded by exactly the
value, tangential first derivative and normal first derivative energies. -/
theorem boundary_half_le_firstEnergy (ha : 0 < a) :
    (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖coeff f scale n 0‖ ^ 2) ≤
      (1 + a⁻¹) * ∫ s in (0 : ℝ)..a, firstEnergy f scale s :=
  (trace_collar_fourier_complex ha (coeff f scale) (coeff_contDiff_one hf hs hfit)
    (summable_modeEnergy hf hs hfit ha.le)).trans
      (mul_le_mul_of_nonneg_left (tsum_modeEnergy_le hf hs hfit ha.le) (by positivity))

end SteklovLean.SmoothFirstFourierTrace

/-- info: 'SteklovLean.SmoothFirstFourierTrace.firstEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.firstEnergy

/-- info: 'SteklovLean.SmoothFirstFourierTrace.modeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.modeDensity

/-- info: 'SteklovLean.SmoothFirstFourierTrace.modeEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.modeEnergy

/-- info: 'SteklovLean.SmoothFirstFourierTrace.summable_coeff_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.summable_coeff_sq

/-- info: 'SteklovLean.SmoothFirstFourierTrace.tsum_coeff_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.tsum_coeff_sq

/-- info: 'SteklovLean.SmoothFirstFourierTrace.modeDensity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.modeDensity_eq

/-- info: 'SteklovLean.SmoothFirstFourierTrace.summable_modeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.summable_modeDensity

/-- info: 'SteklovLean.SmoothFirstFourierTrace.tsum_modeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.tsum_modeDensity

/-- info: 'SteklovLean.SmoothFirstFourierTrace.firstEnergy_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.firstEnergy_continuous

/-- info: 'SteklovLean.SmoothFirstFourierTrace.modeEnergy_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.modeEnergy_eq_integral

/-- info: 'SteklovLean.SmoothFirstFourierTrace.summable_modeEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.summable_modeEnergy

/-- info: 'SteklovLean.SmoothFirstFourierTrace.tsum_modeEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.tsum_modeEnergy_le

/-- info: 'SteklovLean.SmoothFirstFourierTrace.summable_boundary_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.summable_boundary_half

/-- info: 'SteklovLean.SmoothFirstFourierTrace.boundary_half_le_firstEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstFourierTrace.boundary_half_le_firstEnergy
