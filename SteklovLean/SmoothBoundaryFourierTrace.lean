module

public import SteklovLean.SmoothBoundaryFourierJet
public import SteklovLean.ProductCollarTraceSubenergyPhysical

@[expose] public section

/-!
# Fractional Fourier trace estimates for actual smooth coordinate functions

The finite-width mode integrals are summable because their finite partial sums
are bounded by the integral of the continuous actual jet energy. Thus the
collar inequalities can be applied without carrying summability as an input.
The remaining geometric step is comparison with the interior chart L² norms.
-/

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Topology

namespace SteklovLean.SmoothBoundaryFourierTrace

open HalfSpaceW22Extension SmoothBoundaryFourierReading SmoothBoundaryFourierJet
open CircleFourierL2 ProductCollarFullH2Parseval ProductCollarTraceSubenergyPhysical BoundaryCircle

/-- The six actual coordinate energies, with the tangential scale factors. -/
def coordinateEnergy (f : CoordinatePlane → ℝ) (scale s : ℝ) : ℝ :=
  sliceL2Energy f scale s +
  2 * scale ^ 2 * sliceL2Energy (coordDeriv f 1) scale s +
  scale ^ 4 * sliceL2Energy (coordDeriv (coordDeriv f 1) 1) scale s +
  sliceL2Energy (coordDeriv f 0) scale s +
  scale ^ 2 * sliceL2Energy (coordDeriv (coordDeriv f 0) 1) scale s +
  sliceL2Energy (coordDeriv (coordDeriv f 0) 0) scale s

theorem actualJet_energy_eq_coordinateEnergy {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) :
    fullPhysicalSliceEnergy (actualJet hf hs hscale s) = coordinateEnergy f scale s :=
  actualJet_energy_eq hf hs hscale s

/-- The two membership statements and estimates, expressed entirely
through the actual scalar and its derivatives. -/
def BoundaryEstimates (f : CoordinatePlane → ℝ) (scale a : ℝ) : Prop :=
  Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖coeff f scale n 0‖ ^ 2) ∧
  Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
    ‖coeff (coordDeriv f 0) scale n 0‖ ^ 2) ∧
  (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖coeff f scale n 0‖ ^ 2) ≤
    (1 + a⁻¹) * ∫ s in (0 : ℝ)..a, coordinateEnergy f scale s ∧
  (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖coeff (coordDeriv f 0) scale n 0‖ ^ 2) ≤
    (1 + a⁻¹) * ∫ s in (0 : ℝ)..a, coordinateEnergy f scale s

theorem sliceL2Energy_continuous {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) : Continuous (sliceL2Energy f scale) := by
  have hj : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      ‖circleSlice f scale p.1 p.2‖ ^ 2) :=
    (circleSlice_joint_continuous hf hs hscale).norm.pow 2
  have h : Continuous (fun s : ℝ ↦ ∫ θ in (univ : Set (AddCircle (2 * Real.pi))),
      ‖circleSlice f scale s θ‖ ^ 2 ∂AddCircle.haarAddCircle) :=
    continuous_parametric_integral_of_continuous hj isCompact_univ
  change Continuous (fun s : ℝ ↦ ∫ θ : AddCircle (2 * Real.pi),
    ‖circleSlice f scale s θ‖ ^ 2 ∂AddCircle.haarAddCircle)
  simpa only [Measure.restrict_univ] using h

theorem actualJet_energy_continuous {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) :
    Continuous (fun s ↦ fullPhysicalSliceEnergy (actualJet hf hs hscale s)) := by
  simp_rw [actualJet_energy_eq]
  have h0 := sliceL2Energy_continuous hf hs hscale
  have h1 := sliceL2Energy_continuous (coordDeriv_contDiff hf 1)
    ((coordDeriv_support_subset f 1).trans hs) hscale
  have h11 := sliceL2Energy_continuous (coordDeriv_contDiff (coordDeriv_contDiff hf 1) 1)
    ((coordDeriv_support_subset (coordDeriv f 1) 1).trans
      ((coordDeriv_support_subset f 1).trans hs)) hscale
  have hn := sliceL2Energy_continuous (coordDeriv_contDiff hf 0)
    ((coordDeriv_support_subset f 0).trans hs) hscale
  have hn1 := sliceL2Energy_continuous (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 1)
    ((coordDeriv_support_subset (coordDeriv f 0) 1).trans
      ((coordDeriv_support_subset f 0).trans hs)) hscale
  have hnn := sliceL2Energy_continuous (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 0)
    ((coordDeriv_support_subset (coordDeriv f 0) 0).trans
      ((coordDeriv_support_subset f 0).trans hs)) hscale
  exact ((((h0.add (continuous_const.mul h1)).add (continuous_const.mul h11)).add hn).add
    (continuous_const.mul hn1)).add hnn

variable {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
  {R scale a : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
  (hscale : R < scale * Real.pi) (ha : 0 < a)

private theorem continuous_mode (n : ℤ) :
    Continuous ((collarJet hf hs hscale ha).modeDensity n) :=
  (collarJet hf hs hscale ha).continuous_modeDensity n
    (coeff_contDiff_one hf hs hscale n).continuous
    (coeff_contDiff_one (coordDeriv_contDiff hf 0)
      ((coordDeriv_support_subset f 0).trans hs) hscale n).continuous
    (coeff_contDiff_one (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 0)
      ((coordDeriv_support_subset (coordDeriv f 0) 0).trans
        ((coordDeriv_support_subset f 0).trans hs)) hscale n).continuous

/-- Finite partial sums are bounded by the integral of a continuous
actual energy. This derives the missing Tonelli summability premise. -/
theorem summable_integral_modeDensity :
    Summable (fun n : ℤ ↦ ∫ s in (0 : ℝ)..a, (collarJet hf hs hscale ha).modeDensity n s) := by
  let P := collarJet hf hs hscale ha
  have hi (n : ℤ) : IntervalIntegrable (P.modeDensity n) volume 0 a :=
    (continuous_mode hf hs hscale ha n).intervalIntegrable _ _
  apply summable_of_sum_le
    (c := ∫ s in (0 : ℝ)..a, fullPhysicalSliceEnergy (actualJet hf hs hscale s))
    (fun n ↦ intervalIntegral.integral_nonneg ha.le (fun s _ ↦ P.modeDensity_nonneg n s))
  intro u
  rw [← intervalIntegral.integral_finsetSum (fun n _ ↦ hi n)]
  have hsumcont : Continuous (fun s ↦ ∑ n ∈ u, P.modeDensity n s) :=
    continuous_finsetSum u (fun n _ ↦ continuous_mode hf hs hscale ha n)
  apply intervalIntegral.integral_mono_on ha.le
    (hsumcont.intervalIntegrable _ _)
    ((actualJet_energy_continuous hf hs hscale).intervalIntegrable _ _)
  intro s _
  rw [← tsum_modeDensity_eq_actual_energy hf hs hscale s]
  exact Summable.sum_le_tsum u (fun n _ ↦ P.modeDensity_nonneg n s)
    (actualJet_sliceH2Summable hf hs hscale s).summable_sliceModeDensity

private theorem trace_mode_le (n : ℤ) :
    productCollarH2ModeEnergy a (coeff f scale) n ≤
      ∫ s in (0 : ℝ)..a, (collarJet hf hs hscale ha).modeDensity n s :=
  productCollarH2ModeEnergy_le_integral_modeDensity (collarJet hf hs hscale ha)
    (fun n ↦ (deriv_coeff hf hs hscale n).symm)
    (fun n ↦ (coeff_contDiff_one hf hs hscale n).continuous)
    (fun n ↦ (coeff_contDiff_one (coordDeriv_contDiff hf 0)
      ((coordDeriv_support_subset f 0).trans hs) hscale n).continuous)
    (fun n ↦ (coeff_contDiff_one (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 0)
      ((coordDeriv_support_subset (coordDeriv f 0) 0).trans
        ((coordDeriv_support_subset f 0).trans hs)) hscale n).continuous) n

include ha in
private theorem trace_mode_nonneg (n : ℤ) : 0 ≤ productCollarH2ModeEnergy a (coeff f scale) n := by
  unfold productCollarH2ModeEnergy
  exact add_nonneg
    (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ha.le (fun _ _ ↦ sq_nonneg _)))
    (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ha.le (fun _ _ ↦ sq_nonneg _)))

include hf hs hscale ha

theorem summable_trace_modeEnergy :
    Summable (fun n : ℤ ↦ productCollarH2ModeEnergy a (coeff f scale) n) :=
  Summable.of_nonneg_of_le (trace_mode_nonneg ha) (trace_mode_le hf hs hscale ha)
    (summable_integral_modeDensity hf hs hscale ha)

theorem trace_modeEnergy_le_actual_energy :
    (∑' n : ℤ, productCollarH2ModeEnergy a (coeff f scale) n) ≤
      ∫ s in (0 : ℝ)..a, fullPhysicalSliceEnergy (actualJet hf hs hscale s) :=
  trace_subenergy_le_integral_physical (collarJet hf hs hscale ha)
    (fun n ↦ (deriv_coeff hf hs hscale n).symm)
    (fun n ↦ (coeff_contDiff_one hf hs hscale n).continuous)
    (fun n ↦ (coeff_contDiff_one (coordDeriv_contDiff hf 0)
      ((coordDeriv_support_subset f 0).trans hs) hscale n).continuous)
    (fun n ↦ (coeff_contDiff_one (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 0)
      ((coordDeriv_support_subset (coordDeriv f 0) 0).trans
        ((coordDeriv_support_subset f 0).trans hs)) hscale n).continuous)
    (actualJet_sliceH2Summable hf hs hscale) (summable_integral_modeDensity hf hs hscale ha)

/-- Genuine H³/² Fourier membership of the boundary slice. -/
theorem summable_boundary_three_halves :
    Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖coeff f scale n 0‖ ^ 2) :=
  summable_trace_collar_fourier_complex_three_halves ha (coeff f scale)
    (coeff_contDiff_one hf hs hscale) (summable_trace_modeEnergy hf hs hscale ha)

/-- The boundary H³/² energy is bounded by the actual smooth interior jet energy. -/
theorem boundary_three_halves_le_actual_energy :
    (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖coeff f scale n 0‖ ^ 2) ≤
      (1 + a⁻¹) * ∫ s in (0 : ℝ)..a, fullPhysicalSliceEnergy (actualJet hf hs hscale s) := by
  exact (trace_collar_fourier_complex_three_halves ha (coeff f scale)
    (coeff_contDiff_one hf hs hscale) (summable_trace_modeEnergy hf hs hscale ha)).trans
    (mul_le_mul_of_nonneg_left (trace_modeEnergy_le_actual_energy hf hs hscale ha) (by positivity))

omit hf hs hscale ha in
def normalModeEnergy (f : CoordinatePlane → ℝ) (scale a : ℝ) (n : ℤ) : ℝ :=
  (1 + (n : ℝ) ^ 2) * (∫ s in (0 : ℝ)..a, ‖coeff (coordDeriv f 0) scale n s‖ ^ 2) +
    ∫ s in (0 : ℝ)..a, ‖deriv (coeff (coordDeriv f 0) scale n) s‖ ^ 2

omit hf hs hscale in
private theorem normal_mode_nonneg (n : ℤ) : 0 ≤ normalModeEnergy f scale a n := by
  unfold normalModeEnergy
  exact add_nonneg
    (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ha.le (fun _ _ ↦ sq_nonneg _)))
    (intervalIntegral.integral_nonneg ha.le (fun _ _ ↦ sq_nonneg _))

private theorem normal_mode_le (n : ℤ) : normalModeEnergy f scale a n ≤
    ∫ s in (0 : ℝ)..a, (collarJet hf hs hscale ha).modeDensity n s := by
  have hn := (coeff_contDiff_one (coordDeriv_contDiff hf 0)
    ((coordDeriv_support_subset f 0).trans hs) hscale n).continuous
  have hnn := (coeff_contDiff_one (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 0)
    ((coordDeriv_support_subset (coordDeriv f 0) 0).trans
        ((coordDeriv_support_subset f 0).trans hs)) hscale n).continuous
  have hi : IntervalIntegrable
      (fun s ↦ (1 + (n : ℝ) ^ 2) * ‖coeff (coordDeriv f 0) scale n s‖ ^ 2) volume 0 a :=
    (continuous_const.mul (hn.norm.pow 2)).intervalIntegrable _ _
  have hii : IntervalIntegrable
      (fun s ↦ ‖coeff (coordDeriv (coordDeriv f 0) 0) scale n s‖ ^ 2) volume 0 a :=
    (hnn.norm.pow 2).intervalIntegrable _ _
  rw [normalModeEnergy, deriv_coeff (coordDeriv_contDiff hf 0)
    ((coordDeriv_support_subset f 0).trans hs) hscale n]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi hii]
  apply intervalIntegral.integral_mono_on ha.le
    (hi.add hii)
    ((continuous_mode hf hs hscale ha n).intervalIntegrable _ _)
  intro s _
  change _ ≤ (1 + (n : ℝ) ^ 2) ^ 2 * ‖coeff f scale n s‖ ^ 2 +
    (1 + (n : ℝ) ^ 2) * ‖coeff (coordDeriv f 0) scale n s‖ ^ 2 +
    ‖coeff (coordDeriv (coordDeriv f 0) 0) scale n s‖ ^ 2
  linarith [mul_nonneg (sq_nonneg (1 + (n : ℝ) ^ 2)) (sq_nonneg ‖coeff f scale n s‖)]

theorem summable_normal_modeEnergy : Summable (normalModeEnergy f scale a) :=
  Summable.of_nonneg_of_le (normal_mode_nonneg ha) (normal_mode_le hf hs hscale ha)
    (summable_integral_modeDensity hf hs hscale ha)

theorem integral_modeDensity_eq_actual_energy :
    (∑' n : ℤ, ∫ s in (0 : ℝ)..a, (collarJet hf hs hscale ha).modeDensity n s) =
      ∫ s in (0 : ℝ)..a, fullPhysicalSliceEnergy (actualJet hf hs hscale s) := by
  change (∑' n : ℤ, ∫ s in (0 : ℝ)..(collarJet hf hs hscale ha).width,
    (collarJet hf hs hscale ha).modeDensity n s) = _
  rw [← integral_tsum_modeDensity (collarJet hf hs hscale ha)
    (fun n ↦ (coeff_contDiff_one hf hs hscale n).continuous)
    (fun n ↦ (coeff_contDiff_one (coordDeriv_contDiff hf 0)
      ((coordDeriv_support_subset f 0).trans hs) hscale n).continuous)
    (fun n ↦ (coeff_contDiff_one (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 0)
      ((coordDeriv_support_subset (coordDeriv f 0) 0).trans
        ((coordDeriv_support_subset f 0).trans hs)) hscale n).continuous)
    (summable_integral_modeDensity hf hs hscale ha)]
  exact intervalIntegral.integral_congr (fun s _ ↦ tsum_modeDensity_eq_actual_energy hf hs hscale s)

theorem normal_modeEnergy_le_actual_energy :
    (∑' n : ℤ, normalModeEnergy f scale a n) ≤
      ∫ s in (0 : ℝ)..a, fullPhysicalSliceEnergy (actualJet hf hs hscale s) := by
  rw [← integral_modeDensity_eq_actual_energy hf hs hscale ha]
  exact Summable.tsum_le_tsum (normal_mode_le hf hs hscale ha)
    (summable_normal_modeEnergy hf hs hscale ha) (summable_integral_modeDensity hf hs hscale ha)

/-- H¹/² Fourier membership for the actual normal derivative at the boundary. -/
theorem summable_boundary_normal_half :
    Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
      ‖coeff (coordDeriv f 0) scale n 0‖ ^ 2) :=
  summable_trace_collar_fourier_complex ha (coeff (coordDeriv f 0) scale)
    (coeff_contDiff_one (coordDeriv_contDiff hf 0) ((coordDeriv_support_subset f 0).trans hs) hscale)
    (summable_normal_modeEnergy hf hs hscale ha)

/-- The H¹/² normal boundary energy is bounded by the same actual interior jet. -/
theorem boundary_normal_half_le_actual_energy :
    (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖coeff (coordDeriv f 0) scale n 0‖ ^ 2) ≤
      (1 + a⁻¹) * ∫ s in (0 : ℝ)..a, fullPhysicalSliceEnergy (actualJet hf hs hscale s) := by
  exact (trace_collar_fourier_complex ha (coeff (coordDeriv f 0) scale)
    (coeff_contDiff_one (coordDeriv_contDiff hf 0) ((coordDeriv_support_subset f 0).trans hs) hscale)
    (summable_normal_modeEnergy hf hs hscale ha)).trans
    (mul_le_mul_of_nonneg_left (normal_modeEnergy_le_actual_energy hf hs hscale ha) (by positivity))

/-- Both fractional estimates, with all analytic premises derived from
the actual smooth scalar and its support strip. -/
theorem boundary_estimates : BoundaryEstimates f scale a := by
  refine ⟨summable_boundary_three_halves hf hs hscale ha,
    summable_boundary_normal_half hf hs hscale ha, ?_, ?_⟩
  · simpa only [actualJet_energy_eq_coordinateEnergy] using
      boundary_three_halves_le_actual_energy hf hs hscale ha
  · simpa only [actualJet_energy_eq_coordinateEnergy] using
      boundary_normal_half_le_actual_energy hf hs hscale ha

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.coordinateEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateEnergy

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.actualJet_energy_eq_coordinateEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualJet_energy_eq_coordinateEnergy

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.BoundaryEstimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BoundaryEstimates

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.sliceL2Energy_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sliceL2Energy_continuous

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.actualJet_energy_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualJet_energy_continuous

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.summable_integral_modeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_integral_modeDensity

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.summable_trace_modeEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_trace_modeEnergy

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.trace_modeEnergy_le_actual_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trace_modeEnergy_le_actual_energy

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.summable_boundary_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_boundary_three_halves

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.boundary_three_halves_le_actual_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary_three_halves_le_actual_energy

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.normalModeEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalModeEnergy

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.summable_normal_modeEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_normal_modeEnergy

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.integral_modeDensity_eq_actual_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_modeDensity_eq_actual_energy

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.normal_modeEnergy_le_actual_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_modeEnergy_le_actual_energy

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.summable_boundary_normal_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_boundary_normal_half

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.boundary_normal_half_le_actual_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary_normal_half_le_actual_energy

/-- info: 'SteklovLean.SmoothBoundaryFourierTrace.boundary_estimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary_estimates

end SteklovLean.SmoothBoundaryFourierTrace
