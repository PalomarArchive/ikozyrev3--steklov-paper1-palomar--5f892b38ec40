module

public import SteklovLean.BoundaryWeakParameter
public import SteklovLean.WeakLineComplexTest

@[expose] public section

/-!
# Periodizing an actual weak line derivative

The true boundary parameter sends a compactly supported weak L² pair to
an angular weak pair. The derivative carries the target scale, and the
Fourier calculation retains the exact normalized Haar measure factor.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ContDiff ENNReal

namespace SteklovLean.BoundaryWeakPeriodization

open BoundaryRealL2 BoundaryLinePeriodization BoundaryInverseParameter
open BoundaryWeakAngularDerivative WeakDeriv

private theorem memLp_parameter {u : ℝ → ℝ} (hu : MemLp u 2 volume)
    {scale : ℝ} (hs : 0 < scale) : MemLp (u ∘ parameter scale) 2 CircleMeasure :=
  (hu.of_measure_le_smul ENNReal.ofReal_ne_top (map_parameter_le hs)).comp_of_map
    (parameter_measurable scale).aemeasurable

private theorem integral_window {scale : ℝ} (hs : 0 < scale)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : AEStronglyMeasurable f CircleMeasure) :
    (∫ t in Ioc (-scale * Real.pi) (scale * Real.pi), f (angleParameter scale t)) =
      ((2 * Real.pi * scale : ℝ) : ℂ) * ∫ θ, f θ ∂CircleMeasure := by
  have hm : AEStronglyMeasurable f
      (Measure.map (angleParameter scale) (volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi)))) := by
    rw [map_angleParameter_window hs]
    exact hf.smul_measure _
  rw [restrict_Ioc_eq_restrict_Icc,
    ← integral_map (angleParameter_measurable scale).aemeasurable hm,
    map_angleParameter_window hs, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi * scale)]
  exact Complex.real_smul

/-- Exact Fourier integral transport for a raw L² function vanishing off
the true half-open window. Only almost-everywhere measurability is needed. -/
theorem integral_fourier {u : ℝ → ℝ} (hu : MemLp u 2 volume)
    {scale : ℝ} (hs : 0 < scale)
    (hzero : ∀ t ∉ Ioc (-scale * Real.pi) (scale * Real.pi), u t = 0) (n : ℤ) :
    (∫ t, (u t : ℂ) * fourier (-n) (angleParameter scale t)) =
      ((2 * Real.pi * scale : ℝ) : ℂ) *
        fourierCoeff (fun θ ↦ (u (parameter scale θ) : ℂ)) n := by
  let f : AddCircle (2 * Real.pi) → ℂ :=
    fun θ ↦ fourier (-n) θ * (u (parameter scale θ) : ℂ)
  have hf : AEStronglyMeasurable f CircleMeasure :=
    (fourier (-n)).continuous.aestronglyMeasurable.mul (memLp_parameter hu hs).ofReal.aestronglyMeasurable
  calc
    _ = ∫ t in Ioc (-scale * Real.pi) (scale * Real.pi),
        (u t : ℂ) * fourier (-n) (angleParameter scale t) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [hzero t ht, Complex.ofReal_zero, zero_mul]
    _ = ∫ t in Ioc (-scale * Real.pi) (scale * Real.pi), f (angleParameter scale t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      dsimp only [f]
      rw [parameter_angleParameter hs ht, mul_comm]
    _ = _ := by simpa only [fourierCoeff, smul_eq_mul, f] using integral_window hs hf

private theorem fourier_angle_smooth (scale : ℝ) (n : ℤ) :
    ContDiff ℝ ∞ (fun t ↦ fourier (-n) (angleParameter scale t)) := by
  simp only [angleParameter, fourier_coe_apply]
  have hc : ContDiff ℝ ∞ (fun t : ℝ ↦ ((t / scale + Real.pi : ℝ) : ℂ)) :=
    (@RCLike.ofRealCLM ℂ _).contDiff.comp ((contDiff_id.div_const scale).add contDiff_const)
  exact ((contDiff_const.mul hc).div_const _).cexp

private theorem fourier_angle_deriv {scale : ℝ} (hs : 0 < scale) (n : ℤ) (t : ℝ) :
    deriv (fun x ↦ fourier (-n) (angleParameter scale x)) t =
      (-Complex.I * (n : ℂ) / (scale : ℂ)) * fourier (-n) (angleParameter scale t) := by
  have H := (hasDerivAt_fourier (2 * Real.pi) (-n) (t / scale + Real.pi)).scomp t
    (((hasDerivAt_id t).div_const scale).add_const Real.pi)
  convert H.deriv using 1
  · rfl
  · simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div,
      Complex.ofReal_one, Int.cast_neg, angleParameter]
    field_simp

/-- The actual weak line identity yields every angular Fourier derivative
coefficient, with the scale factor and with the zero mode included. -/
theorem coeff_of_weakLine {u v : ℝ → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (h : HasWeakLineDerivAt volume u v 1)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v)
    {scale : ℝ} (hs : 0 < scale)
    (huzero : ∀ t ∉ Ioc (-scale * Real.pi) (scale * Real.pi), u t = 0)
    (hvzero : ∀ t ∉ Ioc (-scale * Real.pi) (scale * Real.pi), v t = 0) (n : ℤ) :
    (scale : ℂ) * fourierCoeff (fun θ ↦ (v (parameter scale θ) : ℂ)) n =
      Complex.I * (n : ℂ) * fourierCoeff (fun θ ↦ (u (parameter scale θ) : ℂ)) n := by
  have H := WeakLineComplexTest.complex_smooth_test hu hv h huc hvc (fourier_angle_smooth scale n)
  simp_rw [fourier_angle_deriv hs,
    show ∀ t, (u t : ℂ) * ((-Complex.I * (n : ℂ) / (scale : ℂ)) *
      fourier (-n) (angleParameter scale t)) =
      (-Complex.I * (n : ℂ) / (scale : ℂ)) *
        ((u t : ℂ) * fourier (-n) (angleParameter scale t)) from fun t ↦ by ring] at H
  rw [integral_const_mul, integral_fourier hu hs huzero, integral_fourier hv hs hvzero] at H
  have hs0 : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hB : ((2 * Real.pi * scale : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp at H
  exact (neg_inj.mp H).symm

/-- Any actual circle L² representatives with the literal parameter
readings form an angular weak pair. This allows direct use for operators
whose synthesis equality is known only almost everywhere. -/
theorem weakAngular_of_weakLine {u v : ℝ → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (h : HasWeakLineDerivAt volume u v 1)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v)
    {scale : ℝ} (hs : 0 < scale)
    (huzero : ∀ t ∉ Ioc (-scale * Real.pi) (scale * Real.pi), u t = 0)
    (hvzero : ∀ t ∉ Ioc (-scale * Real.pi) (scale * Real.pi), v t = 0)
    {F G : CircleL2}
    (hF : (F : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] u ∘ parameter scale)
    (hG : (G : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      fun θ ↦ scale * v (parameter scale θ)) :
    HasWeakAngularDeriv (complexify F) (complexify G) := by
  have hFc : (complexify F : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure]
      fun θ ↦ (u (parameter scale θ) : ℂ) := by
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) F, hF] with θ hc hr
    change (complexify F) θ = (F θ : ℂ) at hc
    exact hc.trans (congrArg ((↑) : ℝ → ℂ) hr)
  have hGc : (complexify G : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure]
      fun θ ↦ (scale : ℂ) * (v (parameter scale θ) : ℂ) := by
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) G, hG] with θ hc hr
    change (complexify G) θ = (G θ : ℂ) at hc
    rw [hc, hr, Complex.ofReal_mul]
  apply hasWeakAngularDeriv_of_coeff
  intro n
  rw [congrFun (fourierCoeff_congr_ae hFc) n, congrFun (fourierCoeff_congr_ae hGc) n,
    fourierCoeff.const_mul]
  exact coeff_of_weakLine hu hv h huc hvc hs huzero hvzero n

end SteklovLean.BoundaryWeakPeriodization

section AxiomCheck

/-- info: 'SteklovLean.BoundaryWeakPeriodization.integral_fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakPeriodization.integral_fourier

/-- info: 'SteklovLean.BoundaryWeakPeriodization.coeff_of_weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakPeriodization.coeff_of_weakLine

/-- info: 'SteklovLean.BoundaryWeakPeriodization.weakAngular_of_weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakPeriodization.weakAngular_of_weakLine

end AxiomCheck
