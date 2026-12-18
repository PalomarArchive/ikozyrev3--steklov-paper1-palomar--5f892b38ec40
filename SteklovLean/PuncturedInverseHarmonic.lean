module

public import SteklovLean.PuncturedInverseRemainder
public import SteklovLean.HarmonicPunctureGradient
public import SteklovLean.HorizontalCoordinateError

@[expose] public section

/-! # Harmonicity of the literal punctured horizontal remainder

Actual harmonicity of the inverse base coordinates is transported through
the fixed source isometry and reciprocal coordinate. The normalized first
horizontal coordinate makes this remainder purely imaginary.
-/
noncomputable section
open Set InnerProductSpace
open scoped Topology ContDiff
namespace SteklovLean.PuncturedInverseHarmonic
open ExteriorPunctureChart PuncturedInverseRemainder
open RegularEndHorizontalPeriod HorizontalConjugateMetric RegularEndGraph

/-- Harmonicity belongs to the imaginary part of the actual inverse remainder. -/
theorem harmonic_im (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (hh : HarmonicOnNhd e.symm e.target) {z : ℂ} (hz : z ≠ 0)
    (hy : baseComplex.symm z⁻¹ ∈ e.target) :
    HarmonicAt (fun w ↦ (remainder e w).im) z := by
  have hscalar := (hh _ hy).comp_CLM
    (Complex.imCLM.comp baseComplex.toContinuousLinearEquiv.toContinuousLinearMap)
  have hflat := HarmonicPlaneRegularity.harmonicAt_isometry baseComplex.symm hscalar
  have ha : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹) z := analyticAt_id.inv hz
  have hcomp := HarmonicPunctureGradient.harmonicAt_comp_analytic hflat ha
  have hsub := hcomp.sub ha.harmonicAt_im
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    Pi.sub_def, remainder, map_sub, baseComplex.apply_symm_apply, Complex.sub_im] using hsub

/-- Taking the imaginary part cannot enlarge the true differential norm. -/
theorem norm_fderiv_im_le (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    {z : ℂ} (hd : DifferentiableAt ℝ (remainder e) z) :
    ‖fderiv ℝ (fun w ↦ (remainder e w).im) z‖ ≤ ‖fderiv ℝ (remainder e) z‖ := by
  change ‖fderiv ℝ (Complex.imCLM ∘ remainder e) z‖ ≤ _
  rw [(Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  exact (Complex.abs_im_le_norm _).trans ((fderiv ℝ (remainder e) z).le_opNorm a)

/-- The exact first horizontal reading makes the normalized remainder purely imaginary. -/
theorem re_eq_zero (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    {u : WithLp 2 (ℝ × ℝ) → ℝ} (heq : ∀ x, e x = coordinateMap u x)
    {z : ℂ} (hy : baseComplex.symm z⁻¹ ∈ e.target) : (remainder e z).re = 0 := by
  have hcoord := HorizontalCoordinateError.coordinate_error_eq u (e.symm (baseComplex.symm z⁻¹))
  rw [← heq, e.right_inv hy] at hcoord
  have hfirst := congrArg firstHorizontal hcoord
  have hf : firstHorizontal (polarCoordinateOrthonormalBasis 1) = 0 := by
    simp [firstHorizontal]
  simp only [map_smul, hf, smul_zero] at hfirst
  simpa only [remainder, baseComplex_apply, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, sub_zero, add_zero, map_sub, Complex.sub_re, neg_sub] using (neg_eq_zero.mpr hfirst)

end SteklovLean.PuncturedInverseHarmonic

/-- info: 'SteklovLean.PuncturedInverseHarmonic.harmonic_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PuncturedInverseHarmonic.harmonic_im

/-- info: 'SteklovLean.PuncturedInverseHarmonic.norm_fderiv_im_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PuncturedInverseHarmonic.norm_fderiv_im_le

/-- info: 'SteklovLean.PuncturedInverseHarmonic.re_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PuncturedInverseHarmonic.re_eq_zero
