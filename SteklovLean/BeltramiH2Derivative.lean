module

public import SteklovLean.BeltramiH2Coordinates

@[expose] public section

/-! Actual first derivatives of H2 decoding, with global L2 norm bounds. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution SchwartzMap
open scoped SchwartzMap LineDeriv
namespace SteklovLean.BeltramiH2Derivative
open BeltramiL2Resolvent BeltramiH2Coordinates

def derivativeSymbol (v ξ : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (inner ℝ ξ v : ℂ) * inverseWeight ξ

theorem derivativeSymbol_bound (v ξ : ℂ) : ‖derivativeSymbol v ξ‖ ≤ 2 * Real.pi * ‖v‖ := by
  have hp : 0 < (1 + ‖ξ‖^2 : ℝ) := by positivity
  have hiw : ‖inverseWeight ξ‖ = (1 + ‖ξ‖^2)⁻¹ := by
    change ‖((1 + ‖ξ‖^2 : ℝ) : ℂ)⁻¹‖ = _
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hratio : ‖ξ‖ / (1 + ‖ξ‖^2) ≤ 1 := by
    apply (div_le_one hp).mpr
    nlinarith [sq_nonneg (‖ξ‖-1), norm_nonneg ξ]
  have hinner : ‖(inner ℝ ξ v : ℂ)‖ ≤ ‖ξ‖ * ‖v‖ := by
    simpa only [Complex.norm_real] using norm_inner_le_norm ξ v
  have hconst : ‖((2 * Real.pi : ℝ) : ℂ) * Complex.I‖ = 2 * Real.pi := by
    simp [norm_mul, abs_of_nonneg Real.pi_pos.le]
  calc
    ‖derivativeSymbol v ξ‖ = (2 * Real.pi) * ‖(inner ℝ ξ v : ℂ)‖ * (1+‖ξ‖^2)⁻¹ := by
      simp only [derivativeSymbol, ← mul_assoc, norm_mul, hconst, hiw]
    _ ≤ (2 * Real.pi) * (‖ξ‖*‖v‖) * (1+‖ξ‖^2)⁻¹ := by gcongr
    _ = (2 * Real.pi * ‖v‖) * (‖ξ‖/(1+‖ξ‖^2)) := by ring
    _ ≤ (2 * Real.pi * ‖v‖) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := mul_one _

theorem derivativeSymbol_memLp_top (v : ℂ) : MemLp (derivativeSymbol v) ⊤ volume :=
  memLp_top_of_bound (by unfold derivativeSymbol inverseWeight; fun_prop)
    (2 * Real.pi * ‖v‖) (Eventually.of_forall (derivativeSymbol_bound v))

def derivative (v : ℂ) : PlaneL2 →L[ℂ] PlaneL2 :=
  (Lp.fourierTransformₗᵢ ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (multiplier (derivativeSymbol v) (derivativeSymbol_memLp_top v))

theorem fourier_derivative (v : ℂ) (g : PlaneL2) :
    𝓕 (derivative v g) = multiplier (derivativeSymbol v) (derivativeSymbol_memLp_top v) g :=
  (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply _

theorem derivative_bound (v : ℂ) (g : PlaneL2) :
    ‖derivative v g‖ ≤ (2 * Real.pi * ‖v‖) * ‖g‖ := by
  change ‖(Lp.fourierTransformₗᵢ ℂ ℂ).symm
    (multiplier (derivativeSymbol v) (derivativeSymbol_memLp_top v) g)‖ ≤ _
  rw [(Lp.fourierTransformₗᵢ ℂ ℂ).symm.norm_map]
  exact ((multiplier _ _).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right
      (multiplier_bound _ _ (by positivity) (derivativeSymbol_bound v)) (norm_nonneg g))

/-- These bounded L2 slots are the TRUE spatial distributional derivatives
of decode(g), not independently prescribed jets. -/
theorem derivative_identity (v : ℂ) (g : PlaneL2) :
    ∂_{v} (Lp.toTemperedDistribution (decode g)) =
      Lp.toTemperedDistribution (derivative v g) := by
  have hF : 𝓕 (∂_{v} (Lp.toTemperedDistribution (decode g))) =
      𝓕 (Lp.toTemperedDistribution (derivative v g)) := by
    rw [TemperedDistribution.fourier_lineDerivOp_eq,
      Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq,
      fourier_decode, fourier_derivative]
    have hin : (fun ξ : ℂ ↦ (inner ℝ ξ v : ℂ)).HasTemperateGrowth := by fun_prop
    ext φ
    simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply, smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [multiplier_ae inverseWeight inverseWeight_memLp_top g,
      multiplier_ae (derivativeSymbol v) (derivativeSymbol_memLp_top v) g] with ξ h0 h1
    simp only [SchwartzMap.smulLeftCLM_apply_apply hin, smul_eq_mul, h0, h1]
    change ((2 * Real.pi : ℂ) * Complex.I) *
      (((inner ℝ ξ v : ℂ) * φ ξ) * (inverseWeight ξ * g ξ)) =
      φ ξ * (derivativeSymbol v ξ * g ξ)
    unfold derivativeSymbol
    push_cast
    ring
  simpa only [fourierInv_fourier_eq] using congrArg (fun f : 𝓢'(ℂ,ℂ) ↦ 𝓕⁻ f) hF
end SteklovLean.BeltramiH2Derivative
/-- info: 'SteklovLean.BeltramiH2Derivative.derivativeSymbol_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Derivative.derivativeSymbol_bound
/-- info: 'SteklovLean.BeltramiH2Derivative.derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Derivative.derivative_bound
/-- info: 'SteklovLean.BeltramiH2Derivative.derivative_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Derivative.derivative_identity
