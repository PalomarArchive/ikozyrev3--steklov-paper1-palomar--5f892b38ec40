module

public import SteklovLean.BeltramiH2Derivative

@[expose] public section

/-! True second derivatives and Laplacian of H2 decoding with quantitative L2 bounds. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution SchwartzMap
open scoped SchwartzMap LineDeriv Laplacian
namespace SteklovLean.BeltramiH2SecondDerivative
open BeltramiL2Resolvent BeltramiH2Coordinates BeltramiH2Derivative

def secondSymbol (v w ξ : ℂ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) * Complex.I)^2 * (inner ℝ ξ v : ℂ) *
    (inner ℝ ξ w : ℂ) * inverseWeight ξ

theorem secondSymbol_bound (v w ξ : ℂ) :
    ‖secondSymbol v w ξ‖ ≤ (2 * Real.pi)^2 * ‖v‖ * ‖w‖ := by
  have hp : 0 < (1 + ‖ξ‖^2 : ℝ) := by positivity
  have hiw : ‖inverseWeight ξ‖ = (1 + ‖ξ‖^2)⁻¹ := by
    change ‖((1 + ‖ξ‖^2 : ℝ) : ℂ)⁻¹‖ = _
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hratio : ‖ξ‖^2 / (1 + ‖ξ‖^2) ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hv : ‖(inner ℝ ξ v : ℂ)‖ ≤ ‖ξ‖*‖v‖ := by
    simpa only [Complex.norm_real] using norm_inner_le_norm ξ v
  have hw : ‖(inner ℝ ξ w : ℂ)‖ ≤ ‖ξ‖*‖w‖ := by
    simpa only [Complex.norm_real] using norm_inner_le_norm ξ w
  have hc : ‖((2 * Real.pi : ℝ) : ℂ) * Complex.I‖ = 2 * Real.pi := by
    simp [abs_of_nonneg Real.pi_pos.le]
  calc
    ‖secondSymbol v w ξ‖ = (2 * Real.pi)^2 * ‖(inner ℝ ξ v : ℂ)‖ *
        ‖(inner ℝ ξ w : ℂ)‖ * (1+‖ξ‖^2)⁻¹ := by
      simp only [secondSymbol, norm_mul, norm_pow, hc, hiw]
    _ ≤ (2 * Real.pi)^2 * (‖ξ‖*‖v‖) * (‖ξ‖*‖w‖) * (1+‖ξ‖^2)⁻¹ := by gcongr
    _ = ((2 * Real.pi)^2 * ‖v‖ * ‖w‖) * (‖ξ‖^2/(1+‖ξ‖^2)) := by ring
    _ ≤ ((2 * Real.pi)^2 * ‖v‖ * ‖w‖) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := mul_one _

theorem secondSymbol_memLp_top (v w : ℂ) : MemLp (secondSymbol v w) ⊤ volume :=
  memLp_top_of_bound (by unfold secondSymbol inverseWeight; fun_prop)
    ((2 * Real.pi)^2 * ‖v‖ * ‖w‖) (Eventually.of_forall (secondSymbol_bound v w))

def second (v w : ℂ) : PlaneL2 →L[ℂ] PlaneL2 :=
  (Lp.fourierTransformₗᵢ ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (multiplier (secondSymbol v w) (secondSymbol_memLp_top v w))

theorem fourier_second (v w : ℂ) (g : PlaneL2) :
    𝓕 (second v w g) = multiplier (secondSymbol v w) (secondSymbol_memLp_top v w) g :=
  (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply _

theorem second_bound (v w : ℂ) (g : PlaneL2) :
    ‖second v w g‖ ≤ ((2 * Real.pi)^2 * ‖v‖ * ‖w‖) * ‖g‖ := by
  change ‖(Lp.fourierTransformₗᵢ ℂ ℂ).symm
    (multiplier (secondSymbol v w) (secondSymbol_memLp_top v w) g)‖ ≤ _
  rw [(Lp.fourierTransformₗᵢ ℂ ℂ).symm.norm_map]
  exact ((multiplier _ _).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right
      (multiplier_bound _ _ (by positivity) (secondSymbol_bound v w)) (norm_nonneg g))

/-- Actual iterated spatial derivatives, ordered v then w, of SAME decode(g). -/
theorem second_identity (v w : ℂ) (g : PlaneL2) :
    ∂_{w} (∂_{v} (Lp.toTemperedDistribution (decode g))) =
      Lp.toTemperedDistribution (second v w g) := by
  rw [derivative_identity]
  have hF : 𝓕 (∂_{w} (Lp.toTemperedDistribution (derivative v g))) =
      𝓕 (Lp.toTemperedDistribution (second v w g)) := by
    rw [TemperedDistribution.fourier_lineDerivOp_eq,
      Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq,
      fourier_derivative, fourier_second]
    have hin : (fun ξ : ℂ ↦ (inner ℝ ξ w : ℂ)).HasTemperateGrowth := by fun_prop
    ext φ
    simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply, smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [multiplier_ae (derivativeSymbol v) (derivativeSymbol_memLp_top v) g,
      multiplier_ae (secondSymbol v w) (secondSymbol_memLp_top v w) g] with ξ h0 h1
    simp only [SchwartzMap.smulLeftCLM_apply_apply hin, smul_eq_mul, h0, h1]
    change ((2 * Real.pi : ℂ) * Complex.I) *
      (((inner ℝ ξ w : ℂ) * φ ξ) * (derivativeSymbol v ξ * g ξ)) =
      φ ξ * (secondSymbol v w ξ * g ξ)
    unfold derivativeSymbol secondSymbol
    push_cast
    ring
  simpa only [fourierInv_fourier_eq] using congrArg (fun f : 𝓢'(ℂ,ℂ) ↦ 𝓕⁻ f) hF

/-- A literal sum of true second derivative operators. -/
def laplace : PlaneL2 →L[ℂ] PlaneL2 := second 1 1 + second Complex.I Complex.I

theorem laplace_bound (g : PlaneL2) :
    ‖laplace g‖ ≤ (2 * (2 * Real.pi)^2) * ‖g‖ := by
  change ‖second 1 1 g + second Complex.I Complex.I g‖ ≤ _
  have h0 := second_bound 1 1 g
  have hI := second_bound Complex.I Complex.I g
  simp only [norm_one, Complex.norm_I, mul_one] at h0 hI
  have ht := (norm_add_le (second 1 1 g) (second Complex.I Complex.I g)).trans (add_le_add h0 hI)
  nlinarith

/-- The constructed bounded slot is the TRUE Laplacian on the actual complex
Hilbert plane, with its actual orthonormal directions 1 and i. -/
theorem laplace_identity (g : PlaneL2) :
    Δ (Lp.toTemperedDistribution (decode g)) = Lp.toTemperedDistribution (laplace g) := by
  rw [TemperedDistribution.laplacian_eq_sum Complex.orthonormalBasisOneI]
  simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [second_identity, second_identity]
  change Lp.toTemperedDistribution (second 1 1 g) +
    Lp.toTemperedDistribution (second Complex.I Complex.I g) =
    Lp.toTemperedDistribution (second 1 1 g + second Complex.I Complex.I g)
  exact (map_add (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2) _ _).symm
end SteklovLean.BeltramiH2SecondDerivative
/-- info: 'SteklovLean.BeltramiH2SecondDerivative.secondSymbol_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2SecondDerivative.secondSymbol_bound
/-- info: 'SteklovLean.BeltramiH2SecondDerivative.second_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2SecondDerivative.second_bound
/-- info: 'SteklovLean.BeltramiH2SecondDerivative.second_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2SecondDerivative.second_identity
/-- info: 'SteklovLean.BeltramiH2SecondDerivative.laplace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2SecondDerivative.laplace_bound
/-- info: 'SteklovLean.BeltramiH2SecondDerivative.laplace_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2SecondDerivative.laplace_identity
