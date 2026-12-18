module

public import SteklovLean.BeltramiH2ProductDerivative

@[expose] public section

/-! Exact Bessel/Laplacian relation and actual H2 coordinate inversion. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution SchwartzMap
open scoped SchwartzMap Laplacian
namespace SteklovLean.BeltramiH2Bessel
open BeltramiL2Resolvent BeltramiH2Coordinates BeltramiH2PointwiseControl

def factor : ℝ := ((2 * Real.pi)^2)⁻¹

/-- Exact Fourier-convention relation, on ALL tempered distributions. -/
theorem bessel_two (T : 𝓢'(ℂ,ℂ)) :
    besselPotential ℂ ℂ 2 T = T - factor • Δ T := by
  let Q := TemperedDistribution.fourierMultiplierCLM ℂ (fun ξ : ℂ ↦ ((‖ξ‖^2 : ℝ) : ℂ))
  have hB : besselPotential ℂ ℂ 2 T = T + Q T := by
    change TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : ℂ ↦ (((1+‖ξ‖^2 : ℝ)^((2:ℝ)/2) : ℝ) : ℂ)) T = T + Q T
    simp only [show (2:ℝ)/2=1 by norm_num, Real.rpow_one]
    have hw : (fun ξ : ℂ ↦ ((1+‖ξ‖^2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
    have hq : (fun ξ : ℂ ↦ ((‖ξ‖^2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
    ext φ
    simp only [TemperedDistribution.fourierMultiplierCLM_apply_apply, add_apply, Q]
    rw [← map_add]
    apply congrArg T
    have he : SchwartzMap.smulLeftCLM ℂ (fun ξ : ℂ ↦ ((1+‖ξ‖^2 : ℝ) : ℂ)) (𝓕⁻ φ) =
        𝓕⁻ φ + SchwartzMap.smulLeftCLM ℂ (fun ξ : ℂ ↦ ((‖ξ‖^2 : ℝ) : ℂ)) (𝓕⁻ φ) := by
      ext ξ
      simp only [SchwartzMap.smulLeftCLM_apply_apply hw,
        SchwartzMap.smulLeftCLM_apply_apply hq, add_apply, smul_eq_mul]
      push_cast
      ring
    rw [he,FourierTransform.fourier_add,fourier_fourierInv_eq]
  rw [hB,TemperedDistribution.laplacian_eq_fourierMultiplierCLM,smul_smul]
  have hc : factor * (-(2 * Real.pi)^2) = -1 := by
    unfold factor
    have hp : (2 * Real.pi)^2 ≠ 0 := by positivity
    field_simp
  rw [hc,neg_one_smul,sub_neg_eq_add]

/-- The weighted Fourier distribution of decoding is the literal coordinate. -/
theorem weighted_distribution (g : PlaneL2) :
    smulLeftCLM ℂ weight (Lp.toTemperedDistribution (𝓕 (decode g))) =
      Lp.toTemperedDistribution g := by
  have hw : weight.HasTemperateGrowth := by unfold weight; fun_prop
  ext φ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [weighted_decode_ae g] with ξ he
  simp only [SchwartzMap.smulLeftCLM_apply_apply hw,smul_eq_mul]
  change (weight ξ * φ ξ) * (𝓕 (decode g)) ξ = φ ξ * g ξ
  change weight ξ * (𝓕 (decode g)) ξ = g ξ at he
  calc
    _ = φ ξ * (weight ξ * (𝓕 (decode g)) ξ) := by ring
    _ = _ := by rw [he]

/-- The actual Bessel potential of decoding is inverse Plancherel of g. -/
theorem bessel_decode (g : PlaneL2) :
    besselPotential ℂ ℂ 2 (Lp.toTemperedDistribution (decode g)) =
      Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ ℂ ℂ).symm g) := by
  have hF : 𝓕 (besselPotential ℂ ℂ 2 (Lp.toTemperedDistribution (decode g))) =
      Lp.toTemperedDistribution g := by
    rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,Lp.fourier_toTemperedDistribution_eq]
    simp only [show (2:ℝ)/2=1 by norm_num, Real.rpow_one]
    exact weighted_distribution g
  have hI := congrArg (fun f : 𝓢'(ℂ,ℂ) ↦ 𝓕⁻ f) hF
  simpa only [fourierInv_fourier_eq,Lp.fourierInv_toTemperedDistribution_eq] using! hI

/-- Actual Bessel potential is injective, with no Sobolev regularity premise. -/
theorem bessel_injective : Function.Injective (besselPotential ℂ ℂ 2) := by
  intro f g h
  have hi := congrArg (besselPotential ℂ ℂ (-2)) h
  simpa using hi
end SteklovLean.BeltramiH2Bessel
/-- info: 'SteklovLean.BeltramiH2Bessel.bessel_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Bessel.bessel_two
/-- info: 'SteklovLean.BeltramiH2Bessel.weighted_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Bessel.weighted_distribution
/-- info: 'SteklovLean.BeltramiH2Bessel.bessel_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Bessel.bessel_decode
/-- info: 'SteklovLean.BeltramiH2Bessel.bessel_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Bessel.bessel_injective
