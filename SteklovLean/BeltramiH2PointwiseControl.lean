module

public import SteklovLean.WeightedFourierSynthesis
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! Fixed H2 Fourier weight and a quantitative nonzero affine-field criterion. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution
open scoped SchwartzMap BoundedContinuousFunction
namespace SteklovLean.BeltramiH2PointwiseControl
open BeltramiL2Resolvent BeurlingWeightedL2 WeightedFourierSynthesis

def weight (ξ : ℂ) : ℂ := ((1 + ‖ξ‖^2 : ℝ) : ℂ)

theorem inverse_weight_memLp : MemLp (fun ξ : ℂ ↦ (((1 + ‖ξ‖^2 : ℝ)⁻¹) : ℂ)) 2 volume := by
  have hr : MemLp (fun ξ : ℂ ↦ (1 + ‖ξ‖^2 : ℝ)⁻¹) 2 volume := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    have hi := integrable_rpow_neg_one_add_norm_sq
      (E := ℂ) (μ := (volume : Measure ℂ)) (r := 4) (by norm_num [Complex.finrank_real_complex])
    convert hi using 1
    ext ξ
    norm_num [Real.rpow_neg, Real.rpow_natCast, inv_pow]
  convert (hr.ofReal (K := ℂ)) using 1
  ext ξ
  simp

def inverseSlot : PlaneL2 := inverse_weight_memLp.toLp _

theorem inverse_identity : ∀ᵐ ξ ∂volume, inverseSlot ξ * weight ξ = 1 := by
  filter_upwards [inverse_weight_memLp.coeFn_toLp] with ξ hξ
  change (inverse_weight_memLp.toLp _) ξ * weight ξ = 1
  rw [hξ]
  unfold weight
  norm_cast
  exact inv_mul_cancel₀ (by positivity)

/-- A fixed finite constant, defined by the actual bounded synthesis operator. -/
def embeddingConstant : ℝ := ‖synthesis inverseSlot‖

/-- H2 weighted Fourier size controls the actual x correction uniformly.
This is an analytic criterion; a bound for the metric solver is not assumed proved. -/
theorem xField_control (h : PlaneL2) (hh : MemLp (frequency weight h) 2 volume) :
    ∃ g : ℂ →ᵇ ℂ,
      (∀ φ : 𝓢(ℂ,ℂ), (Lp.toTemperedDistribution (BeltramiDistributionCompatibility.xField h)) φ =
        ∫ z : ℂ, φ z * g z) ∧
      ‖g‖ ≤ 2 * embeddingConstant * ‖hh.toLp (frequency weight h)‖ := by
  exact xField_representative weight (by unfold weight; fun_prop) inverseSlot inverse_identity h hh

/-- A proved sufficiently small H2 Fourier norm guarantees strict positivity
of the affine x component at EVERY point of its actual continuous representative.
No claim is made that mere L-infinity smallness of the coefficient suffices. -/
theorem positive_affine_x (h : PlaneL2) (hh : MemLp (frequency weight h) 2 volume)
    (hsmall : 2 * embeddingConstant * ‖hh.toLp (frequency weight h)‖ < 1) :
    ∃ g : ℂ →ᵇ ℂ,
      (∀ φ : 𝓢(ℂ,ℂ), (Lp.toTemperedDistribution (BeltramiDistributionCompatibility.xField h)) φ =
        ∫ z : ℂ, φ z * g z) ∧
      (∀ z : ℂ, 0 < 1 + (g z).re) := by
  obtain ⟨g,hg,hb⟩ := xField_control h hh
  refine ⟨g,hg,?_⟩
  intro z
  have hpt := g.norm_coe_le_norm z
  have hre := Complex.abs_re_le_norm (g z)
  have hn := neg_le_abs (g z).re
  linarith
end SteklovLean.BeltramiH2PointwiseControl
/-- info: 'SteklovLean.BeltramiH2PointwiseControl.inverse_weight_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2PointwiseControl.inverse_weight_memLp
/-- info: 'SteklovLean.BeltramiH2PointwiseControl.inverse_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2PointwiseControl.inverse_identity
/-- info: 'SteklovLean.BeltramiH2PointwiseControl.xField_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2PointwiseControl.xField_control
/-- info: 'SteklovLean.BeltramiH2PointwiseControl.positive_affine_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2PointwiseControl.positive_affine_x
