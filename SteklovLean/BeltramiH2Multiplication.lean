module

public import SteklovLean.BeltramiH2Bessel

@[expose] public section

/-! Actual bounded variable multiplication in complete H2 Fourier coordinates. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution
open scoped SchwartzMap
namespace SteklovLean.BeltramiH2Multiplication
open BeltramiL2Resolvent BeltramiH2Coordinates BeltramiH2Bessel BeltramiH2ProductDerivative

/-- Explicit coordinate operator; no choice of an H2 representative is used. -/
def mulCoordinates (m : 𝓢(ℂ,ℂ)) : PlaneL2 →L[ℂ] PlaneL2 :=
  (Lp.fourierTransformₗᵢ ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((mulOp m).comp decode - factor • productLaplace m)

def bound (m : 𝓢(ℂ,ℂ)) : ℝ :=
  size m + factor * (productConstant m 1 + productConstant m Complex.I)

theorem bound_nonneg (m : 𝓢(ℂ,ℂ)) : 0 ≤ bound m := by
  unfold bound productConstant size factor
  positivity

theorem mulCoordinates_bound (m : 𝓢(ℂ,ℂ)) (g : PlaneL2) :
    ‖mulCoordinates m g‖ ≤ bound m * ‖g‖ := by
  change ‖(Lp.fourierTransformₗᵢ ℂ ℂ)
    (mulOp m (decode g) - factor • productLaplace m g)‖ ≤ _
  rw [(Lp.fourierTransformₗᵢ ℂ ℂ).norm_map]
  have h0 := (mulOp_bound m (decode g)).trans
    (mul_le_mul_of_nonneg_left (decode_bound g) (apply_nonneg _ _))
  have hD := mul_le_mul_of_nonneg_left (productLaplace_bound m g)
    (show 0 ≤ factor by unfold factor; positivity)
  have ht := norm_sub_le (mulOp m (decode g)) (factor • productLaplace m g)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ factor by unfold factor; positivity)] at ht
  have h := ht.trans (add_le_add h0 hD)
  unfold bound
  nlinarith

/-- Exact multiplication intertwining: decoding the coordinate operator gives
literal physical multiplication of the SAME decoded function. -/
theorem decode_mulCoordinates (m : 𝓢(ℂ,ℂ)) (hm : HasCompactSupport (m : ℂ → ℂ))
    (g : PlaneL2) : decode (mulCoordinates m g) = mulOp m (decode g) := by
  let r : PlaneL2 := mulOp m (decode g) - factor • productLaplace m g
  have hdec : besselPotential ℂ ℂ 2 (Lp.toTemperedDistribution (decode (mulCoordinates m g))) =
      Lp.toTemperedDistribution r := by
    rw [bessel_decode]
    change Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ ℂ ℂ).symm
      ((Lp.fourierTransformₗᵢ ℂ ℂ) r)) = _
    rw [(Lp.fourierTransformₗᵢ ℂ ℂ).symm_apply_apply]
  have hprod : besselPotential ℂ ℂ 2 (Lp.toTemperedDistribution (mulOp m (decode g))) =
      Lp.toTemperedDistribution r := by
    rw [bessel_two, productLaplace_identity m hm]
    change _ = (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2)
      (mulOp m (decode g) - factor • productLaplace m g)
    rw [map_sub, ContinuousLinearMap.map_smul_of_tower]
    rfl
  have hTD := bessel_injective (hdec.trans hprod.symm)
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))
  exact hinj hTD

/-- True weighted norm of physical multiplication obeys the proved explicit
coefficient-derivative bound, with actual original Fourier slots. -/
theorem weighted_mul_bound (m : 𝓢(ℂ,ℂ)) (hm : HasCompactSupport (m : ℂ → ℂ))
    (g : PlaneL2) :
    ∃ hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight
        (mulOp m (decode g))) 2 volume,
      ‖hh.toLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight
        (mulOp m (decode g)))‖ ≤ bound m * ‖g‖ := by
  have he := decode_mulCoordinates m hm g
  have hh := weighted_decode_memLp (mulCoordinates m g)
  rw [he] at hh
  refine ⟨hh,?_⟩
  have hn := weighted_decode_norm (mulCoordinates m g)
  simp only [Lp.norm_toLp] at hn ⊢
  rw [he] at hn
  exact hn.trans_le (mulCoordinates_bound m g)
end SteklovLean.BeltramiH2Multiplication
/-- info: 'SteklovLean.BeltramiH2Multiplication.bound_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Multiplication.bound_nonneg
/-- info: 'SteklovLean.BeltramiH2Multiplication.mulCoordinates_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Multiplication.mulCoordinates_bound
/-- info: 'SteklovLean.BeltramiH2Multiplication.decode_mulCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Multiplication.decode_mulCoordinates
/-- info: 'SteklovLean.BeltramiH2Multiplication.weighted_mul_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Multiplication.weighted_mul_bound
