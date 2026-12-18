module

public import SteklovLean.BeltramiH2ProductDerivative

@[expose] public section

/-! True spatial derivative commutation for the actual Beurling multiplier. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution SchwartzMap
open scoped SchwartzMap LineDeriv
namespace SteklovLean.BeltramiH2BeurlingDerivative
open BeltramiL2Resolvent BeltramiH2Coordinates BeltramiH2Derivative

/-- Equality of actual spatial L2 derivative slots, obtained from commuting
bounded frequency multipliers, not an assumed distributional commutator. -/
theorem beurling_derivative (v : ℂ) (g : PlaneL2) :
    beurling (derivative v g) = derivative v (multiplier symbol symbol_memLp g) := by
  apply (Lp.fourierTransformₗᵢ ℂ ℂ).injective
  change 𝓕 (beurling (derivative v g)) =
    𝓕 (derivative v (multiplier symbol symbol_memLp g))
  rw [fourier_beurling, fourier_derivative, fourier_derivative]
  apply Lp.ext
  filter_upwards [multiplier_ae symbol symbol_memLp
      (multiplier (derivativeSymbol v) (derivativeSymbol_memLp_top v) g),
    multiplier_ae (derivativeSymbol v) (derivativeSymbol_memLp_top v)
      (multiplier symbol symbol_memLp g),
    multiplier_ae (derivativeSymbol v) (derivativeSymbol_memLp_top v) g,
    multiplier_ae symbol symbol_memLp g] with ξ h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

/-- The derivative of the SAME transformed H2 function is Beurling applied
to its true L2 derivative. -/
theorem derivative_identity (v : ℂ) (g : PlaneL2) :
    ∂_{v} (Lp.toTemperedDistribution (beurling (decode g))) =
      Lp.toTemperedDistribution (beurling (derivative v g)) := by
  rw [beurling_decode, BeltramiH2Derivative.derivative_identity, beurling_derivative]

/-- True derivative of the physical variable-coefficient Beurling term.
Every slot is an actual spatial L2 function. -/
theorem product_derivative_identity (m : 𝓢(ℂ,ℂ))
    (hm : HasCompactSupport (m : ℂ → ℂ)) (v : ℂ) (g : PlaneL2) :
    ∂_{v} (Lp.toTemperedDistribution
      (BeltramiH2ProductDerivative.mulOp m (beurling (decode g)))) =
    Lp.toTemperedDistribution
      (BeltramiH2ProductDerivative.mulOp (∂_{v} m) (beurling (decode g)) +
       BeltramiH2ProductDerivative.mulOp m (beurling (derivative v g))) := by
  open BeltramiH2ProductDerivative BeltramiTemperedPrimitive in
    have hD : (fun x : ℂ ↦ fderiv ℝ m x v) = ((∂_{v} m : 𝓢(ℂ,ℂ)) : ℂ → ℂ) := by
      funext x
      simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [show Lp.toTemperedDistribution (mulOp m (beurling (decode g))) =
      smulLeftCLM ℂ (m : ℂ → ℂ) (Lp.toTemperedDistribution (beurling (decode g))) from
        multiplier_distribution m (m.memLp ⊤ volume) m.hasTemperateGrowth _]
    rw [ModelLocalizationLeibniz.lineDerivOp_smulLeftCLM v hm m.smooth',
      hD, derivative_identity]
    change _ = (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2) (_ + _)
    rw [map_add]
    change _ = Lp.toTemperedDistribution (mulOp (∂_{v} m) (beurling (decode g))) +
      Lp.toTemperedDistribution (mulOp m (beurling (derivative v g)))
    rw [show Lp.toTemperedDistribution (mulOp (∂_{v} m) (beurling (decode g))) = _ from
      multiplier_distribution _ ((∂_{v} m).memLp ⊤ volume)
        (∂_{v} m).hasTemperateGrowth _,
      show Lp.toTemperedDistribution (mulOp m (beurling (derivative v g))) = _ from
      multiplier_distribution m (m.memLp ⊤ volume) m.hasTemperateGrowth _]

end SteklovLean.BeltramiH2BeurlingDerivative
/-- info: 'SteklovLean.BeltramiH2BeurlingDerivative.beurling_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2BeurlingDerivative.beurling_derivative
/-- info: 'SteklovLean.BeltramiH2BeurlingDerivative.derivative_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2BeurlingDerivative.derivative_identity

/-- info: 'SteklovLean.BeltramiH2BeurlingDerivative.product_derivative_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2BeurlingDerivative.product_derivative_identity
