module

public import SteklovLean.BeltramiPrimitiveAllOrders
public import SteklovLean.ComplexSobolevSmoothRepresentative

@[expose] public section

/-! Smoothness of the SAME continuous scalar from the actual canonical primitive. -/
noncomputable section
open MeasureTheory TemperedDistribution
open scoped SchwartzMap ContDiff
namespace SteklovLean.BeltramiSameScalarSmooth
open BeltramiL2Resolvent BeltramiTemperedPrimitive

/-- Upgrade the already selected scalar itself, retaining its classical
noncriticality and metric equation without constructing a different witness. -/
theorem contDiff (m : 𝓢(ℂ,ℂ)) (hm : HasCompactSupport (m : ℂ → ℂ))
    (hq : BeltramiH2Multiplication.bound m < 1) (h : PlaneL2)
    (hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1 + beurling h z)))
    (χ : 𝓢(ℂ,ℂ)) (hc : HasCompactSupport (χ : ℂ → ℂ)) (w : PlaneL2)
    (hw : smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h) = Lp.toTemperedDistribution w)
    (u : ℂ → ℝ) (hu : Continuous u)
    (hae : (fun z : ℂ ↦ z.re+(w z).re) =ᵐ[volume] u) : ContDiff ℝ ∞ u := by
  apply ComplexSobolevSmoothRepresentative.scalar_contDiff w _ u hu hae
  intro n
  have H := BeltramiPrimitiveAllOrders.localized_all_orders m hm hq h hh he (n+2) χ hc
  rw [hw] at H
  simpa only [Nat.cast_add,Nat.cast_ofNat] using H

end SteklovLean.BeltramiSameScalarSmooth
/-- info: 'SteklovLean.BeltramiSameScalarSmooth.contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiSameScalarSmooth.contDiff
