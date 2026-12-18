module

public import SteklovLean.BeltramiH2JetRegularity
public import SteklovLean.SobolevCompactMultiplier

@[expose] public section

/-! True arbitrary local Sobolev orders of the SAME canonical primitive. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter FourierTransform TemperedDistribution SchwartzMap LineDeriv
open scoped SchwartzMap LineDeriv
namespace SteklovLean.BeltramiPrimitiveAllOrders
open BeltramiL2Resolvent BeltramiH2Coordinates BeltramiH2Derivative
open BeltramiH2JetRegularity BeltramiTemperedPrimitive BeltramiDistributionCompatibility

/-- Actual Beurling preserves the genuine finite spatial derivative hierarchy. -/
theorem beurling_regular {n : ℕ} {h : PlaneL2} (hh : Regular n h) : Regular n (beurling h) := by
  induction n generalizing h with
  | zero =>
    obtain ⟨g,rfl⟩ := hh
    exact ⟨multiplier symbol symbol_memLp g,(beurling_decode g).symm⟩
  | succ n ih =>
    refine ⟨ih hh.1,fun v ↦ ?_⟩
    obtain ⟨k,hk,hkr⟩ := hh.2 v
    obtain ⟨g,hg⟩ := coordinate hh.1
    have hkg := derivative_unique g k v (by rw [hg]; exact hk)
    refine ⟨beurling k,?_,ih hkr⟩
    rw [← hg,← hkg]
    exact BeltramiH2BeurlingDerivative.derivative_identity v g

theorem fields_all_orders (m : 𝓢(ℂ,ℂ))
    (hm : HasCompactSupport (m : ℂ → ℂ)) (hq : BeltramiH2Multiplication.bound m < 1)
    (h : PlaneL2)
    (hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1 + beurling h z)))
    (n : ℕ) :
    MemSobolev (n:ℝ) 2 (Lp.toTemperedDistribution (xField h)) ∧
    MemSobolev (n:ℝ) 2 (Lp.toTemperedDistribution (yField h)) := by
  have hr := normalized_regular m hm hq h hh he n
  have h0 := (BeltramiH2JetRegularity.memSobolev hr).mono (by linarith : (n:ℝ) ≤ (n:ℝ)+2)
  have hB := (BeltramiH2JetRegularity.memSobolev (beurling_regular hr)).mono
    (by linarith : (n:ℝ) ≤ (n:ℝ)+2)
  constructor
  · change MemSobolev (n:ℝ) 2 ((Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2) (h+beurling h))
    rw [map_add]
    exact h0.add hB
  · change MemSobolev (n:ℝ) 2 ((Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2)
      (Complex.I • (beurling h-h)))
    rw [map_smul,map_sub]
    exact (hB.sub h0).smul Complex.I

/-- Every compact smooth localization of the SAME constructed primitive has
EVERY natural Sobolev order, by genuine derivative gains and finite induction. -/
theorem localized_all_orders (m : 𝓢(ℂ,ℂ))
    (hm : HasCompactSupport (m : ℂ → ℂ)) (hq : BeltramiH2Multiplication.bound m < 1)
    (h : PlaneL2)
    (hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1 + beurling h z)))
    (n : ℕ) (χ : 𝓢(ℂ,ℂ)) (hc : HasCompactSupport (χ : ℂ → ℂ)) :
    MemSobolev (n:ℝ) 2 (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)) := by
  induction n generalizing χ with
  | zero => simpa only [Nat.cast_zero] using BeltramiLocalH1Potential.localized_H0 h χ
  | succ n ih =>
    obtain ⟨hX,hY⟩ := fields_all_orders m hm hq h hh he n
    have hx : MemSobolev (n:ℝ) 2 (∂_{(1:ℂ)} (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h))) := by
      rw [ModelLocalizationLeibniz.lineDerivOp_smulLeftCLM 1 hc χ.smooth',(partials_primitive h).1]
      exact (ih (∂_{(1:ℂ)} χ) (BeltramiH2PrimitiveH3.compact_derivative χ hc 1)).add
        (SobolevCompactMultiplier.memSobolev_mul n hc χ.smooth' hX)
    have hy : MemSobolev (n:ℝ) 2 (∂_{Complex.I} (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h))) := by
      rw [ModelLocalizationLeibniz.lineDerivOp_smulLeftCLM Complex.I hc χ.smooth',(partials_primitive h).2]
      exact (ih (∂_{Complex.I} χ) (BeltramiH2PrimitiveH3.compact_derivative χ hc Complex.I)).add
        (SobolevCompactMultiplier.memSobolev_mul n hc χ.smooth' hY)
    have H := BeltramiH2PrimitiveH3.gain (s := (n:ℝ)) _ ((ih χ hc).mono (by linarith)) hx hy
    simpa only [Nat.cast_succ] using H

end SteklovLean.BeltramiPrimitiveAllOrders
/-- info: 'SteklovLean.BeltramiPrimitiveAllOrders.beurling_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiPrimitiveAllOrders.beurling_regular
/-- info: 'SteklovLean.BeltramiPrimitiveAllOrders.fields_all_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiPrimitiveAllOrders.fields_all_orders
/-- info: 'SteklovLean.BeltramiPrimitiveAllOrders.localized_all_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiPrimitiveAllOrders.localized_all_orders
