module

public import SteklovLean.BeltramiH2BeurlingDerivative
public import SteklovLean.BeltramiNormalizedH2Resolvent
public import SteklovLean.BeltramiH2PrimitiveH3

@[expose] public section

/-! Differentiated physical resolvent and true H2 gain for its SAME solution. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution SchwartzMap LineDeriv
open scoped SchwartzMap LineDeriv
namespace SteklovLean.BeltramiH2DerivativeGain
open BeltramiL2Resolvent BeltramiH2Coordinates BeltramiH2Derivative
open BeltramiH2ProductDerivative BeltramiH2Multiplication

/-- Differentiating the actual physical equation gives an actual L2 equation,
not merely a formal identity between unnamed distributional derivatives. -/
theorem differentiated_equation (m : 𝓢(ℂ,ℂ))
    (hm : HasCompactSupport (m : ℂ → ℂ)) (v : ℂ) (g q r : PlaneL2)
    (he : decode g - mulOp m (beurling (decode g)) = decode q)
    (hr : ∂_{v} (Lp.toTemperedDistribution (decode q)) =
      Lp.toTemperedDistribution (decode r)) :
    derivative v g - mulOp m (beurling (derivative v g)) =
      decode r + mulOp (∂_{v} m) (beurling (decode g)) := by
  have htd := congrArg (fun h : PlaneL2 ↦ ∂_{v} (Lp.toTemperedDistribution h)) he
  change ∂_{v} ((Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2)
    (decode g - mulOp m (beurling (decode g)))) = _ at htd
  rw [map_sub] at htd
  change ∂_{v} (Lp.toTemperedDistribution (decode g) -
    Lp.toTemperedDistribution (mulOp m (beurling (decode g)))) = _ at htd
  rw [sub_eq_add_neg, lineDerivOp_add, lineDerivOp_neg,
    BeltramiH2Derivative.derivative_identity,
    BeltramiH2BeurlingDerivative.product_derivative_identity m hm, hr] at htd
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))
  have hL : derivative v g -
      (mulOp (∂_{v} m) (beurling (decode g)) + mulOp m (beurling (derivative v g))) =
      decode r := by
    apply hinj
    rw [map_sub]
    change Lp.toTemperedDistribution (derivative v g) -
      Lp.toTemperedDistribution (mulOp (∂_{v} m) (beurling (decode g)) +
        mulOp m (beurling (derivative v g))) = Lp.toTemperedDistribution (decode r)
    simpa only [sub_eq_add_neg] using htd
  calc
    _ = (derivative v g -
      (mulOp (∂_{v} m) (beurling (decode g)) + mulOp m (beurling (derivative v g)))) +
      mulOp (∂_{v} m) (beurling (decode g)) := by abel
    _ = _ := by rw [hL]

/-- The old L2 derivative itself has H2 regularity: solve the differentiated
equation in H2 and identify it by uniqueness among ALL L2 solutions. Only the
original coefficient m is required small, not its derivative. -/
theorem derivative_H2 (m : 𝓢(ℂ,ℂ))
    (hm : HasCompactSupport (m : ℂ → ℂ)) (hq : bound m < 1)
    (v : ℂ) (g q r : PlaneL2)
    (he : decode g - mulOp m (beurling (decode g)) = decode q)
    (hr : ∂_{v} (Lp.toTemperedDistribution (decode q)) =
      Lp.toTemperedDistribution (decode r)) :
    MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight (derivative v g)) 2 volume := by
  let load : PlaneL2 := r + mulCoordinates (∂_{v} m) (multiplier symbol symbol_memLp g)
  have hmc : HasCompactSupport ((∂_{v} m : 𝓢(ℂ,ℂ)) : ℂ → ℂ) := by
    have hd : ((∂_{v} m : 𝓢(ℂ,ℂ)) : ℂ → ℂ) = (fun x ↦ fderiv ℝ m x v) := by
      funext x; simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [hd]
    exact ModelLocalizationLeibniz.hasCompactSupport_fderiv_dir hm v
  have hd : decode load = decode r + mulOp (∂_{v} m) (beurling (decode g)) := by
    change decode (r + mulCoordinates (∂_{v} m) (multiplier symbol symbol_memLp g)) = _
    rw [map_add,decode_mulCoordinates _ hmc,← beurling_decode]
  obtain ⟨h,hh,⟨hmem,hb⟩,hu⟩ := BeltramiH2Resolvent.exists_h2_solution m hm hq load
  have hder := differentiated_equation m hm v g q r he hr
  rw [← hd] at hder
  have hsame := hu (derivative v g) hder
  rwa [hsame]

/-- Every true first derivative of the SAME normalized H2 solution is again
H2. No derivative regularity is an input. -/
theorem normalized_derivative_H2 (m : 𝓢(ℂ,ℂ))
    (hm : HasCompactSupport (m : ℂ → ℂ)) (hq : bound m < 1)
    (h : PlaneL2)
    (hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1 + beurling h z)))
    (v : ℂ) :
    ∃ k : PlaneL2,
      ∂_{v} (Lp.toTemperedDistribution h) = Lp.toTemperedDistribution k ∧
      MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight k) 2 volume := by
  let g : PlaneL2 := hh.toLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h)
  have hd : decode g = h := decode_encode h hh
  have heq : decode g - mulOp m (beurling (decode g)) =
      decode (BeltramiNormalizedH2Resolvent.source m) := by
    rw [hd,BeltramiNormalizedH2Resolvent.decode_source]
    exact (equation_iff_ae m (m.memLp ⊤ volume) (m.memLp 2 volume) h).mpr he
  have hr : ∂_{v} (Lp.toTemperedDistribution
      (decode (BeltramiNormalizedH2Resolvent.source m))) =
      Lp.toTemperedDistribution (decode (BeltramiNormalizedH2Resolvent.source (∂_{v} m))) := by
    simp only [BeltramiNormalizedH2Resolvent.decode_source,
      Lp.toTemperedDistribution_toLp_eq,
      TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]
  refine ⟨derivative v g,?_,derivative_H2 m hm hq v g _ _ heq hr⟩
  rw [← hd]
  exact BeltramiH2Derivative.derivative_identity v g

/-- The SAME normalized solution gains one genuine global Sobolev order. -/
theorem normalized_H3 (m : 𝓢(ℂ,ℂ))
    (hm : HasCompactSupport (m : ℂ → ℂ)) (hq : bound m < 1)
    (h : PlaneL2)
    (hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1 + beurling h z))) :
    MemSobolev 3 2 (Lp.toTemperedDistribution h) := by
  have hbase : MemSobolev 2 2 (Lp.toTemperedDistribution h) := by
    rw [← decode_encode h hh]
    exact decode_memSobolev _
  have hdir (v : ℂ) : MemSobolev 2 2 (∂_{v} (Lp.toTemperedDistribution h)) := by
    obtain ⟨k,hk,hmk⟩ := normalized_derivative_H2 m hm hq h hh he v
    rw [hk,← decode_encode k hmk]
    exact decode_memSobolev _
  simpa only [show (2:ℝ)+1=3 by norm_num] using
    BeltramiH2PrimitiveH3.gain (s := 2) (Lp.toTemperedDistribution h)
      (hbase.mono (by norm_num)) (hdir 1) (hdir Complex.I)

end SteklovLean.BeltramiH2DerivativeGain
/-- info: 'SteklovLean.BeltramiH2DerivativeGain.differentiated_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2DerivativeGain.differentiated_equation
/-- info: 'SteklovLean.BeltramiH2DerivativeGain.derivative_H2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2DerivativeGain.derivative_H2

/-- info: 'SteklovLean.BeltramiH2DerivativeGain.normalized_derivative_H2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2DerivativeGain.normalized_derivative_H2

/-- info: 'SteklovLean.BeltramiH2DerivativeGain.normalized_H3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2DerivativeGain.normalized_H3
