module

public import SteklovLean.BeltramiH2Resolvent

@[expose] public section

/-! Actual normalized H2 Beltrami solution from compact coefficient derivative control. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution
open scoped SchwartzMap Laplacian BoundedContinuousFunction
namespace SteklovLean.BeltramiNormalizedH2Resolvent
open BeltramiL2Resolvent BeltramiH2Coordinates BeltramiH2ProductDerivative
open BeltramiH2Multiplication BeltramiH2Bessel BeltramiH2Resolvent

def source (m : 𝓢(ℂ,ℂ)) : PlaneL2 :=
  (Lp.fourierTransformₗᵢ ℂ ℂ) (m.toLp 2 volume - factor • (Δ m : 𝓢(ℂ,ℂ)).toLp 2 volume)

/-- The literal coefficient, not an arbitrary surrogate load, is recovered. -/
theorem decode_source (m : 𝓢(ℂ,ℂ)) : decode (source m) = m.toLp 2 volume := by
  let r : PlaneL2 := m.toLp 2 volume - factor • (Δ m : 𝓢(ℂ,ℂ)).toLp 2 volume
  have hd : besselPotential ℂ ℂ 2 (Lp.toTemperedDistribution (decode (source m))) =
      Lp.toTemperedDistribution r := by
    rw [bessel_decode]
    change Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ ℂ ℂ).symm
      ((Lp.fourierTransformₗᵢ ℂ ℂ) r)) = _
    rw [(Lp.fourierTransformₗᵢ ℂ ℂ).symm_apply_apply]
  have hm : besselPotential ℂ ℂ 2 (Lp.toTemperedDistribution (m.toLp 2 volume)) =
      Lp.toTemperedDistribution r := by
    rw [bessel_two]
    change _ = (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2)
      (m.toLp 2 volume - factor • (Δ m : 𝓢(ℂ,ℂ)).toLp 2 volume)
    rw [map_sub,ContinuousLinearMap.map_smul_of_tower]
    simp only [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_toLp_eq,
      TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))
  exact hinj (bessel_injective (hd.trans hm.symm))

theorem source_bound (m : 𝓢(ℂ,ℂ)) :
    ‖source m‖ ≤ ‖m.toLp 2 volume‖ + factor * ‖(Δ m : 𝓢(ℂ,ℂ)).toLp 2 volume‖ := by
  unfold source
  rw [(Lp.fourierTransformₗᵢ ℂ ℂ).norm_map]
  have ht := norm_sub_le (m.toLp 2 volume) (factor • (Δ m : 𝓢(ℂ,ℂ)).toLp 2 volume)
  simpa only [norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ factor by unfold factor; positivity)] using ht

/-- Construct the TRUE normalized equation h=m*(1+B h) with an actual H2
norm bound. Small coefficient derivative bound is explicit and analytic;
its satisfaction by rescaled original geometry remains a separate task. -/
theorem exists_normalized (m : 𝓢(ℂ,ℂ)) (hm : HasCompactSupport (m : ℂ → ℂ))
    (hq : bound m < 1) :
    ∃ h : PlaneL2,
      ((h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1+beurling h z))) ∧
      (∃ hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume,
        ‖hh.toLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h)‖ ≤
          (‖m.toLp 2 volume‖ + factor * ‖(Δ m : 𝓢(ℂ,ℂ)).toLp 2 volume‖) / (1-bound m)) ∧
      (∀ h' : PlaneL2,
        ((h' : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1+beurling h' z))) → h'=h) := by
  obtain ⟨h,he,⟨hh,hb⟩,hu⟩ := exists_h2_solution m hm hq (source m)
  rw [decode_source] at he hu
  have heAE := (equation_iff_ae m (m.memLp ⊤ volume) (m.memLp 2 volume) h).mp he
  refine ⟨h,heAE,⟨hh,hb.trans ?_⟩,?_⟩
  · exact (div_le_div_iff_of_pos_right (sub_pos.mpr hq)).mpr (source_bound m)
  · intro h' he'
    exact hu h' ((equation_iff_ae m (m.memLp ⊤ volume) (m.memLp 2 volume) h').mpr he')
/-- Actual normalized solution and continuous affine field positivity from
EXPLICIT coefficient norm inequalities, not an assumed nonzero differential. -/
theorem exists_positive_affine (m : 𝓢(ℂ,ℂ)) (hm : HasCompactSupport (m : ℂ → ℂ))
    (hq : bound m < 1)
    (hsmall : 2 * BeltramiH2PointwiseControl.embeddingConstant *
      ((‖m.toLp 2 volume‖ + factor * ‖(Δ m : 𝓢(ℂ,ℂ)).toLp 2 volume‖) / (1-bound m)) < 1) :
    ∃ (h : PlaneL2) (g : ℂ →ᵇ ℂ),
      ((h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1+beurling h z))) ∧
      (∀ φ : 𝓢(ℂ,ℂ), (Lp.toTemperedDistribution (BeltramiDistributionCompatibility.xField h)) φ =
        ∫ z : ℂ, φ z * g z) ∧ (∀ z : ℂ, 0 < 1 + (g z).re) ∧
      (∀ h' : PlaneL2,
        ((h' : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1+beurling h' z))) → h'=h) := by
  obtain ⟨h,he,⟨hh,hb⟩,hu⟩ := exists_normalized m hm hq
  have hc : 0 ≤ 2 * BeltramiH2PointwiseControl.embeddingConstant := by
    unfold BeltramiH2PointwiseControl.embeddingConstant
    positivity
  have hs : 2 * BeltramiH2PointwiseControl.embeddingConstant *
      ‖hh.toLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h)‖ < 1 :=
    (mul_le_mul_of_nonneg_left hb hc).trans_lt hsmall
  obtain ⟨g,hg,hpos⟩ := BeltramiH2PointwiseControl.positive_affine_x h hh hs
  exact ⟨h,g,he,hg,hpos,hu⟩

end SteklovLean.BeltramiNormalizedH2Resolvent
/-- info: 'SteklovLean.BeltramiNormalizedH2Resolvent.decode_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiNormalizedH2Resolvent.decode_source
/-- info: 'SteklovLean.BeltramiNormalizedH2Resolvent.source_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiNormalizedH2Resolvent.source_bound
/-- info: 'SteklovLean.BeltramiNormalizedH2Resolvent.exists_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiNormalizedH2Resolvent.exists_normalized

/-- info: 'SteklovLean.BeltramiNormalizedH2Resolvent.exists_positive_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiNormalizedH2Resolvent.exists_positive_affine
