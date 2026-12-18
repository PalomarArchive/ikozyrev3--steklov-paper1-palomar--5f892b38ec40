module

public import SteklovLean.BeurlingWeightedL2
public import SteklovLean.ModelSobolevEmbedding

@[expose] public section

/-! Quantitative bounded continuous synthesis from an actual weighted Fourier L2 slot. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution SchwartzMap
open scoped SchwartzMap BoundedContinuousFunction
namespace SteklovLean.WeightedFourierSynthesis
open BeltramiL2Resolvent BeurlingWeightedL2

/-- Fixed inverse-weight L2 slot gives a genuine bounded synthesis operator. -/
def synthesis (v : PlaneL2) : PlaneL2 →L[ℂ] (ℂ →ᵇ ℂ) :=
  (Real.Lp.fourierTransformInvCLM ℂ ℂ).comp
    ((ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 2 1 v)

/-- The SAME L2 function has a bounded continuous distributional representative
with an explicit operator-norm bound. No scalar smoothness or pointwise estimate
is assumed; only its true weighted Fourier L2 slot and inverse weight are used. -/
theorem representative (w : ℂ → ℂ) (v : PlaneL2)
    (hinv : ∀ᵐ ξ ∂volume, v ξ * w ξ = 1)
    (h : PlaneL2) (hh : MemLp (frequency w h) 2 volume) :
    ∃ g : ℂ →ᵇ ℂ,
      (∀ φ : 𝓢(ℂ,ℂ), (Lp.toTemperedDistribution h) φ = ∫ z : ℂ, φ z * g z) ∧
      ‖g‖ ≤ ‖synthesis v‖ * ‖hh.toLp (frequency w h)‖ := by
  let f : PlaneL2 := hh.toLp (frequency w h)
  let u : Lp ℂ 1 (volume : Measure ℂ) :=
    (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 2 1 v f
  have hu : (u : ℂ → ℂ) =ᵐ[volume] (fun ξ ↦ (𝓕 h) ξ) := by
    have he := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder v f (r := 1)
    filter_upwards [he,hh.coeFn_toLp,hinv] with ξ he hf hi
    change ((ContinuousLinearMap.mul ℂ ℂ).holder 1 v f) ξ = _
    rw [he]
    change v ξ * f ξ = _
    change v ξ * (hh.toLp (frequency w h)) ξ = _
    rw [hf]
    change v ξ * (w ξ * (𝓕 h) ξ) = _
    rw [← mul_assoc,hi,one_mul]
  have hd : Lp.toTemperedDistribution u = Lp.toTemperedDistribution (𝓕 h) := by
    ext φ
    simp only [Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hu.mono fun ξ he ↦ by
      change φ ξ • u ξ = φ ξ • (𝓕 h) ξ
      rw [he])
  have hdist : Lp.toTemperedDistribution h = 𝓕⁻ (Lp.toTemperedDistribution u) := by
    rw [hd, ← Lp.fourier_toTemperedDistribution_eq, fourierInv_fourier_eq]
  refine ⟨synthesis v f,?_,(synthesis v).le_opNorm f⟩
  intro φ
  rw [hdist, fourierInv_apply, Lp.toTemperedDistribution_apply]
  simp only [fourierInv_coe]
  rw [ModelSobolevEmbedding.integral_fourierInv_smul_integrable φ (L1.integrable_coeFn u)]
  change (∫ z : ℂ, φ z * (𝓕⁻ (u : ℂ → ℂ)) z) = _
  change (∫ z : ℂ, φ z * (𝓕⁻ (u : ℂ → ℂ)) z) =
    ∫ z : ℂ, φ z * Real.Lp.fourierTransformInv u z
  rw [Real.Lp.coe_fourierTransformInv]

/-- Actual Beurling x correction has a bounded representative controlled by
TWICE the weighted norm of the true normalized solver h. -/
theorem xField_representative (w : ℂ → ℂ) (hw : AEStronglyMeasurable w volume)
    (v : PlaneL2) (hinv : ∀ᵐ ξ ∂volume, v ξ * w ξ = 1)
    (h : PlaneL2) (hh : MemLp (frequency w h) 2 volume) :
    ∃ g : ℂ →ᵇ ℂ,
      (∀ φ : 𝓢(ℂ,ℂ), (Lp.toTemperedDistribution (BeltramiDistributionCompatibility.xField h)) φ =
        ∫ z : ℂ, φ z * g z) ∧
      ‖g‖ ≤ 2 * ‖synthesis v‖ * ‖hh.toLp (frequency w h)‖ := by
  obtain ⟨hx,hxb⟩ := xField_bound w hw h hh
  obtain ⟨g,hg,hgb⟩ := representative w v hinv _ hx
  refine ⟨g,hg,hgb.trans ?_⟩
  calc
    ‖synthesis v‖ * ‖hx.toLp (frequency w (BeltramiDistributionCompatibility.xField h))‖ ≤
        ‖synthesis v‖ * (2 * ‖hh.toLp (frequency w h)‖) :=
      mul_le_mul_of_nonneg_left hxb (norm_nonneg _)
    _ = _ := by ring
end SteklovLean.WeightedFourierSynthesis
/-- info: 'SteklovLean.WeightedFourierSynthesis.representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeightedFourierSynthesis.representative
/-- info: 'SteklovLean.WeightedFourierSynthesis.xField_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeightedFourierSynthesis.xField_representative
