module

public import SteklovLean.BeltramiL2Resolvent

@[expose] public section

/-! Exact spatial distributional compatibility of the actual Beurling field.
This is not yet a construction of a primitive or a smooth coordinate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter FourierTransform TemperedDistribution
open scoped SchwartzMap LineDeriv
namespace SteklovLean.BeltramiDistributionCompatibility
open BeltramiL2Resolvent

/-- The zero-frequency convention also satisfies this exact algebraic identity. -/
theorem frequency_symbol (ξ : ℂ) : ξ*symbol ξ=starRingEnd ℂ ξ := by
  by_cases h : ξ=0
  · simp [h]
  · rw [symbol,ite_eq_right h]
    field_simp

/-- Actual L2 Fourier readings give an equality of polynomial-multiplied
frequency distributions. No spatial derivative formula is assumed. -/
theorem frequency_distribution (h : PlaneL2) :
    smulLeftCLM ℂ (fun ξ : ℂ ↦ ξ) (Lp.toTemperedDistribution (𝓕 (beurling h))) =
    smulLeftCLM ℂ (fun ξ : ℂ ↦ starRingEnd ℂ ξ) (Lp.toTemperedDistribution (𝓕 h)) := by
  rw [fourier_beurling]
  have hid : (fun ξ : ℂ ↦ ξ).HasTemperateGrowth := by fun_prop
  have hconj : (fun ξ : ℂ ↦ starRingEnd ℂ ξ).HasTemperateGrowth :=
    Complex.conjCLE.hasTemperateGrowth
  ext φ
  simp only [smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [multiplier_ae symbol symbol_memLp (𝓕 h)] with ξ hξ
  simp only [SchwartzMap.smulLeftCLM_apply_apply hid,
    SchwartzMap.smulLeftCLM_apply_apply hconj,smul_eq_mul,hξ]
  calc
    _ = (ξ*symbol ξ)*(φ ξ*(𝓕 h) ξ) := by ring
    _ = _ := by rw [frequency_symbol]; ring

/-- Doubled distributional conjugate-z derivative. -/
def dbar (f : 𝓢'(ℂ,ℂ)) : 𝓢'(ℂ,ℂ) := ∂_{(1:ℂ)} f + Complex.I • ∂_{Complex.I} f

/-- Doubled distributional z derivative. -/
def dz (f : 𝓢'(ℂ,ℂ)) : 𝓢'(ℂ,ℂ) := ∂_{(1:ℂ)} f - Complex.I • ∂_{Complex.I} f

private theorem coordinate_multiplier (f : 𝓢'(ℂ,ℂ)) :
    smulLeftCLM ℂ (fun z : ℂ ↦ (inner ℝ z (1:ℂ) : ℂ)) f +
      Complex.I • smulLeftCLM ℂ (fun z : ℂ ↦ (inner ℝ z Complex.I : ℂ)) f =
    smulLeftCLM ℂ (fun z : ℂ ↦ z) f := by
  have h1 : (fun z : ℂ ↦ (inner ℝ z (1:ℂ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hi : (fun z : ℂ ↦ (inner ℝ z Complex.I : ℂ)).HasTemperateGrowth := by fun_prop
  have hii : (Complex.I • (fun z : ℂ ↦ (inner ℝ z Complex.I : ℂ))).HasTemperateGrowth := by fun_prop
  change ((smulLeftCLM ℂ (fun z : ℂ ↦ (inner ℝ z (1:ℂ) : ℂ))) +
    Complex.I • smulLeftCLM ℂ (fun z : ℂ ↦ (inner ℝ z Complex.I : ℂ))) f = _
  rw [← smulLeftCLM_smul hi Complex.I,← smulLeftCLM_add h1 hii]
  congr 2
  funext z
  apply Complex.ext <;> simp [Complex.inner]

private theorem conjugate_multiplier (f : 𝓢'(ℂ,ℂ)) :
    smulLeftCLM ℂ (fun z : ℂ ↦ (inner ℝ z (1:ℂ) : ℂ)) f -
      Complex.I • smulLeftCLM ℂ (fun z : ℂ ↦ (inner ℝ z Complex.I : ℂ)) f =
    smulLeftCLM ℂ (fun z : ℂ ↦ starRingEnd ℂ z) f := by
  have h1 : (fun z : ℂ ↦ (inner ℝ z (1:ℂ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hi : (fun z : ℂ ↦ (inner ℝ z Complex.I : ℂ)).HasTemperateGrowth := by fun_prop
  have hii : (Complex.I • (fun z : ℂ ↦ (inner ℝ z Complex.I : ℂ))).HasTemperateGrowth := by fun_prop
  change ((smulLeftCLM ℂ (fun z : ℂ ↦ (inner ℝ z (1:ℂ) : ℂ))) -
    Complex.I • smulLeftCLM ℂ (fun z : ℂ ↦ (inner ℝ z Complex.I : ℂ))) f = _
  rw [← smulLeftCLM_smul hi Complex.I,← smulLeftCLM_sub h1 hii]
  congr 2
  funext z
  apply Complex.ext <;> simp [Complex.inner]

theorem fourier_dbar (f : 𝓢'(ℂ,ℂ)) :
    𝓕 (dbar f) = (2*Real.pi*Complex.I) • smulLeftCLM ℂ (fun z : ℂ ↦ z) (𝓕 f) := by
  unfold dbar
  rw [FourierTransform.fourier_add,FourierTransform.fourier_smul,fourier_lineDerivOp_eq,fourier_lineDerivOp_eq]
  rw [←coordinate_multiplier]
  module

theorem fourier_dz (f : 𝓢'(ℂ,ℂ)) :
    𝓕 (dz f) = (2*Real.pi*Complex.I) •
      smulLeftCLM ℂ (fun z : ℂ ↦ starRingEnd ℂ z) (𝓕 f) := by
  unfold dz
  rw [sub_eq_add_neg,FourierTransform.fourier_add,FourierTransform.fourier_neg,FourierTransform.fourier_smul,
    fourier_lineDerivOp_eq,fourier_lineDerivOp_eq]
  rw [←conjugate_multiplier]
  module

/-- Genuine SPATIAL distributional Wirtinger compatibility of B h and h. -/
theorem dbar_beurling_eq_dz (h : PlaneL2) :
    dbar (Lp.toTemperedDistribution (beurling h)) = dz (Lp.toTemperedDistribution h) := by
  have hF : 𝓕 (dbar (Lp.toTemperedDistribution (beurling h))) =
      𝓕 (dz (Lp.toTemperedDistribution h)) := by
    rw [fourier_dbar,fourier_dz,Lp.fourier_toTemperedDistribution_eq,
      Lp.fourier_toTemperedDistribution_eq,frequency_distribution]
  simpa only [fourierInv_fourier_eq] using
    congrArg (fun f : 𝓢'(ℂ,ℂ) ↦ 𝓕⁻ f) hF

/-- The actual correction-gradient field is closed in spatial distributions.
Its two components are L2 classes h+B h and i*(B h-h); no primitive is assumed. -/
theorem closed_field (h : PlaneL2) :
    ∂_{Complex.I} (Lp.toTemperedDistribution h + Lp.toTemperedDistribution (beurling h)) =
      ∂_{(1:ℂ)} (Complex.I •
        (Lp.toTemperedDistribution (beurling h)-Lp.toTemperedDistribution h)) := by
  have hc := dbar_beurling_eq_dz h
  unfold dbar dz at hc
  have hA : ∂_{(1:ℂ)} (Lp.toTemperedDistribution (beurling h)) =
      ∂_{(1:ℂ)} (Lp.toTemperedDistribution h) -
      Complex.I • ∂_{Complex.I} (Lp.toTemperedDistribution h) -
      Complex.I • ∂_{Complex.I} (Lp.toTemperedDistribution (beurling h)) :=
    (eq_sub_iff_add_eq).mpr hc
  simp only [sub_eq_add_neg,LineDeriv.lineDerivOp_add,LineDeriv.lineDerivOp_smul,
    LineDeriv.lineDerivOp_neg]
  rw [hA]
  simp only [smul_add,smul_neg,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul]
  module

/-- The literal two L2 correction-gradient components. -/
def xField (h : PlaneL2) : PlaneL2 := h+beurling h

def yField (h : PlaneL2) : PlaneL2 := Complex.I • (beurling h-h)

/-- Retain the closedness identity for those SAME actual L2 field classes. -/
theorem closed_l2_field (h : PlaneL2) :
    ∂_{Complex.I} (Lp.toTemperedDistribution (xField h)) =
      ∂_{(1:ℂ)} (Lp.toTemperedDistribution (yField h)) := by
  change ∂_{Complex.I} ((Lp.toTemperedDistributionCLM ℂ volume 2) (xField h)) =
    ∂_{(1:ℂ)} ((Lp.toTemperedDistributionCLM ℂ volume 2) (yField h))
  simpa only [xField,yField,map_add,map_sub,map_smul,Lp.toTemperedDistributionCLM_apply]
    using closed_field h

/-- The full affine field (1+X,i+Y) satisfies the ORIGINAL normalized Beltrami
relation almost everywhere. X,Y are actual constructed fields, not jets
assumed to come from a map. -/
theorem field_beltrami (m : ℂ → ℂ) (h : PlaneL2)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z*(1+beurling h z))) :
    ∀ᵐ z ∂(volume : Measure ℂ),
      (1+xField h z)+Complex.I*(Complex.I+yField h z) =
        m z*((1+xField h z)-Complex.I*(Complex.I+yField h z)) := by
  filter_upwards [he,Lp.coeFn_add h (beurling h),
    Lp.coeFn_smul Complex.I (beurling h-h),Lp.coeFn_sub (beurling h) h]
    with z hz hX hY hsub
  change (xField h) z=h z+beurling h z at hX
  change (yField h) z=Complex.I*(beurling h-h) z at hY
  change (beurling h-h) z=beurling h z-h z at hsub
  rw [hX,hY,hsub]
  calc
    _ = 2*h z := by
      simp only [mul_add,mul_sub,←mul_assoc,Complex.I_mul_I]
      ring
    _ = 2*(m z*(1+beurling h z)) := congrArg (fun w : ℂ ↦ 2*w) hz
    _ = _ := by
      simp only [mul_add,mul_sub,←mul_assoc,Complex.I_mul_I]
      ring

end SteklovLean.BeltramiDistributionCompatibility
/-- info: 'SteklovLean.BeltramiDistributionCompatibility.frequency_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiDistributionCompatibility.frequency_symbol
/-- info: 'SteklovLean.BeltramiDistributionCompatibility.frequency_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiDistributionCompatibility.frequency_distribution
/-- info: 'SteklovLean.BeltramiDistributionCompatibility.fourier_dbar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiDistributionCompatibility.fourier_dbar
/-- info: 'SteklovLean.BeltramiDistributionCompatibility.fourier_dz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiDistributionCompatibility.fourier_dz
/-- info: 'SteklovLean.BeltramiDistributionCompatibility.dbar_beurling_eq_dz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiDistributionCompatibility.dbar_beurling_eq_dz
/-- info: 'SteklovLean.BeltramiDistributionCompatibility.closed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiDistributionCompatibility.closed_field
/-- info: 'SteklovLean.BeltramiDistributionCompatibility.closed_l2_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiDistributionCompatibility.closed_l2_field
/-- info: 'SteklovLean.BeltramiDistributionCompatibility.field_beltrami' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiDistributionCompatibility.field_beltrami
