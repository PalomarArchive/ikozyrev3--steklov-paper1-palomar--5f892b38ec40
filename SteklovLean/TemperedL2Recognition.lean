module

public import SteklovLean.BeltramiL2Resolvent
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-! An L2 bound on actual Schwartz tests constructs an actual L2 representative.
This is a recognition theorem, not an assumed geometric regularity package. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped SchwartzMap ComplexConjugate
namespace SteklovLean.TemperedL2Recognition
open BeltramiL2Resolvent

theorem exists_representative (T : 𝓢'(ℂ,ℂ)) {C : ℝ}
    (hbound : ∀ φ : 𝓢(ℂ,ℂ), ‖T φ‖ ≤ C*‖φ.toLp 2 (volume : Measure ℂ)‖) :
    ∃ w : PlaneL2,T=Lp.toTemperedDistribution w := by
  let j : 𝓢(ℂ,ℂ) →ₗ[ℂ] PlaneL2 := (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap
  have hd : DenseRange j := by
    change DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℂ))
    exact SchwartzMap.denseRange_toLpCLM (by norm_num)
  let L : PlaneL2 →L[ℂ] ℂ := T.toLinearMap.extendOfNorm j
  have hL (φ : 𝓢(ℂ,ℂ)) : L (φ.toLp 2 volume)=T φ :=
    LinearMap.extendOfNorm_eq hd ⟨C,hbound⟩ φ
  let v : PlaneL2 := (InnerProductSpace.toDual ℂ PlaneL2).symm L
  have hv : MemLp (fun z : ℂ ↦ conj (v z)) 2 (volume : Measure ℂ) := (Lp.memLp v).star
  let w : PlaneL2 := hv.toLp (fun z ↦ conj (v z))
  refine ⟨w,?_⟩
  ext φ
  rw [←hL φ]
  have hR : inner ℂ v (φ.toLp 2 volume)=L (φ.toLp 2 volume) :=
    InnerProductSpace.toDual_symm_apply
  rw [←hR,L2.inner_def,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp 2 (volume : Measure ℂ),hv.coeFn_toLp] with z hφ hw
  change w z = conj (v z) at hw
  rw [hφ,hw]
  simp only [RCLike.inner_apply,smul_eq_mul]

end SteklovLean.TemperedL2Recognition
/-- info: 'SteklovLean.TemperedL2Recognition.exists_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TemperedL2Recognition.exists_representative
