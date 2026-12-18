module

public import SteklovLean.BeltramiLocalH1Potential
public import SteklovLean.DetOneBeltrami
public import SteklovLean.EuclideanClosable

@[expose] public section

/-! The actual normalized Beltrami field gives the original weak metric flux.
No harmonic function or desired divergence conclusion is supplied. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set TemperedDistribution
open scoped SchwartzMap LineDeriv ContDiff BigOperators
namespace SteklovLean.BeltramiWeakMetricFlux
open BeltramiL2Resolvent BeltramiDistributionCompatibility

def realField (h : PlaneL2) (i : Fin 2) (z : ℂ) : ℝ :=
  if i=0 then (1+xField h z).re else (Complex.I+yField h z).re

def imagField (h : PlaneL2) (i : Fin 2) (z : ℂ) : ℝ :=
  if i=0 then (1+xField h z).im else (Complex.I+yField h z).im

private theorem imagField_zero (h : PlaneL2) (z : ℂ) : imagField h 0 z=(xField h z).im := by
  simp [imagField]

private theorem imagField_one (h : PlaneL2) (z : ℂ) : imagField h 1 z=1+(yField h z).im := by
  simp [imagField]

def flux (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (h : PlaneL2) (i : Fin 2) (z : ℂ) : ℝ :=
  ∑ j, A z i j*realField h j z

private theorem complex_test_derivative (φ : 𝓢(ℂ,ℝ)) (v z : ℂ) :
    (∂_{v} (φ.postcompCLM Complex.ofRealCLM)) z = ((∂_{v} φ) z : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp z (φ.hasFDerivAt z)
  change HasFDerivAt (fun z ↦ (φ z : ℂ)) _ z at hd
  change fderiv ℝ (fun z ↦ (φ z : ℂ)) z v = _
  rw [hd.fderiv]
  rfl

/-- Imaginary components inherit the exact weak closedness from the actual
complex L2 distributional field. -/
theorem imaginary_curl (h : PlaneL2) (φ : 𝓢(ℂ,ℝ)) :
    (∫ z : ℂ,(xField h z).im*(∂_{Complex.I} φ) z) =
      ∫ z : ℂ,(yField h z).im*(∂_{(1:ℂ)} φ) z := by
  let Φ := φ.postcompCLM Complex.ofRealCLM
  have hX : Integrable (fun z : ℂ ↦ (∂_{Complex.I} Φ) z*xField h z) :=
    ((∂_{Complex.I} Φ).memLp 2 volume).integrable_mul (Lp.memLp (xField h))
  have hY : Integrable (fun z : ℂ ↦ (∂_{(1:ℂ)} Φ) z*yField h z) :=
    ((∂_{(1:ℂ)} Φ).memLp 2 volume).integrable_mul (Lp.memLp (yField h))
  have he := congrArg (fun T : 𝓢'(ℂ,ℂ) ↦ T Φ) (closed_l2_field h)
  simp only [TemperedDistribution.lineDerivOp_apply_apply,Lp.toTemperedDistribution_apply,
    neg_apply,smul_eq_mul,neg_mul,integral_neg] at he
  have he' := congrArg Complex.im (neg_injective he)
  change Complex.imCLM (∫ z : ℂ,(∂_{Complex.I} Φ) z*xField h z) =
    Complex.imCLM (∫ z : ℂ,(∂_{(1:ℂ)} Φ) z*yField h z) at he'
  rw [←Complex.imCLM.integral_comp_comm hX,←Complex.imCLM.integral_comp_comm hY] at he'
  simpa only [Φ,Complex.imCLM_apply,complex_test_derivative,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,zero_add,smul_eq_mul,mul_comm] using he'

private theorem integral_test_derivative_zero (φ : 𝓢(ℂ,ℝ))
    (hc : HasCompactSupport (φ : ℂ → ℝ)) (v : ℂ) :
    (∫ z : ℂ,(∂_{v} φ) z)=0 := by
  have he := EuclideanClosable.integral_fderiv_mul_test (μ := (volume : Measure ℂ))
    v isOpen_univ (f := fun _ : ℂ ↦ (1:ℝ))
    (fun _ _ ↦ differentiableAt_const _) continuousOn_const
    (by simpa only [fderiv_const_apply,zero_apply] using
      (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (0:ℝ)) univ))
    φ.smooth' hc (subset_univ _)
  simp only [fderiv_const_apply,zero_apply,zero_mul,integral_zero,one_mul] at he
  have he' := neg_eq_zero.mp he.symm
  simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using! he'

/-- The full affine imaginary field is closed weakly, including the actual
constant affine contribution. -/
theorem affine_imaginary_curl (h : PlaneL2) (φ : 𝓢(ℂ,ℝ))
    (hc : HasCompactSupport (φ : ℂ → ℝ)) :
    (∫ z : ℂ,imagField h 1 z*(∂_{(1:ℂ)} φ) z) =
      ∫ z : ℂ,imagField h 0 z*(∂_{Complex.I} φ) z := by
  have hYi : Integrable (fun z : ℂ ↦ (yField h z).im*(∂_{(1:ℂ)} φ) z) :=
    (Lp.memLp (yField h)).im.integrable_mul ((∂_{(1:ℂ)} φ).memLp 2 volume)
  simp_rw [imagField_one,imagField_zero]
  simp_rw [add_mul,one_mul]
  rw [integral_add ((∂_{(1:ℂ)} φ).integrable) hYi,
    integral_test_derivative_zero φ hc (1:ℂ),zero_add]
  exact (imaginary_curl h φ).symm

/-- Exact metric flux readings of the SAME actual affine field, almost
everywhere on the region where m is the original metric coefficient. -/
theorem flux_eq_rotated_imag (m : ℂ → ℂ) (h : PlaneL2)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z*(1+beurling h z)))
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (U : Set ℂ)
    (hp : ∀ z ∈ U,(A z).PosDef) (hs : ∀ z ∈ U,A z 1 0=A z 0 1)
    (hd : ∀ z ∈ U,(A z).det=1) (hm : ∀ z ∈ U,m z=DetOneBeltrami.mu (A z)) :
    ∀ᵐ z ∂(volume : Measure ℂ),z ∈ U →
      flux A h 0 z=imagField h 1 z ∧ flux A h 1 z= -imagField h 0 z := by
  filter_upwards [field_beltrami m h he] with z hz hU
  rw [hm z hU] at hz
  have hpair : DetOneBeltrami.dbar (realField h 0 z) (realField h 1 z)
      (imagField h 0 z) (imagField h 1 z) =
      DetOneBeltrami.mu (A z)*DetOneBeltrami.dz (realField h 0 z) (realField h 1 z)
        (imagField h 0 z) (imagField h 1 z) := by
    have hp0 : DetOneBeltrami.dbar (realField h 0 z) (realField h 1 z)
        (imagField h 0 z) (imagField h 1 z) =
        (1+xField h z)+Complex.I*(Complex.I+yField h z) := by
      apply Complex.ext <;> simp [DetOneBeltrami.dbar,realField,imagField,Complex.mul_re,Complex.mul_im]; ring
    have hp1 : DetOneBeltrami.dz (realField h 0 z) (realField h 1 z)
        (imagField h 0 z) (imagField h 1 z) =
        (1+xField h z)-Complex.I*(Complex.I+yField h z) := by
      apply Complex.ext <;> simp [DetOneBeltrami.dz,realField,imagField,Complex.mul_re,Complex.mul_im]; ring
    rw [hp0,hp1]
    exact hz
  have ht := (DetOneBeltrami.beltrami_iff (A z) (hp z hU) (hs z hU) (hd z hU)
    (realField h 0 z) (realField h 1 z) (imagField h 0 z) (imagField h 1 z)).mp hpair
  simp only [flux,Fin.sum_univ_two,hs z hU]
  exact ⟨ht.2.symm,by linarith [ht.1]⟩

/-- The ORIGINAL variable matrix has zero weak divergence on its actual
matching region. Both row integrabilities are proved explicitly; no junk-value
integral or harmonicity premise is used. -/
theorem weak_divergence (m : ℂ → ℂ) (h : PlaneL2)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z*(1+beurling h z)))
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (U : Set ℂ)
    (hp : ∀ z ∈ U,(A z).PosDef) (hs : ∀ z ∈ U,A z 1 0=A z 0 1)
    (hd : ∀ z ∈ U,(A z).det=1) (hm : ∀ z ∈ U,m z=DetOneBeltrami.mu (A z))
    (φ : 𝓢(ℂ,ℝ)) (hc : HasCompactSupport (φ : ℂ → ℝ)) (hφU : tsupport (φ : ℂ → ℝ) ⊆ U) :
    (∀ i : Fin 2,Integrable (fun z : ℂ ↦ flux A h i z*(∂_{if i=0 then (1:ℂ) else Complex.I} φ) z)) ∧
    (∑ i : Fin 2,∫ z : ℂ,flux A h i z*(∂_{if i=0 then (1:ℂ) else Complex.I} φ) z)=0 := by
  have hrot := flux_eq_rotated_imag m h he A U hp hs hd hm
  have hz (v z : ℂ) (hzu : z ∉ U) : (∂_{v} φ) z=0 := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
      fderiv_of_notMem_tsupport ℝ (fun hzs ↦ hzu (hφU hzs))]
    rfl
  have he0 : (fun z : ℂ ↦ flux A h 0 z*(∂_{(1:ℂ)} φ) z) =ᵐ[volume]
      (fun z ↦ imagField h 1 z*(∂_{(1:ℂ)} φ) z) := by
    filter_upwards [hrot] with z hzr
    by_cases hu : z ∈ U
    · rw [(hzr hu).1]
    · rw [hz 1 z hu,mul_zero,mul_zero]
  have he1 : (fun z : ℂ ↦ flux A h 1 z*(∂_{Complex.I} φ) z) =ᵐ[volume]
      (fun z ↦ -imagField h 0 z*(∂_{Complex.I} φ) z) := by
    filter_upwards [hrot] with z hzr
    by_cases hu : z ∈ U
    · rw [(hzr hu).2]
    · rw [hz Complex.I z hu,mul_zero,mul_zero]
  have hi0 : Integrable (fun z : ℂ ↦ imagField h 1 z*(∂_{(1:ℂ)} φ) z) := by
    simp_rw [imagField_one,add_mul,one_mul]
    exact ((∂_{(1:ℂ)} φ).integrable).add
      ((Lp.memLp (yField h)).im.integrable_mul ((∂_{(1:ℂ)} φ).memLp 2 volume))
  have hi1 : Integrable (fun z : ℂ ↦ -imagField h 0 z*(∂_{Complex.I} φ) z) := by
    simp_rw [imagField_zero,neg_mul]
    exact ((Lp.memLp (xField h)).im.integrable_mul ((∂_{Complex.I} φ).memLp 2 volume)).neg
  constructor
  · intro i
    fin_cases i
    · exact hi0.congr he0.symm
    · exact hi1.congr he1.symm
  · simp only [Fin.sum_univ_two,Fin.reduceEq,ite_true,ite_false]
    rw [integral_congr_ae he0,integral_congr_ae he1]
    simp only [neg_mul,integral_neg]
    simpa only [sub_eq_add_neg] using (sub_eq_zero.mpr (affine_imaginary_curl h φ hc))

end SteklovLean.BeltramiWeakMetricFlux
/-- info: 'SteklovLean.BeltramiWeakMetricFlux.imaginary_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiWeakMetricFlux.imaginary_curl
/-- info: 'SteklovLean.BeltramiWeakMetricFlux.affine_imaginary_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiWeakMetricFlux.affine_imaginary_curl
/-- info: 'SteklovLean.BeltramiWeakMetricFlux.flux_eq_rotated_imag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiWeakMetricFlux.flux_eq_rotated_imag
/-- info: 'SteklovLean.BeltramiWeakMetricFlux.weak_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiWeakMetricFlux.weak_divergence
