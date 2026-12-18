module

public import SteklovLean.BeltramiWeakMetricFlux
public import SteklovLean.WeakDeriv

@[expose] public section

/-! Actual local weak real derivatives of a selected canonical L2
representative of a localized tempered potential. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set TemperedDistribution
open scoped SchwartzMap LineDeriv ContDiff Topology
namespace SteklovLean.TemperedLocalWeakScalar
open BeltramiL2Resolvent BeltramiTemperedPrimitive BeltramiDistributionCompatibility WeakDeriv

private theorem test_derivative (φ : 𝓢(ℂ,ℝ)) (v z : ℂ) :
    (∂_{v} (φ.postcompCLM Complex.ofRealCLM)) z = ((∂_{v} φ) z : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp z (φ.hasFDerivAt z)
  change HasFDerivAt (fun z ↦ (φ z : ℂ)) _ z at hd
  change fderiv ℝ (fun z ↦ (φ z : ℂ)) z v = _
  rw [hd.fderiv]
  rfl

/-- Plateau equality on the ACTUAL test region recovers the original scalar
weak derivative from actual distributional equalities. All scalar L2 slots
are derived from the same original canonical L2 classes. -/
theorem localized_real_weak (T : 𝓢'(ℂ,ℂ)) (χ : 𝓢(ℂ,ℂ)) (w g : PlaneL2)
    (v : ℂ) (U : Set ℂ) (hχ : ∀ z ∈ U,χ z=1)
    (hw : smulLeftCLM ℂ (χ : ℂ → ℂ) T=Lp.toTemperedDistribution w)
    (hd : ∂_{v} T=Lp.toTemperedDistribution g) :
    HasWeakLineDerivAtOnLocallyL2 volume (fun z : ℂ ↦ (w z).re)
      (fun z : ℂ ↦ (g z).re) v U := by
  constructor
  · intro φ hφ hc hφU
    let ψ : 𝓢(ℂ,ℝ) := hc.toSchwartzMap hφ
    let Φ : 𝓢(ℂ,ℂ) := ψ.postcompCLM Complex.ofRealCLM
    have ht : SchwartzMap.smulLeftCLM ℂ (χ : ℂ → ℂ) (-∂_{v} Φ) = -∂_{v} Φ := by
      ext z
      simp only [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth,neg_apply,smul_eq_mul]
      by_cases hz : z ∈ U
      · rw [hχ z hz,one_mul]
      · have hzs : z ∉ tsupport φ := fun h ↦ hz (hφU h)
        have hzero : (∂_{v} Φ) z=0 := by
          rw [test_derivative]
          change (fderiv ℝ φ z v : ℂ)=0
          rw [fderiv_of_notMem_tsupport ℝ hzs]
          rfl
        simp only [hzero,neg_zero,mul_zero]
    have he : Lp.toTemperedDistribution g Φ=Lp.toTemperedDistribution w (-∂_{v} Φ) := by
      calc
        _ = (∂_{v} T) Φ := congrArg (fun S : 𝓢'(ℂ,ℂ) ↦ S Φ) hd.symm
        _ = T (-∂_{v} Φ) := rfl
        _ = T (SchwartzMap.smulLeftCLM ℂ (χ : ℂ → ℂ) (-∂_{v} Φ)) := congrArg T ht.symm
        _ = (smulLeftCLM ℂ (χ : ℂ → ℂ) T) (-∂_{v} Φ) := rfl
        _ = _ := congrArg (fun S : 𝓢'(ℂ,ℂ) ↦ S (-∂_{v} Φ)) hw
    have hgI : Integrable (fun z : ℂ ↦ Φ z*g z) :=
      (Φ.memLp 2 volume).integrable_mul (Lp.memLp g)
    have hwI : Integrable (fun z : ℂ ↦ (∂_{v} Φ) z*w z) :=
      ((∂_{v} Φ).memLp 2 volume).integrable_mul (Lp.memLp w)
    simp only [Lp.toTemperedDistribution_apply,neg_apply,smul_eq_mul,neg_mul,integral_neg] at he
    have hr := congrArg Complex.re he
    change Complex.reCLM (∫ z : ℂ,Φ z*g z) = -Complex.reCLM (∫ z : ℂ,(∂_{v} Φ) z*w z) at hr
    rw [←Complex.reCLM.integral_comp_comm hgI,←Complex.reCLM.integral_comp_comm hwI] at hr
    have htv (z : ℂ) : Φ z=(φ z : ℂ) := rfl
    have htd (z : ℂ) : (∂_{v} Φ) z=(fderiv ℝ φ z v : ℂ) := by
      change (∂_{v} (ψ.postcompCLM Complex.ofRealCLM)) z= _
      rw [test_derivative,SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rfl
    have hr' : (∫ z : ℂ,(g z).re*φ z)= -(∫ z : ℂ,(w z).re*fderiv ℝ φ z v) := by
      simpa only [htv,htd,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,mul_comm] using! hr
    linarith
  · intro K _ _
    exact ⟨(Lp.memLp w).re.mono_measure Measure.restrict_le_self,
      (Lp.memLp g).re.mono_measure Measure.restrict_le_self⟩

private theorem continuous_compact_L2 {K : Set ℂ} (hK : IsCompact K) (f : ℂ → ℝ)
    (hf : Continuous f) : MemLp f 2 (volume.restrict K) := by
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hK.measurableSet (fun z hz ↦ hC z hz))

/-- Keep the actual affine coordinate when passing to the real scalar. -/
theorem affine_real_weak (T : 𝓢'(ℂ,ℂ)) (χ : 𝓢(ℂ,ℂ)) (w g : PlaneL2)
    (v : ℂ) (U : Set ℂ) (hχ : ∀ z ∈ U,χ z=1)
    (hw : smulLeftCLM ℂ (χ : ℂ → ℂ) T=Lp.toTemperedDistribution w)
    (hd : ∂_{v} T=Lp.toTemperedDistribution g) :
    HasWeakLineDerivAtOnLocallyL2 volume (fun z : ℂ ↦ z.re+(w z).re)
      (fun z : ℂ ↦ v.re+(g z).re) v U := by
  have hder (z : ℂ) : fderiv ℝ (Complex.reCLM : ℂ → ℝ) z v=v.re := by
    rw [ContinuousLinearMap.fderiv]
    rfl
  have hA : HasWeakLineDerivAtOnLocallyL2 volume Complex.re (fun _ : ℂ ↦ v.re) v U := by
    constructor
    · have hW := hasWeakLineDerivAt_of_differentiable (μ := (volume : Measure ℂ)) v
        Complex.reCLM.differentiable Complex.reCLM.continuous
        (by simpa only [hder] using (continuous_const : Continuous (fun _ : ℂ ↦ v.re)))
      simpa only [hder] using! hW.toOn (U := U)
    · intro K hK _
      exact ⟨continuous_compact_L2 hK _ Complex.continuous_re,
        continuous_compact_L2 hK _ continuous_const⟩
  exact hA.add (localized_real_weak T χ w g v U hχ hw hd)

/-- Both original affine real-field slots are the ACTUAL weak derivatives of
one and the same selected localized scalar representative. -/
theorem potential_real_weak (h : PlaneL2) (χ : 𝓢(ℂ,ℂ)) (w : PlaneL2)
    (U : Set ℂ) (hχ : ∀ z ∈ U,χ z=1)
    (hw : smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)=Lp.toTemperedDistribution w) :
    HasWeakLineDerivAtOnLocallyL2 volume (fun z : ℂ ↦ z.re+(w z).re)
      (BeltramiWeakMetricFlux.realField h 0) (1:ℂ) U ∧
    HasWeakLineDerivAtOnLocallyL2 volume (fun z : ℂ ↦ z.re+(w z).re)
      (BeltramiWeakMetricFlux.realField h 1) Complex.I U := by
  constructor
  · have H := affine_real_weak (primitive h) χ w (xField h) 1 U hχ hw (partials_primitive h).1
    exact H.congr_on (fun _ _ ↦ rfl) (fun z _ ↦ by simp [BeltramiWeakMetricFlux.realField])
  · have H := affine_real_weak (primitive h) χ w (yField h) Complex.I U hχ hw (partials_primitive h).2
    exact H.congr_on (fun _ _ ↦ rfl) (fun z _ ↦ by simp [BeltramiWeakMetricFlux.realField])

end SteklovLean.TemperedLocalWeakScalar
/-- info: 'SteklovLean.TemperedLocalWeakScalar.localized_real_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TemperedLocalWeakScalar.localized_real_weak
/-- info: 'SteklovLean.TemperedLocalWeakScalar.affine_real_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TemperedLocalWeakScalar.affine_real_weak
/-- info: 'SteklovLean.TemperedLocalWeakScalar.potential_real_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TemperedLocalWeakScalar.potential_real_weak
