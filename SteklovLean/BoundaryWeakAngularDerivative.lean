module

public import SteklovLean.BoundaryTangentialDerivative

@[expose] public section

/-!
# Weak angular derivatives of the actual circle L² fields

The Fourier derivative relation implies integration by parts against every
C¹ test on the fundamental interval whose endpoint values agree. Thus the
installed H³/² derivative is a weak derivative of its actual L² synthesis,
including for nonsmooth Sobolev elements.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ComplexConjugate Interval

namespace SteklovLean.BoundaryWeakAngularDerivative

open CircleFourierL2 BoundaryRealL2 BoundaryCircle
open BoundaryCircle.ActualBoundarySobolevScale BoundaryCircle.IntrinsicHsFractional
open BoundaryTangentialDerivative

private theorem inner_derivative_pair (F G P Q : ComplexCircleL2)
    (hFG : ∀ n : ℤ, fourierCoeff G n = Complex.I * (n : ℂ) * fourierCoeff F n)
    (hPQ : ∀ n : ℤ, fourierCoeff Q n = Complex.I * (n : ℂ) * fourierCoeff P n) :
    inner ℂ P G = -inner ℂ Q F := by
  rw [← circleFourierEquiv.inner_map_map P G, ← circleFourierEquiv.inner_map_map Q F,
    lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
  apply tsum_congr
  intro n
  simp only [circleFourierEquiv_apply, RCLike.inner_apply', hFG, hPQ,
    map_mul, Complex.conj_I, map_intCast]
  ring

private theorem lift_memLp {φ : ℝ → ℂ} (hφ : Continuous φ) :
    MemLp (AddCircle.liftIoc (2 * Real.pi) 0 φ) 2 CircleMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (0 + 2 * Real.pi)) hφ.continuousOn
  have h : MemLp φ 2 (volume.restrict (Ioc (0 : ℝ) (0 + 2 * Real.pi))) :=
    MemLp.of_bound hφ.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx ↦ hC x ⟨hx.1.le, hx.2⟩))
  exact h.memLp_liftIoc.haarAddCircle

/-- Integration by parts against every C¹ periodic test, expressed using
the actual Haar L² representatives. No differentiability of F is assumed. -/
def HasWeakAngularDeriv (F G : ComplexCircleL2) : Prop :=
  ∀ φ φ' : ℝ → ℂ, (∀ x, HasDerivAt φ (φ' x) x) → Continuous φ' →
    φ (2 * Real.pi) = φ 0 →
    (∫ θ, conj (AddCircle.liftIoc (2 * Real.pi) 0 φ θ) * G θ ∂CircleMeasure) =
      -(∫ θ, conj (AddCircle.liftIoc (2 * Real.pi) 0 φ' θ) * F θ ∂CircleMeasure)

/-- Parseval and classical integration by parts for the test function
convert the angular Fourier relation into the genuine weak identity. -/
theorem hasWeakAngularDeriv_of_coeff (F G : ComplexCircleL2)
    (hFG : ∀ n : ℤ, fourierCoeff G n = Complex.I * (n : ℂ) * fourierCoeff F n) :
    HasWeakAngularDeriv F G := by
  intro φ φ' hφ hφ' hper
  have hP := lift_memLp (continuous_iff_continuousAt.mpr (fun x ↦ (hφ x).continuousAt))
  have hQ := lift_memLp hφ'
  let P : ComplexCircleL2 := hP.toLp _
  let Q : ComplexCircleL2 := hQ.toLp _
  have hPQ (n : ℤ) : fourierCoeff Q n = Complex.I * (n : ℂ) * fourierCoeff P n := by
    rw [congrFun (fourierCoeff_congr_ae hQ.coeFn_toLp) n,
      congrFun (fourierCoeff_congr_ae hP.coeFn_toLp) n]
    exact CylinderFourierODE.fourierCoeff_liftIoc_deriv_eq n (fun x _ ↦ hφ x)
      (hφ'.intervalIntegrable _ _) hper
  have h := inner_derivative_pair F G P Q hFG hPQ
  have hleft : inner ℂ P G =
      ∫ θ, conj (AddCircle.liftIoc (2 * Real.pi) 0 φ θ) * G θ ∂CircleMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP.coeFn_toLp] with θ hθ
    simp only [RCLike.inner_apply', P, hθ]
  have hright : inner ℂ Q F =
      ∫ θ, conj (AddCircle.liftIoc (2 * Real.pi) 0 φ' θ) * F θ ∂CircleMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQ.coeFn_toLp] with θ hθ
    simp only [RCLike.inner_apply', Q, hθ]
  rwa [hleft, hright] at h

/-- Fourier modes are admissible smooth tests, so the weak integral identity
recovers every derivative coefficient, including the zero mode. -/
theorem coeff_of_hasWeakAngularDeriv {F G : ComplexCircleL2}
    (h : HasWeakAngularDeriv F G) (n : ℤ) :
    fourierCoeff G n = Complex.I * (n : ℂ) * fourierCoeff F n := by
  let φ : ℝ → ℂ := fun t ↦ fourier n (t : AddCircle (2 * Real.pi))
  let φ' : ℝ → ℂ := fun t ↦ Complex.I * (n : ℂ) * φ t
  have hd (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have hc : (2 * Real.pi * Complex.I * (n : ℂ) / (2 * Real.pi) : ℂ) = Complex.I * n := by
      field_simp
    convert hasDerivAt_fourier (2 * Real.pi) n t using 1
    simp only [φ', φ, Complex.ofReal_mul, Complex.ofReal_ofNat, hc]
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr (fun t ↦ (hd t).continuousAt)
  have hφ' : Continuous φ' := continuous_const.mul hφ
  have hper : φ (2 * Real.pi) = φ 0 := by
    change fourier n ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      fourier n ((0 : ℝ) : AddCircle (2 * Real.pi))
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  have hP : AddCircle.liftIoc (2 * Real.pi) 0 φ = fourier n := by
    funext θ
    change fourier n (((AddCircle.equivIoc (2 * Real.pi) 0 θ).1 : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [AddCircle.coe_equivIoc]
  have hQ : AddCircle.liftIoc (2 * Real.pi) 0 φ' = fun θ ↦ Complex.I * (n : ℂ) * fourier n θ := by
    funext θ
    change Complex.I * (n : ℂ) * AddCircle.liftIoc (2 * Real.pi) 0 φ θ = _
    rw [hP]
  have hG : (∫ θ, conj (fourier n θ) * G θ ∂CircleMeasure) = fourierCoeff G n := by
    simp only [fourierCoeff, fourier_neg, smul_eq_mul]
  have hF : (∫ θ, conj (fourier n θ) * F θ ∂CircleMeasure) = fourierCoeff F n := by
    simp only [fourierCoeff, fourier_neg, smul_eq_mul]
  have H := h φ φ' hd hφ' hper
  rw [hP, hQ, hG] at H
  simp only [map_mul, Complex.conj_I, map_intCast] at H
  have he : (fun θ ↦ -Complex.I * (n : ℂ) * conj (fourier n θ) * F θ) =
      fun θ ↦ (-Complex.I * (n : ℂ)) * (conj (fourier n θ) * F θ) := by
    funext θ
    ring
  rw [he, integral_const_mul, hF] at H
  simpa only [neg_mul, neg_neg] using H

/-- For actual L² fields, the integral weak derivative is equivalent to the
angular Fourier relation; neither direction requires smoothness of the fields. -/
theorem hasWeakAngularDeriv_iff_coeff (F G : ComplexCircleL2) :
    HasWeakAngularDeriv F G ↔
      ∀ n : ℤ, fourierCoeff G n = Complex.I * (n : ℂ) * fourierCoeff F n :=
  ⟨fun h n ↦ coeff_of_hasWeakAngularDeriv h n, hasWeakAngularDeriv_of_coeff F G⟩

/-- The weak derivative survives simultaneous convergence of the actual L²
fields. This supplies the limit step for smooth approximation arguments. -/
theorem hasWeakAngularDeriv_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F G : ι → ComplexCircleL2} {F₀ G₀ : ComplexCircleL2}
    (hF : Tendsto F l (𝓝 F₀)) (hG : Tendsto G l (𝓝 G₀))
    (hweak : ∀ᶠ i in l, HasWeakAngularDeriv (F i) (G i)) :
    HasWeakAngularDeriv F₀ G₀ := by
  apply hasWeakAngularDeriv_of_coeff
  intro n
  have hc : Continuous (fun v : ComplexCircleL2 ↦ fourierCoeff v n) := by
    have H := (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n).continuous.comp circleFourierEquiv.continuous
    change Continuous (fun v ↦ circleFourierEquiv v n) at H
    simpa only [circleFourierEquiv_apply] using H
  have hleft := (hc.tendsto G₀).comp hG
  have hright := ((hc.tendsto F₀).comp hF).const_mul (Complex.I * (n : ℂ))
  have he : (fun i ↦ fourierCoeff (G i) n) =ᶠ[l]
      fun i ↦ Complex.I * (n : ℂ) * fourierCoeff (F i) n :=
    hweak.mono (fun i hi ↦ coeff_of_hasWeakAngularDeriv hi n)
  exact tendsto_nhds_unique hleft (hright.congr' he.symm)

/-- Restricting the complex test identity to real tests gives the ordinary
real integration-by-parts formula for the original L² representatives. -/
theorem HasWeakAngularDeriv.real_test {F G : CircleL2}
    (h : HasWeakAngularDeriv (complexify F) (complexify G))
    (φ φ' : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : Continuous φ')
    (hper : φ (2 * Real.pi) = φ 0) :
    (∫ θ, AddCircle.liftIoc (2 * Real.pi) 0 φ θ * G θ ∂CircleMeasure) =
      -(∫ θ, AddCircle.liftIoc (2 * Real.pi) 0 φ' θ * F θ ∂CircleMeasure) := by
  have H := h (fun t ↦ (φ t : ℂ)) (fun t ↦ (φ' t : ℂ))
    (fun t ↦ (hφ t).ofReal_comp) (Complex.continuous_ofReal.comp hφ')
    (congrArg ((↑) : ℝ → ℂ) hper)
  have he (v : CircleL2) (ψ : ℝ → ℝ) :
      (∫ θ, conj (AddCircle.liftIoc (2 * Real.pi) 0 (fun t ↦ (ψ t : ℂ)) θ) *
        (complexify v) θ ∂CircleMeasure) =
      ((∫ θ, AddCircle.liftIoc (2 * Real.pi) 0 ψ θ * v θ ∂CircleMeasure : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) v] with θ hθ
    change conj ((AddCircle.liftIoc (2 * Real.pi) 0 ψ θ : ℝ) : ℂ) *
      (complexify v) θ = ((AddCircle.liftIoc (2 * Real.pi) 0 ψ θ * v θ : ℝ) : ℂ)
    change (complexify v) θ = (v θ : ℂ) at hθ
    rw [hθ]
    simp only [Complex.conj_ofReal, Complex.ofReal_mul]
  rw [he G φ, he F φ', ← Complex.ofReal_neg] at H
  exact Complex.ofReal_injective H

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [DecidableEq κ] [Nonempty κ]

private theorem i12_coeff (f : B12 κ) (k : κ) (n : ℤ) :
    fourierCoeff (complexify (i12 f k)) n = f.1 (k, n) := by
  rw [i12_apply_synthesis]
  exact fourierCoeff_realField _ f (k, n)

/-- The installed B32 angular derivative is weak for the same actual i12
syntheses. This holds for every Sobolev element without a smoothness premise. -/
theorem angularDerivative_weak (f : B32 κ) (k : κ) :
    HasWeakAngularDeriv (complexify (i12 (j32 f) k))
      (complexify (i12 (angularDerivative f) k)) := by
  apply hasWeakAngularDeriv_of_coeff
  intro n
  rw [i12_coeff, i12_coeff, angularDerivative_coeff, j32_apply_coeff]

/-- The genuine real weak angular derivative of every installed B32 trace. -/
theorem angularDerivative_real_test (f : B32 κ) (k : κ)
    (φ φ' : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : Continuous φ')
    (hper : φ (2 * Real.pi) = φ 0) :
    (∫ θ, AddCircle.liftIoc (2 * Real.pi) 0 φ θ * (i12 (angularDerivative f) k) θ ∂CircleMeasure) =
      -(∫ θ, AddCircle.liftIoc (2 * Real.pi) 0 φ' θ * (i12 (j32 f) k) θ ∂CircleMeasure) :=
  (angularDerivative_weak f k).real_test φ φ' hφ hφ' hper

end SteklovLean.BoundaryWeakAngularDerivative

section AxiomCheck

/-- info: 'SteklovLean.BoundaryWeakAngularDerivative.HasWeakAngularDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakAngularDerivative.HasWeakAngularDeriv

/-- info: 'SteklovLean.BoundaryWeakAngularDerivative.hasWeakAngularDeriv_of_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakAngularDerivative.hasWeakAngularDeriv_of_coeff

/-- info: 'SteklovLean.BoundaryWeakAngularDerivative.coeff_of_hasWeakAngularDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakAngularDerivative.coeff_of_hasWeakAngularDeriv

/-- info: 'SteklovLean.BoundaryWeakAngularDerivative.hasWeakAngularDeriv_iff_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakAngularDerivative.hasWeakAngularDeriv_iff_coeff

/-- info: 'SteklovLean.BoundaryWeakAngularDerivative.hasWeakAngularDeriv_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakAngularDerivative.hasWeakAngularDeriv_of_tendsto

/-- info: 'SteklovLean.BoundaryWeakAngularDerivative.HasWeakAngularDeriv.real_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakAngularDerivative.HasWeakAngularDeriv.real_test

/-- info: 'SteklovLean.BoundaryWeakAngularDerivative.angularDerivative_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakAngularDerivative.angularDerivative_weak

/-- info: 'SteklovLean.BoundaryWeakAngularDerivative.angularDerivative_real_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakAngularDerivative.angularDerivative_real_test

end AxiomCheck
