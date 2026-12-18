module

public import SteklovLean.BoundaryWeakAngularDerivative
public import SteklovLean.BoundaryInverseParameter
public import SteklovLean.WeakDeriv

@[expose] public section

/-!
# Weak differentiation in the genuine boundary-line parameter

The actual inverse angle transports a circle weak derivative to the open
fundamental line window. The factor scale⁻¹ comes from the affine coordinate;
the exact Haar normalization and the half-open cut are accounted for.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ENNReal ContDiff

namespace SteklovLean.BoundaryWeakParameter

open BoundaryRealL2 BoundaryLinePeriodization BoundaryInverseParameter
open BoundaryWeakAngularDerivative WeakDeriv

/-- Every actual circle L² field is L² after inverse-angle reading on any
subset of the source window. This is derived from the actual measure bound. -/
theorem memLp_angleParameter (F : CircleL2) {scale : ℝ} (hs : 0 < scale)
    {K : Set ℝ} (hKI : K ⊆ Icc (-scale * Real.pi) (scale * Real.pi)) :
    MemLp ((F : AddCircle (2 * Real.pi) → ℝ) ∘ angleParameter scale) 2 (volume.restrict K) :=
  ((Lp.memLp F).of_measure_le_smul ENNReal.ofReal_ne_top (map_angleParameter_le hs hKI)).comp_of_map
    (angleParameter_measurable scale).aemeasurable

/-- Exact integral transport across the actual half-open source window. -/
theorem integral_angleParameter_window {scale : ℝ} (hs : 0 < scale)
    (f : AddCircle (2 * Real.pi) → ℝ) (hf : Measurable f) :
    (∫ t in Ioc (-scale * Real.pi) (scale * Real.pi), f (angleParameter scale t)) =
      (2 * Real.pi * scale) * ∫ θ, f θ ∂CircleMeasure := by
  rw [restrict_Ioc_eq_restrict_Icc,
    ← integral_map_of_stronglyMeasurable (angleParameter_measurable scale) hf.stronglyMeasurable,
    map_angleParameter_window hs, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi * scale), smul_eq_mul]

/-- A test supported in the true source window has the exact same integral
reading on the line and on the circle, with the normalized-Haar factor. -/
theorem integral_test (F : CircleL2) {scale : ℝ} (hs : 0 < scale)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hzero : ∀ t ∉ Ioc (-scale * Real.pi) (scale * Real.pi), ψ t = 0) :
    (∫ t, ψ t * F (angleParameter scale t)) =
      (2 * Real.pi * scale) * ∫ θ, ψ (parameter scale θ) * F θ ∂CircleMeasure := by
  let f : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ ψ (parameter scale θ) * F θ
  have hf : Measurable f := (hψ.comp (parameter_measurable scale)).mul (Lp.stronglyMeasurable F).measurable
  calc
    _ = ∫ t in Ioc (-scale * Real.pi) (scale * Real.pi), ψ t * F (angleParameter scale t) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [hzero t ht, zero_mul]
    _ = ∫ t in Ioc (-scale * Real.pi) (scale * Real.pi), f (angleParameter scale t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      dsimp only [f]
      rw [parameter_angleParameter hs ht]
    _ = _ := integral_angleParameter_window hs f hf

/-- A circle weak derivative becomes a genuine local weak line derivative
with the inverse scale factor. No pointwise differentiability of F is used. -/
theorem weakLine_of_weakAngular {F G : CircleL2}
    (h : HasWeakAngularDeriv (complexify F) (complexify G))
    {scale : ℝ} (hs : 0 < scale) :
    HasWeakLineDerivAtOn volume
      (fun t ↦ F (angleParameter scale t))
      (fun t ↦ scale⁻¹ * G (angleParameter scale t)) 1
      (Ioo (-scale * Real.pi) (scale * Real.pi)) := by
  intro ψ hψ _ hψU
  have hzero (t : ℝ) (ht : t ∉ Ioc (-scale * Real.pi) (scale * Real.pi)) : ψ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun H ↦ ht (Ioo_subset_Ioc_self (hψU H)))
  have hdU : tsupport (deriv ψ) ⊆ Ioo (-scale * Real.pi) (scale * Real.pi) :=
    tsupport_deriv_subset.trans hψU
  have hd0 (t : ℝ) (ht : t ∉ Ioc (-scale * Real.pi) (scale * Real.pi)) : deriv ψ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun H ↦ ht (Ioo_subset_Ioc_self (hdU H)))
  let φ : ℝ → ℝ := fun θ ↦ ψ (scale * (θ - Real.pi))
  let φ' : ℝ → ℝ := fun θ ↦ scale * deriv ψ (scale * (θ - Real.pi))
  have hφ (θ : ℝ) : HasDerivAt φ (φ' θ) θ := by
    have H := ((hψ.differentiable (by simp)) (scale * (θ - Real.pi))).hasDerivAt.comp θ
      (((hasDerivAt_id θ).sub_const Real.pi).const_mul scale)
    simpa only [comp_def, id_eq, mul_one, φ, φ', mul_comm] using H
  have hφ' : Continuous φ' := continuous_const.mul
    ((hψ.continuous_deriv (by simp)).comp (by fun_prop))
  have hl : ψ (-scale * Real.pi) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun H ↦ (lt_irrefl _) (hψU H).1)
  have hr : ψ (scale * Real.pi) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun H ↦ (lt_irrefl _) (hψU H).2)
  have hp : φ (2 * Real.pi) = φ 0 := by
    dsimp only [φ]
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, hr,
      zero_sub, mul_neg, ← neg_mul, hl]
  have H := h.real_test φ φ' hφ hφ' hp
  change (∫ θ, ψ (parameter scale θ) * G θ ∂CircleMeasure) =
    -(∫ θ, (scale * deriv ψ (parameter scale θ)) * F θ ∂CircleMeasure) at H
  simp_rw [mul_assoc] at H
  rw [integral_const_mul] at H
  have hleft : (∫ t, F (angleParameter scale t) * fderiv ℝ ψ t 1) =
      (2 * Real.pi * scale) * ∫ θ, deriv ψ (parameter scale θ) * F θ ∂CircleMeasure := by
    simp only [fderiv_apply_one_eq_deriv]
    simp_rw [mul_comm (F (angleParameter scale _))]
    exact integral_test F hs (hψ.continuous_deriv (by simp)).measurable hd0
  have hright : (∫ t, (scale⁻¹ * G (angleParameter scale t)) * ψ t) =
      scale⁻¹ * ((2 * Real.pi * scale) * ∫ θ, ψ (parameter scale θ) * G θ ∂CircleMeasure) := by
    simp_rw [show ∀ t, (scale⁻¹ * G (angleParameter scale t)) * ψ t =
      scale⁻¹ * (ψ t * G (angleParameter scale t)) from fun t ↦ by ring]
    rw [integral_const_mul, integral_test G hs hψ.continuous.measurable hzero]
  rw [hleft, hright, H]
  field_simp

/-- Both weak slots have actual L² control on every compact subwindow of
the same raw Lebesgue parameter measure. -/
theorem weakLine_locallyL2_of_weakAngular {F G : CircleL2}
    (h : HasWeakAngularDeriv (complexify F) (complexify G))
    {scale : ℝ} (hs : 0 < scale) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (fun t ↦ F (angleParameter scale t))
      (fun t ↦ scale⁻¹ * G (angleParameter scale t)) 1
      (Ioo (-scale * Real.pi) (scale * Real.pi)) := by
  refine ⟨weakLine_of_weakAngular h hs, fun K _ hKU ↦ ?_⟩
  exact ⟨memLp_angleParameter F hs (hKU.trans Ioo_subset_Icc_self),
    (memLp_angleParameter G hs (hKU.trans Ioo_subset_Icc_self)).const_mul scale⁻¹⟩

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale BoundaryTangentialDerivative

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [DecidableEq κ] [Nonempty κ]

/-- The original installed tangentialDerivative, with its actual i12
representative, is the weak line derivative of the original B32 trace.
The almost-everywhere scalar identity is transported through the true angle. -/
theorem b32_tangential_weakLine (f : B32 κ) (k : κ) {scale : ℝ} (hs : 0 < scale) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (fun t ↦ (i12 (j32 f) k) (angleParameter scale t))
      (fun t ↦ (i12 (tangentialDerivative scale f) k) (angleParameter scale t)) 1
      (Ioo (-scale * Real.pi) (scale * Real.pi)) := by
  have H := weakLine_locallyL2_of_weakAngular (angularDerivative_weak f k) hs
  have he : i12 (tangentialDerivative scale f) k = scale⁻¹ • i12 (angularDerivative f) k := by
    change i12 (scale⁻¹ • angularDerivative f) k = _
    rw [map_smul]
    rfl
  have hae : (i12 (tangentialDerivative scale f) k : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      fun θ ↦ scale⁻¹ * (i12 (angularDerivative f) k) θ := by
    rw [he]
    exact Lp.coeFn_smul _ _
  have hp := QuasiMeasurePreserving.ae_eq_comp (angleParameter_quasiMeasurePreserving hs
    (K := Ioo (-scale * Real.pi) (scale * Real.pi)) Ioo_subset_Icc_self) hae.symm
  apply H.congr_ae_on (ae_of_all _ (fun _ _ ↦ rfl))
  have hp' := (ae_restrict_iff' measurableSet_Ioo).mp hp
  simpa only [Filter.EventuallyEq, comp_apply] using hp'

end SteklovLean.BoundaryWeakParameter

section AxiomCheck

/-- info: 'SteklovLean.BoundaryWeakParameter.memLp_angleParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakParameter.memLp_angleParameter

/-- info: 'SteklovLean.BoundaryWeakParameter.integral_angleParameter_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakParameter.integral_angleParameter_window

/-- info: 'SteklovLean.BoundaryWeakParameter.integral_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakParameter.integral_test

/-- info: 'SteklovLean.BoundaryWeakParameter.weakLine_of_weakAngular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakParameter.weakLine_of_weakAngular

/-- info: 'SteklovLean.BoundaryWeakParameter.weakLine_locallyL2_of_weakAngular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakParameter.weakLine_locallyL2_of_weakAngular

/-- info: 'SteklovLean.BoundaryWeakParameter.b32_tangential_weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakParameter.b32_tangential_weakLine

end AxiomCheck
