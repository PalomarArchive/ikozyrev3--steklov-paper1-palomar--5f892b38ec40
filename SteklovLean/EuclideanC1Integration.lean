module

public import SteklovLean.EuclideanClosable

@[expose] public section

/-! # Local integration by parts with C1 compact tests

Finite regularity suffices; in particular a localized C2 solution need not be
replaced by an infinitely smooth test before applying these identities.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace SteklovLean.EuclideanC1Integration

open EuclideanClosable
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The directional derivative of a C1 scalar is continuous. -/
theorem continuous_fderiv_apply {t : E → ℝ} (ht : ContDiff ℝ 1 t) (v : E) :
    Continuous (fun x ↦ fderiv ℝ t x v) :=
  (ht.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- The existing local integration-by-parts argument needs only C1 tests. -/
theorem integral_fderiv_mul_test (v : E) {U : Set E} (hU : IsOpen U) {f t : E → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (ht : ContDiff ℝ 1 t)
    (htc : HasCompactSupport t) (htU : tsupport t ⊆ U) :
    (∫ x, fderiv ℝ f x v * t x ∂μ) = -∫ x, f x * fderiv ℝ t x v ∂μ := by
  have hdf : ContinuousOn (fun x ↦ fderiv ℝ f x v) U :=
    (hf.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
  have hdt := continuous_fderiv_apply ht v
  have hdtc := hasCompactSupport_fderiv_apply htc v
  have hdtU := (tsupport_fderiv_apply_subset (φ := t) v).trans htU
  have hi1 : Integrable (fun x ↦ fderiv ℝ f x v * t x) μ :=
    (continuous_mul_of_continuousOn hU hdf ht.continuous htU).integrable_of_hasCompactSupport
      htc.mul_left
  have hi2 : Integrable (fun x ↦ f x * fderiv ℝ t x v) μ :=
    (continuous_mul_of_continuousOn hU hf.continuousOn hdt hdtU).integrable_of_hasCompactSupport
      hdtc.mul_left
  have hi3 : Integrable (fun x ↦ f x * t x) μ :=
    (continuous_mul_of_continuousOn hU hf.continuousOn ht.continuous htU).integrable_of_hasCompactSupport
      htc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
    (fun x hx ↦ (hf.contDiffAt (hU.mem_nhds (htU hx))).differentiableAt (by norm_num))
    (fun x _ ↦ (ht.differentiable (by norm_num)).differentiableAt)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Local C1 regularity is global when the entire support lies in the open
regularity domain. No regularity outside that domain is required as input. -/
theorem contDiff_of_tsupport_subset {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (hfU : tsupport f ⊆ U) : ContDiff ℝ 1 f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hxs : x ∉ tsupport f := fun h ↦ hx (hfU h)
    have heq : f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxs] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- The full-space integral of a directional derivative of a compact C1 scalar
vanishes. Integrability is derived in the integration-by-parts theorem. -/
theorem integral_fderiv_eq_zero {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (v : E) :
    (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  have h := integral_fderiv_mul_test (μ := μ) v isOpen_univ
    (f := fun _ ↦ (1 : ℝ)) contDiffOn_const hf hfc (subset_univ _)
  simpa using h.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Local continuity also glues globally when the support is contained in U. -/
theorem continuous_of_tsupport_subset {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContinuousOn f U) (hfU : tsupport f ⊆ U) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.continuousAt (hU.mem_nhds hx)
  · have hxs : x ∉ tsupport f := fun h ↦ hx (hfU h)
    have heq : f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxs] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact continuousAt_const.congr heq.symm

omit [FiniteDimensional ℝ E] in
/-- Integrability from the actual local domain and compact support. -/
theorem integrable_of_continuousOn_compactSupport {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContinuousOn f U) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
    Integrable f μ :=
  (continuous_of_tsupport_subset hU hf hfU).integrable_of_hasCompactSupport hfc

end SteklovLean.EuclideanC1Integration

/-- info: 'SteklovLean.EuclideanC1Integration.integral_fderiv_mul_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanC1Integration.integral_fderiv_mul_test

/-- info: 'SteklovLean.EuclideanC1Integration.integral_fderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanC1Integration.integral_fderiv_eq_zero
