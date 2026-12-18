module

public import SteklovLean.MeyersSerrin

@[expose] public section

/-!
# Mollification using only local weak identities

The reflected kernel is an admissible weak test whenever its support stays in
the original open domain. This gives genuine classical derivatives of the smooth
convolution without postulating a weak extension across a physical boundary.
-/

noncomputable section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace SteklovLean.LocalWeakConvolution

open WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The local weak identity can be tested against the reflected kernel
when that particular test is supported in the weak domain. -/
theorem convolution_comm_weakDeriv_on {f g : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOn μ f g v U)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (x : E)
    (hs : tsupport (fun y ↦ φ (x - y)) ⊆ U) :
    ∫ y, f y * fderiv ℝ φ (x - y) v ∂μ = ∫ y, g y * φ (x - y) ∂μ := by
  have ht := H (fun y ↦ φ (x - y)) (contDiff_reflect x hφ) (hasCompactSupport_reflect x hφc) hs
  have he : (∫ y, f y * fderiv ℝ (fun z ↦ φ (x - z)) y v ∂μ) =
      -∫ y, f y * fderiv ℝ φ (x - y) v ∂μ := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by dsimp only; rw [fderiv_reflect x hφ y v]; ring
  rw [he] at ht
  exact neg_injective ht

/-- Pointwise differentiation of a convolution uses the local weak
derivative whenever the reflected test kernel stays inside its domain. -/
theorem fderiv_convolution_eq_weakDeriv_on
    {f g : E → ℝ} (hf : LocallyIntegrable f μ) {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOn μ f g v U)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (x : E)
    (hs : tsupport (fun y ↦ φ (x - y)) ⊆ U) :
    fderiv ℝ (f ⋆[lsmul ℝ ℝ, μ] φ) x v = (g ⋆[lsmul ℝ ℝ, μ] φ) x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hd := hφc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hφ1 x
  rw [hd.fderiv, convolution_precompR_apply (L := lsmul ℝ ℝ) hf (hφc.fderiv ℝ)
    (hφ1.continuous_fderiv one_ne_zero) x v]
  exact convolution_comm_weakDeriv_on H hφ hφc x hs

/-- Ordered second derivatives follow from two local weak identities.
An open set of admissible kernel centres provides the neighbourhood equality
needed to differentiate the first convolution identity. -/
theorem second_fderiv_convolution_eq_weakDeriv_on
    {f g h : E → ℝ} (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ)
    {v w : E} {U V : Set E} (H : HasWeakSecondLineDerivAtOn μ f g h v w U)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hV : IsOpen V) (hs : ∀ x ∈ V, tsupport (fun y ↦ φ (x - y)) ⊆ U)
    {x : E} (hx : x ∈ V) :
    fderiv ℝ (fun y ↦ fderiv ℝ (f ⋆[lsmul ℝ ℝ, μ] φ) y v) x w =
      (h ⋆[lsmul ℝ ℝ, μ] φ) x := by
  have he : (fun y ↦ fderiv ℝ (f ⋆[lsmul ℝ ℝ, μ] φ) y v) =ᶠ[𝓝 x]
      (g ⋆[lsmul ℝ ℝ, μ] φ) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact fderiv_convolution_eq_weakDeriv_on hf H.1 hφ hφc y (hs y hy)
  rw [he.fderiv_eq]
  exact fderiv_convolution_eq_weakDeriv_on hg H.2 hφ hφc x (hs x hx)

/-- info: 'SteklovLean.LocalWeakConvolution.convolution_comm_weakDeriv_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms convolution_comm_weakDeriv_on

/-- info: 'SteklovLean.LocalWeakConvolution.fderiv_convolution_eq_weakDeriv_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_convolution_eq_weakDeriv_on

/-- info: 'SteklovLean.LocalWeakConvolution.second_fderiv_convolution_eq_weakDeriv_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms second_fderiv_convolution_eq_weakDeriv_on

end SteklovLean.LocalWeakConvolution
