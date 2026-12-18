module

public import SteklovLean.HalfSpaceSmoothGreenWitness
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import SteklovLean.HalfSpaceInwardSupport
public import SteklovLean.CylinderFourierODE

@[expose] public section

/-!
# Fourier reading of actual smooth boundary-chart functions

A tangential affine rescaling places a fixed support strip strictly inside
the fundamental interval. The resulting circle function is read from the
original scalar. Endpoint matching, continuity, and both angular Fourier
derivative identities are derived; no coefficient family is supplied.
-/

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Topology Interval

namespace SteklovLean.SmoothBoundaryFourierReading

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceSmoothGreenWitness
open CylinderFourierODE CircleFourierL2

/-- The normal coordinate is unchanged; only the tangential coordinate is
translated and scaled. -/
def slicePoint (scale s θ : ℝ) : CoordinatePlane :=
  cle.symm (s, scale * (θ - Real.pi))

def slice (f : CoordinatePlane → ℝ) (scale s : ℝ) (θ : ℝ) : ℂ :=
  (f (slicePoint scale s θ) : ℂ)

def circleSlice (f : CoordinatePlane → ℝ) (scale s : ℝ) :
    AddCircle (2 * Real.pi) → ℂ :=
  AddCircle.liftIoc (2 * Real.pi) 0 (slice f scale s)

theorem slice_contDiff {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (scale s : ℝ) : ContDiff ℝ ∞ (slice f scale s) := by
  exact Complex.ofRealCLM.contDiff.comp
    (hf.comp (cle.symm.contDiff.comp (contDiff_const.prodMk
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))))

/-- The angular derivative is the original tangential derivative with
the exact affine scale factor. -/
theorem slice_hasDerivAt {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (scale s θ : ℝ) :
    HasDerivAt (slice f scale s)
      ((scale * fderiv ℝ f (slicePoint scale s θ) (coordinateAxis 1) : ℝ) : ℂ) θ := by
  have hpair : HasDerivAt (fun t : ℝ ↦ (s, scale * (t - Real.pi))) (0, scale) θ := by
    simpa using (hasDerivAt_const θ s).prodMk
      (((hasDerivAt_id θ).sub_const Real.pi).const_mul scale)
  have hpoint := cle.symm.hasFDerivAt.comp_hasDerivAt θ hpair
  have he : cle.symm (0, scale) = scale • coordinateAxis 1 := by
    funext i
    fin_cases i <;> simp [coordinateAxis]
  have h := (hf.differentiable (by simp) (slicePoint scale s θ)).hasFDerivAt.comp_hasDerivAt
    θ hpoint
  have hreal : HasDerivAt (fun t ↦ f (slicePoint scale s t))
      (scale * fderiv ℝ f (slicePoint scale s θ) (coordinateAxis 1)) θ := by
    simpa only [ContinuousLinearEquiv.coe_coe, he, map_smul, smul_eq_mul,
      Function.comp_def, slicePoint] using h
  exact hreal.ofReal_comp

/-- Both endpoints are outside topological support, so every derivative
also vanishes there. This is stronger than merely assigning equal endpoint values. -/
theorem endpoints_notMem_tsupport {f : CoordinatePlane → ℝ} {R scale : ℝ}
    (hf : tsupport f ⊆ {x | |x 1| ≤ R}) (hscale : R < scale * Real.pi) (s : ℝ) :
    (0 : ℝ) ∉ tsupport (slice f scale s) ∧
    2 * Real.pi ∉ tsupport (slice f scale s) := by
  have hs : tsupport (slice f scale s) ⊆ (slicePoint scale s) ⁻¹' tsupport f := by
    have hc : Continuous (slicePoint scale s) := by
      exact cle.symm.continuous.comp (continuous_const.prodMk
        (continuous_const.mul (continuous_id.sub continuous_const)))
    exact (tsupport_comp_subset_preimage (fun y : CoordinatePlane ↦ (f y : ℂ)) hc).trans
      (preimage_mono (tsupport_comp_subset (g := fun r : ℝ ↦ (r : ℂ)) rfl f))
  constructor
  · intro h
    have H := hf (hs h)
    have H' : |scale * Real.pi| ≤ R := by
      simpa [slicePoint, mul_neg] using H
    exact (not_le_of_gt hscale) ((le_abs_self _).trans H')
  · intro h
    have H := hf (hs h)
    have H' : |scale * Real.pi| ≤ R := by
      simpa only [mem_ofPred_eq, slicePoint, cle_symm_apply_one,
        show 2 * Real.pi - Real.pi = Real.pi by ring] using H
    exact (not_le_of_gt hscale) ((le_abs_self _).trans H')

theorem circleSlice_continuous {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) : Continuous (circleSlice f scale s) := by
  obtain ⟨h0, hp⟩ := endpoints_notMem_tsupport hs hscale s
  exact AddCircle.liftIoc_zero_continuous
    ((image_eq_zero_of_notMem_tsupport h0).trans (image_eq_zero_of_notMem_tsupport hp).symm)
    (slice_contDiff hf scale s).continuous.continuousOn

/-- The genuine periodized slice belongs to the Haar L² space. -/
theorem circleSlice_memLp {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) :
    MemLp (circleSlice f scale s) 2 AddCircle.haarAddCircle :=
  (circleSlice_continuous hf hs hscale s).memLp_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

/-- The first angular identity reads the derivative of the actual slice,
including its zero mode. -/
theorem fourierCoeff_angular_deriv {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) (n : ℤ) :
    fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 (deriv (slice f scale s))) n =
      Complex.I * (n : ℂ) * fourierCoeff (circleSlice f scale s) n := by
  have h := slice_contDiff hf scale s
  obtain ⟨h0, hp⟩ := endpoints_notMem_tsupport hs hscale s
  exact fourierCoeff_liftIoc_deriv_eq n
    (fun θ _ ↦ (h.differentiable (by simp) θ).hasDerivAt)
    ((h.continuous_deriv (by simp)).intervalIntegrable _ _)
    ((image_eq_zero_of_notMem_tsupport hp).trans (image_eq_zero_of_notMem_tsupport h0).symm)

/-- The second angular identity also uses the actual second derivative;
vanishing near the endpoints supplies the derivative matching condition. -/
theorem fourierCoeff_angular_second {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) (n : ℤ) :
    fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 (deriv (deriv (slice f scale s)))) n =
      -((n : ℂ) ^ 2) * fourierCoeff (circleSlice f scale s) n := by
  have h := slice_contDiff hf scale s
  have hd : ContDiff ℝ ∞ (deriv (slice f scale s)) := h.deriv'
  obtain ⟨h0, hp⟩ := endpoints_notMem_tsupport hs hscale s
  exact fourierCoeff_liftIoc_secondDeriv_eq' n
    (fun θ _ ↦ (h.differentiable (by simp) θ).hasDerivAt)
    (hd.continuous.intervalIntegrable _ _)
    ((image_eq_zero_of_notMem_tsupport hp).trans (image_eq_zero_of_notMem_tsupport h0).symm)
    (fun θ _ ↦ (hd.differentiable (by simp) θ).hasDerivAt)
    ((hd.continuous_deriv (by simp)).intervalIntegrable _ _)
    ((deriv_of_notMem_tsupport hp).trans (deriv_of_notMem_tsupport h0).symm)

/-- info: 'SteklovLean.SmoothBoundaryFourierReading.slicePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slicePoint

/-- info: 'SteklovLean.SmoothBoundaryFourierReading.slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slice

/-- info: 'SteklovLean.SmoothBoundaryFourierReading.circleSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleSlice

/-- info: 'SteklovLean.SmoothBoundaryFourierReading.slice_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slice_contDiff

/-- info: 'SteklovLean.SmoothBoundaryFourierReading.slice_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slice_hasDerivAt

/-- info: 'SteklovLean.SmoothBoundaryFourierReading.endpoints_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoints_notMem_tsupport

/-- info: 'SteklovLean.SmoothBoundaryFourierReading.circleSlice_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleSlice_continuous

/-- info: 'SteklovLean.SmoothBoundaryFourierReading.circleSlice_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleSlice_memLp

/-- info: 'SteklovLean.SmoothBoundaryFourierReading.fourierCoeff_angular_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourierCoeff_angular_deriv

/-- info: 'SteklovLean.SmoothBoundaryFourierReading.fourierCoeff_angular_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourierCoeff_angular_second

end SteklovLean.SmoothBoundaryFourierReading
