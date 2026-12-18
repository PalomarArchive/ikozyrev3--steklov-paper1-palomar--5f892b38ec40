module

public import SteklovLean.SmoothBoundaryFourierReading
public import SteklovLean.ProductCollarFullH2Parseval

@[expose] public section

/-!
# The actual smooth coordinate jet and its Fourier coefficients

All slices and coefficients are read from one smooth scalar. Joint continuity
across the angular seam follows by lifting into continuous normal-coordinate
functions. Normal coefficient derivatives are then derived by differentiation
under the Haar integral, with no regularity assumption on supplied coefficients.
-/

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Topology

namespace SteklovLean.SmoothBoundaryFourierJet

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceSmoothGreenWitness
open SmoothBoundaryFourierReading CircleFourierL2

def coordDeriv (f : CoordinatePlane → ℝ) (i : Fin 2) : CoordinatePlane → ℝ :=
  fun x ↦ fderiv ℝ f x (coordinateAxis i)

theorem coordDeriv_contDiff {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (coordDeriv f i) :=
  EuclideanClosable.contDiff_fderiv_apply hf (coordinateAxis i)

theorem coordDeriv_support_subset (f : CoordinatePlane → ℝ) (i : Fin 2) :
    tsupport (coordDeriv f i) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (coordinateAxis i)

/-- Lifting into C(ℝ, ℂ) proves joint continuity, including at the angular seam. -/
theorem circleSlice_joint_continuous {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) :
    Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ circleSlice f scale p.1 p.2) := by
  let G : C(ℝ × ℝ, ℂ) := ⟨fun p ↦ slice f scale p.2 p.1,
    Complex.continuous_ofReal.comp (hf.continuous.comp (cle.symm.continuous.comp
      (continuous_snd.prodMk (continuous_const.mul (continuous_fst.sub continuous_const)))))⟩
  have hend : G.curry 0 = G.curry (2 * Real.pi) := by
    apply ContinuousMap.ext
    intro s
    obtain ⟨h0, hp⟩ := endpoints_notMem_tsupport hs hscale s
    exact (image_eq_zero_of_notMem_tsupport h0).trans
      (image_eq_zero_of_notMem_tsupport hp).symm
  have hG : Continuous (AddCircle.liftIoc (2 * Real.pi) 0 G.curry) :=
    AddCircle.liftIoc_zero_continuous hend G.curry.continuous.continuousOn
  exact continuous_eval.comp ((hG.comp continuous_snd).prodMk continuous_fst)

/-- The normal derivative has no affine scale factor. -/
theorem slice_normal_hasDerivAt {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (scale s θ : ℝ) :
    HasDerivAt (fun t ↦ slice f scale t θ) (slice (coordDeriv f 0) scale s θ) s := by
  have hpair : HasDerivAt (fun t : ℝ ↦ (t, scale * (θ - Real.pi))) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s _)
  have hpoint := cle.symm.hasFDerivAt.comp_hasDerivAt s hpair
  have h := (hf.differentiable (by simp) (slicePoint scale s θ)).hasFDerivAt.comp_hasDerivAt
    s hpoint
  have hreal : HasDerivAt (fun t ↦ f (slicePoint scale t θ))
      (coordDeriv f 0 (slicePoint scale s θ)) s := by
    simpa only [ContinuousLinearEquiv.coe_coe, cle_symm_one_zero,
      Function.comp_def, slicePoint, coordDeriv] using h
  exact hreal.ofReal_comp

theorem circleSlice_normal_hasDerivAt {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (scale s : ℝ) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (fun t ↦ circleSlice f scale t θ)
      (circleSlice (coordDeriv f 0) scale s θ) s :=
  slice_normal_hasDerivAt hf scale s (AddCircle.equivIoc (2 * Real.pi) 0 θ)

/-- Actual Fourier coefficients, with the normal coordinate last. -/
def coeff (f : CoordinatePlane → ℝ) (scale : ℝ) (n : ℤ) (s : ℝ) : ℂ :=
  fourierCoeff (circleSlice f scale s) n

theorem coeff_hasDerivAt {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (n : ℤ) (s : ℝ) :
    HasDerivAt (coeff f scale n) (coeff (coordDeriv f 0) scale n s) s := by
  apply CylinderFourierDifferentiation.hasDerivAt_fourierCoeff_of_joint_continuous
    (circleSlice_joint_continuous hf hs hscale)
    (circleSlice_joint_continuous (coordDeriv_contDiff hf 0)
      ((coordDeriv_support_subset f 0).trans hs) hscale)
  intro θ t
  exact (circleSlice_normal_hasDerivAt hf scale t θ).const_smul (fourier (-n) θ : ℂ)

theorem deriv_coeff {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (n : ℤ) :
    deriv (coeff f scale n) = coeff (coordDeriv f 0) scale n :=
  funext fun s ↦ (coeff_hasDerivAt hf hs hscale n s).deriv

/-- C¹ coefficient regularity is derived from smoothness of the actual
scalar and its normal jet, as required by the collar trace inequality. -/
theorem coeff_contDiff_one {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (n : ℤ) : ContDiff ℝ 1 (coeff f scale n) := by
  rw [contDiff_one_iff_deriv, deriv_coeff hf hs hscale n]
  exact ⟨fun s ↦ (coeff_hasDerivAt hf hs hscale n s).differentiableAt,
    (show Differentiable ℝ (coeff (coordDeriv f 0) scale n) from fun s ↦
      (coeff_hasDerivAt (coordDeriv_contDiff hf 0)
        ((coordDeriv_support_subset f 0).trans hs) hscale n s).differentiableAt).continuous⟩

theorem deriv_deriv_coeff {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (n : ℤ) :
    deriv (deriv (coeff f scale n)) = coeff (coordDeriv (coordDeriv f 0) 0) scale n := by
  rw [deriv_coeff hf hs hscale n,
    deriv_coeff (coordDeriv_contDiff hf 0) ((coordDeriv_support_subset f 0).trans hs) hscale n]

theorem coeff_contDiff_two {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (n : ℤ) : ContDiff ℝ 2 (coeff f scale n) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (coeff_hasDerivAt hf hs hscale n s).differentiableAt, by simp, ?_⟩
  rw [deriv_coeff hf hs hscale n]
  exact coeff_contDiff_one (coordDeriv_contDiff hf 0)
    ((coordDeriv_support_subset f 0).trans hs) hscale n

theorem coeff_tangential {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) (n : ℤ) :
    (scale : ℂ) * coeff (coordDeriv f 1) scale n s =
      Complex.I * (n : ℂ) * coeff f scale n s := by
  have he : deriv (slice f scale s) = fun θ ↦ (scale : ℂ) * slice (coordDeriv f 1) scale s θ := by
    funext θ
    rw [(slice_hasDerivAt hf scale s θ).deriv]
    simp only [slice, coordDeriv, Complex.ofReal_mul]
  have h := fourierCoeff_angular_deriv hf hs hscale s n
  rw [he] at h
  change fourierCoeff (fun θ ↦ (scale : ℂ) * circleSlice (coordDeriv f 1) scale s θ) n = _ at h
  rw [fourierCoeff.const_mul] at h
  exact h

theorem coeff_tangential_second {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) (n : ℤ) :
    (scale : ℂ) ^ 2 * coeff (coordDeriv (coordDeriv f 1) 1) scale n s =
      -((n : ℂ) ^ 2) * coeff f scale n s := by
  have h1 := coeff_tangential hf hs hscale s n
  have h2 := coeff_tangential (coordDeriv_contDiff hf 1)
    ((coordDeriv_support_subset f 1).trans hs) hscale s n
  calc
    _ = (scale : ℂ) * ((scale : ℂ) * coeff (coordDeriv (coordDeriv f 1) 1) scale n s) := by ring
    _ = (scale : ℂ) * (Complex.I * (n : ℂ) * coeff (coordDeriv f 1) scale n s) := by rw [h2]
    _ = Complex.I * (n : ℂ) * ((scale : ℂ) * coeff (coordDeriv f 1) scale n s) := by ring
    _ = Complex.I ^ 2 * (n : ℂ) ^ 2 * coeff f scale n s := by rw [h1]; ring
    _ = _ := by rw [Complex.I_sq]; ring

open ProductCollarFullH2Parseval

/-- The actual Haar-L² class of the geometric scalar slice. -/
def circleLp {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) : CircleL2 :=
  (circleSlice_memLp hf hs hscale s).toLp (circleSlice f scale s)

theorem circleLp_coe_ae {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) :
    (circleLp hf hs hscale s : AddCircle (2 * Real.pi) → ℂ)
      =ᵐ[AddCircle.haarAddCircle] circleSlice f scale s :=
  (circleSlice_memLp hf hs hscale s).coeFn_toLp

theorem circleLp_fourierCoeff {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) (n : ℤ) :
    fourierCoeff (circleLp hf hs hscale s) n = coeff f scale n s :=
  congrFun (fourierCoeff_congr_ae (circleLp_coe_ae hf hs hscale s)) n

private theorem fourierCoeff_smul_Lp (a : ℂ) (v : CircleL2) (n : ℤ) :
    fourierCoeff (a • v) n = a * fourierCoeff v n := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_smul a v)]
  exact fourierCoeff.const_smul _ a n

/-- Every slot is the L² class of the corresponding actual coordinate
derivative, with only the required tangential scale factors. -/
def actualJet {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) : ActualCircleH2Jet where
  value := circleLp hf hs hscale s
  tangential := (scale : ℂ) • circleLp (coordDeriv_contDiff hf 1)
    ((coordDeriv_support_subset f 1).trans hs) hscale s
  tangential₂ := (scale : ℂ) ^ 2 • circleLp (coordDeriv_contDiff (coordDeriv_contDiff hf 1) 1)
    ((coordDeriv_support_subset (coordDeriv f 1) 1).trans
      ((coordDeriv_support_subset f 1).trans hs)) hscale s
  normal := circleLp (coordDeriv_contDiff hf 0)
    ((coordDeriv_support_subset f 0).trans hs) hscale s
  mixed := (scale : ℂ) • circleLp (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 1)
    ((coordDeriv_support_subset (coordDeriv f 0) 1).trans
      ((coordDeriv_support_subset f 0).trans hs)) hscale s
  normal₂ := circleLp (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 0)
    ((coordDeriv_support_subset (coordDeriv f 0) 0).trans
      ((coordDeriv_support_subset f 0).trans hs)) hscale s

/-- Parseval's six reading identities are proved for the actual scalar jet. -/
theorem actualJet_fourierReadings {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) :
    (actualJet hf hs hscale s).FourierReadings (fun n ↦ coeff f scale n s)
      (fun n ↦ coeff (coordDeriv f 0) scale n s)
      (fun n ↦ coeff (coordDeriv (coordDeriv f 0) 0) scale n s) := by
  constructor
  · exact circleLp_fourierCoeff hf hs hscale s
  · intro n
    change fourierCoeff ((scale : ℂ) • (_ : CircleL2)) n = _
    rw [fourierCoeff_smul_Lp, circleLp_fourierCoeff]
    exact coeff_tangential hf hs hscale s n
  · intro n
    change fourierCoeff ((scale : ℂ) ^ 2 • (_ : CircleL2)) n = _
    rw [fourierCoeff_smul_Lp, circleLp_fourierCoeff]
    exact coeff_tangential_second hf hs hscale s n
  · exact circleLp_fourierCoeff (coordDeriv_contDiff hf 0)
      ((coordDeriv_support_subset f 0).trans hs) hscale s
  · intro n
    change fourierCoeff ((scale : ℂ) • (_ : CircleL2)) n = _
    rw [fourierCoeff_smul_Lp, circleLp_fourierCoeff]
    exact coeff_tangential (coordDeriv_contDiff hf 0)
      ((coordDeriv_support_subset f 0).trans hs) hscale s n
  · exact circleLp_fourierCoeff (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 0)
      ((coordDeriv_support_subset (coordDeriv f 0) 0).trans
        ((coordDeriv_support_subset f 0).trans hs)) hscale s

/-- The full Fourier energy now equals the energy of six actual slices,
including the genuine second normal derivative. -/
theorem actualJet_parseval {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) :
    fullFourierSliceEnergy (fun n ↦ coeff f scale n s)
      (fun n ↦ coeff (coordDeriv f 0) scale n s)
      (fun n ↦ coeff (coordDeriv (coordDeriv f 0) 0) scale n s) =
      fullPhysicalSliceEnergy (actualJet hf hs hscale s) :=
  fullFourierSliceEnergy_eq_fullPhysicalSliceEnergy _ (actualJet_fourierReadings hf hs hscale s)

/-- Every frequency-side summability obligation follows from the actual
six L² slices; no summability premise is accepted. -/
theorem actualJet_sliceH2Summable {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) :
    SliceH2Summable (fun n ↦ coeff f scale n s)
      (fun n ↦ coeff (coordDeriv f 0) scale n s)
      (fun n ↦ coeff (coordDeriv (coordDeriv f 0) 0) scale n s) :=
  (actualJet_fourierReadings hf hs hscale s).sliceH2Summable

def sliceL2Energy (f : CoordinatePlane → ℝ) (scale s : ℝ) : ℝ :=
  ∫ θ, ‖circleSlice f scale s θ‖ ^ 2 ∂AddCircle.haarAddCircle

private theorem integral_sq_circleLp {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) :
    (∫ θ, ‖circleLp hf hs hscale s θ‖ ^ 2 ∂AddCircle.haarAddCircle) =
      sliceL2Energy f scale s := by
  apply integral_congr_ae
  filter_upwards [circleLp_coe_ae hf hs hscale s] with θ hθ
  rw [hθ]

private theorem integral_sq_smul_Lp (a : ℂ) (v : CircleL2) :
    (∫ θ, ‖(a • v) θ‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ‖a‖ ^ 2 * ∫ θ, ‖v θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a v] with θ hθ
  simp only [hθ, Pi.smul_apply, norm_smul, mul_pow]

/-- Exact energy of the actual coordinate jet, with all tangential
rescaling factors visible for the subsequent chart-measure comparison. -/
theorem actualJet_energy_eq {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) :
    fullPhysicalSliceEnergy (actualJet hf hs hscale s) =
      sliceL2Energy f scale s +
      2 * scale ^ 2 * sliceL2Energy (coordDeriv f 1) scale s +
      scale ^ 4 * sliceL2Energy (coordDeriv (coordDeriv f 1) 1) scale s +
      sliceL2Energy (coordDeriv f 0) scale s +
      scale ^ 2 * sliceL2Energy (coordDeriv (coordDeriv f 0) 1) scale s +
      sliceL2Energy (coordDeriv (coordDeriv f 0) 0) scale s := by
  simp only [fullPhysicalSliceEnergy, actualJet, integral_sq_smul_Lp,
    integral_sq_circleLp, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  simp only [sq_abs]
  ring

/-- The actual mode-density series has its intended finite sum. -/
theorem tsum_modeDensity_eq_actual_energy {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (s : ℝ) :
    (∑' n : ℤ, sliceModeDensity (fun n ↦ coeff f scale n s)
      (fun n ↦ coeff (coordDeriv f 0) scale n s)
      (fun n ↦ coeff (coordDeriv (coordDeriv f 0) 0) scale n s) n) =
      fullPhysicalSliceEnergy (actualJet hf hs hscale s) := by
  rw [tsum_sliceModeDensity_eq_fullFourierSliceEnergy _ _ _
    (actualJet_sliceH2Summable hf hs hscale s), actualJet_parseval hf hs hscale s]

/-- A finite-width collar jet built from the scalar, with every reading derived. -/
def collarJet {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    {R scale a : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
    (hscale : R < scale * Real.pi) (ha : 0 < a) : ActualProductCollarH2Jet where
  width := a
  width_pos := ha
  slice := actualJet hf hs hscale
  coeff := coeff f scale
  normalCoeff := coeff (coordDeriv f 0) scale
  normal₂Coeff := coeff (coordDeriv (coordDeriv f 0) 0) scale
  readings := actualJet_fourierReadings hf hs hscale

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.coordDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordDeriv

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.coordDeriv_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordDeriv_contDiff

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.coordDeriv_support_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordDeriv_support_subset

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.circleSlice_joint_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleSlice_joint_continuous

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.slice_normal_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slice_normal_hasDerivAt

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.circleSlice_normal_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleSlice_normal_hasDerivAt

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coeff

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.coeff_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coeff_hasDerivAt

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.deriv_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deriv_coeff

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.coeff_contDiff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coeff_contDiff_one

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.deriv_deriv_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deriv_deriv_coeff

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.coeff_contDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coeff_contDiff_two

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.coeff_tangential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coeff_tangential

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.coeff_tangential_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coeff_tangential_second

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.circleLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleLp

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.circleLp_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleLp_coe_ae

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.circleLp_fourierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleLp_fourierCoeff

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.actualJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualJet

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.actualJet_fourierReadings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualJet_fourierReadings

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.actualJet_parseval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualJet_parseval

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.actualJet_sliceH2Summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualJet_sliceH2Summable

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.sliceL2Energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sliceL2Energy

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.actualJet_energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualJet_energy_eq

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.tsum_modeDensity_eq_actual_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tsum_modeDensity_eq_actual_energy

/-- info: 'SteklovLean.SmoothBoundaryFourierJet.collarJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms collarJet

end SteklovLean.SmoothBoundaryFourierJet
