module

public import SteklovLean.FinitePoissonCompactWindowEnergy

@[expose] public section

/-!
# Classical compact energy of the physically scaled finite Poisson scalar

This module states the compact-window estimate directly for the literal classical derivatives,
so subsequent normal integration does not depend on a choice of pointwise representative of an
`L²` equivalence class.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal ContDiff

namespace SteklovLean.FinitePoissonClassicalCompactEnergy

open BoundaryInverseParameter BoundaryRealL2 ProductCollarFullH2Parseval
open HalfSpaceW22Extension
open PeriodicWindowEnergy ScaledPeriodicJetEnergy ScaledClassicalJet
open FullChartPlateauJetMultiplier FinitePoissonClassicalJet
open SmoothPeriodicPlaneJet SmoothPeriodicCircleJet
open FinitePoissonCircleJetIdentification ProductCollarFiniteCutoffPhysicalEnergy
open FiniteCircleSobolevSynthesis FullChartPhysicalSobolevSpace
open HalfSpaceSmoothGreenWitness
open ProductCollarFinitePoissonField

/-- The physical classical jet energy on one normal slice and one tangential set. -/
def compactClassicalScaledSliceEnergy (scale : ℝ) (K : Set ℝ)
    (f : CoordinatePlane → ℝ) (s : ℝ) : ℝ :=
  ∫ t in K, energy (classicalJet (f ∘ physicalAngleMap scale) (cle.symm (s, t)))

/-- For a smooth scalar, the compact tangential classical energy varies continuously with the
normal coordinate.  This supplies the measurability needed for the subsequent collar integral. -/
theorem compactClassicalScaledSliceEnergy_continuous
    {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f) (scale : ℝ)
    {K : Set ℝ} (hK : IsCompact K) :
    Continuous (compactClassicalScaledSliceEnergy scale K f) := by
  have hmap : ContDiff ℝ ∞ (physicalAngleMap scale) := by
    unfold physicalAngleMap
    exact cle.symm.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).prodMk
        (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).div_const scale).add contDiff_const))
  have hscaled : ContDiff ℝ ∞ (f ∘ physicalAngleMap scale) := hf.comp hmap
  have hj : Continuous (fun p : ℝ × ℝ ↦
      energy (classicalJet (f ∘ physicalAngleMap scale) (cle.symm p))) :=
    (continuous_energy_classicalJet (hscaled.of_le (by norm_num))).comp cle.symm.continuous
  exact continuous_parametric_integral_of_continuous hj hK

/-- Pointwise expansion of the physical affine-chain-rule energy into the literal unscaled
normal-angle derivative slices. -/
theorem energy_classicalJet_comp_physicalAngleMap_cle
    {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ 2 f) (scale s t : ℝ) :
    energy (classicalJet (f ∘ physicalAngleMap scale) (cle.symm (s, t))) =
      slice f s (t / scale + Real.pi) ^ 2 +
      slice (coordDeriv f 0) s (t / scale + Real.pi) ^ 2 +
      scale⁻¹ ^ 2 * slice (coordDeriv f 1) s (t / scale + Real.pi) ^ 2 +
      slice (coordDeriv (coordDeriv f 0) 0) s (t / scale + Real.pi) ^ 2 +
      scale⁻¹ ^ 2 * slice (coordDeriv (coordDeriv f 0) 1) s
        (t / scale + Real.pi) ^ 2 +
      scale⁻¹ ^ 2 * slice (coordDeriv (coordDeriv f 1) 0) s
        (t / scale + Real.pi) ^ 2 +
      scale⁻¹ ^ 4 * slice (coordDeriv (coordDeriv f 1) 1) s
        (t / scale + Real.pi) ^ 2 := by
  rw [classicalJet_comp_physicalAngleMap hf scale]
  rw [energy_rescaleJet]
  simp only [classicalJet, physicalAngleMap, cle_symm_apply_zero, cle_symm_apply_one]
  unfold slice coordDeriv
  simp only [div_eq_mul_inv]

/-- Exact fundamental-window integral of one literal periodic classical slice. -/
theorem integral_slice_sq_scaled_window_eq {f : CoordinatePlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : TangentiallyPeriodic f (2 * Real.pi))
    {scale : ℝ} (hscale : 0 < scale) (s : ℝ) :
    (∫ t in Icc (-(scale * Real.pi)) (scale * Real.pi),
      slice f s (t / scale + Real.pi) ^ 2) =
      (2 * Real.pi * scale) * sliceL2Energy f s := by
  calc
    (∫ t in Icc (-(scale * Real.pi)) (scale * Real.pi),
        slice f s (t / scale + Real.pi) ^ 2) =
        ∫ t in Icc (-scale * Real.pi) (scale * Real.pi),
          ‖circleSlice f s (angleParameter scale t)‖ ^ 2 := by
      rw [show -(scale * Real.pi) = -scale * Real.pi by ring]
      apply integral_congr_ae
      filter_upwards with t
      unfold angleParameter
      rw [circleSlice_coe hp]
      simp [complexSlice, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = (2 * Real.pi * scale) *
        ∫ θ, ‖circleSlice f s θ‖ ^ 2 ∂CircleMeasure :=
      integral_norm_sq_comp_angleParameter_window hscale (circleSlice f s)
        (circleSlice_continuous hf hp s).aestronglyMeasurable
    _ = (2 * Real.pi * scale) * sliceL2Energy f s := rfl

/-- One literal classical periodic slice, pulled back by the physical inverse-angle map, obeys
the same finite-window bound as its genuine circle descent. -/
theorem integral_slice_sq_scaled_le_n {f : CoordinatePlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : TangentiallyPeriodic f (2 * Real.pi))
    {scale : ℝ} (hscale : 0 < scale) (s : ℝ) {K : Set ℝ} (n : ℕ)
    (hsub : K ⊆ Icc (-(n * (scale * Real.pi))) (n * (scale * Real.pi))) :
    (∫ t in K, slice f s (t / scale + Real.pi) ^ 2) ≤
      n * ((2 * Real.pi * scale) * sliceL2Energy f s) := by
  let q : ℝ → ℝ := fun t ↦ slice f s (t / scale + Real.pi) ^ 2
  have hT : 0 < scale * Real.pi := mul_pos hscale Real.pi_pos
  have hper : Periodic q (2 * (scale * Real.pi)) := by
    intro t
    unfold q
    have he : (t + 2 * (scale * Real.pi)) / scale + Real.pi =
        (t / scale + Real.pi) + 2 * Real.pi := by
      field_simp
      ring
    rw [he, slice_periodic hp s]
  have hcont : Continuous q := by
    exact (((hf.comp (cle.symm.contDiff.comp
      (contDiff_const.prodMk
        ((contDiff_id.div_const scale).add contDiff_const)))).continuous).pow 2)
  have hint : IntervalIntegrable q volume (-(scale * Real.pi)) (scale * Real.pi) :=
    hcont.intervalIntegrable _ _
  have hwindow : (∫ t in Icc (-(scale * Real.pi)) (scale * Real.pi), q t) =
      (2 * Real.pi * scale) * sliceL2Energy f s := by
    exact integral_slice_sq_scaled_window_eq hf hp hscale s
  calc
    (∫ t in K, slice f s (t / scale + Real.pi) ^ 2) = ∫ t in K, q t := rfl
    _ ≤ n * ∫ t in Icc (-(scale * Real.pi)) (scale * Real.pi), q t :=
      setIntegral_le_n_periods q hT hper hint (fun _ ↦ sq_nonneg _) n hsub
    _ = n * ((2 * Real.pi * scale) * sliceL2Energy f s) := by rw [hwindow]

/-- The Bessel-normalized six-reading density used by the coefficient estimate. -/
def besselScaledDensity (scale : ℝ) (f : CoordinatePlane → ℝ) (s t : ℝ) : ℝ :=
  slice f s (t / scale + Real.pi) ^ 2 +
    2 * scale⁻¹ ^ 2 * slice (coordDeriv f 1) s (t / scale + Real.pi) ^ 2 +
    scale⁻¹ ^ 4 * slice (coordDeriv (coordDeriv f 1) 1) s
      (t / scale + Real.pi) ^ 2 +
    slice (coordDeriv f 0) s (t / scale + Real.pi) ^ 2 +
    scale⁻¹ ^ 2 * slice (coordDeriv (coordDeriv f 0) 1) s
      (t / scale + Real.pi) ^ 2 +
    slice (coordDeriv (coordDeriv f 0) 0) s (t / scale + Real.pi) ^ 2

/-- Its circle-side expression in terms of literal classical slice energies. -/
def literalScaledCircleEnergy (scale : ℝ) (f : CoordinatePlane → ℝ) (s : ℝ) : ℝ :=
  sliceL2Energy f s +
    2 * scale⁻¹ ^ 2 * sliceL2Energy (coordDeriv f 1) s +
    scale⁻¹ ^ 4 * sliceL2Energy (coordDeriv (coordDeriv f 1) 1) s +
    sliceL2Energy (coordDeriv f 0) s +
    scale⁻¹ ^ 2 * sliceL2Energy (coordDeriv (coordDeriv f 0) 1) s +
    sliceL2Energy (coordDeriv (coordDeriv f 0) 0) s

/-- Smooth mixed constant-coordinate derivatives commute. -/
theorem coordDeriv_zero_one_eq_one_zero {f : CoordinatePlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : CoordinatePlane) :
    coordDeriv (coordDeriv f 0) 1 x = coordDeriv (coordDeriv f 1) 0 x := by
  have hdreg : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := hdreg.differentiable one_ne_zero x
  unfold coordDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const
      (SteklovLean.HalfSpaceW22SeamClosure.coordinateAxis 0)),
    fderiv_clm_apply hd (differentiableAt_const
      (SteklovLean.HalfSpaceW22SeamClosure.coordinateAxis 1))]
  simpa using (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq
    (SteklovLean.HalfSpaceW22SeamClosure.coordinateAxis 1)
    (SteklovLean.HalfSpaceW22SeamClosure.coordinateAxis 0)

/-- The ordered seven-slot classical energy is controlled by twice the Bessel-normalized
six-reading density.  The factor two accounts honestly for the second ordered mixed derivative. -/
theorem energy_classicalJet_comp_physicalAngleMap_cle_le_bessel
    {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f) (scale s t : ℝ) :
    energy (classicalJet (f ∘ physicalAngleMap scale) (cle.symm (s, t))) ≤
      2 * besselScaledDensity scale f s t := by
  rw [energy_classicalJet_comp_physicalAngleMap_cle (hf.of_le (by norm_num))]
  have hmixed := coordDeriv_zero_one_eq_one_zero hf
    (cle.symm (s, t / scale + Real.pi))
  unfold besselScaledDensity slice at *
  rw [hmixed]
  have ht : 0 ≤ scale⁻¹ ^ 2 *
      coordDeriv f 1 (cle.symm (s, t / scale + Real.pi)) ^ 2 := by positivity
  have htt : 0 ≤ scale⁻¹ ^ 4 *
      coordDeriv (coordDeriv f 1) 1 (cle.symm (s, t / scale + Real.pi)) ^ 2 := by
    positivity
  nlinarith [sq_nonneg (slice f s (t / scale + Real.pi)),
    sq_nonneg (slice (coordDeriv f 0) s (t / scale + Real.pi)),
    sq_nonneg (slice (coordDeriv f 1) s (t / scale + Real.pi)),
    sq_nonneg (slice (coordDeriv (coordDeriv f 0) 0) s (t / scale + Real.pi)),
    sq_nonneg (slice (coordDeriv (coordDeriv f 0) 1) s (t / scale + Real.pi)),
    sq_nonneg (slice (coordDeriv (coordDeriv f 1) 1) s (t / scale + Real.pi)),
    sq_nonneg scale⁻¹, ht, htt]

/-- The literal Bessel-normalized circle energy is exactly the scaled energy of the genuine
circle `L²` jet. -/
theorem scaledCircleSliceEnergy_actualJet_eq_literal
    {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) (scale s : ℝ) :
    scaledCircleSliceEnergy scale (actualJet hf hp s) =
      literalScaledCircleEnergy scale f s := by
  have hsmooth (i : Fin 2) : ContDiff ℝ ∞ (coordDeriv f i) :=
    coordDeriv_contDiff hf i
  have hperiodic (i : Fin 2) : TangentiallyPeriodic (coordDeriv f i) (2 * Real.pi) :=
    coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp i
  have hsmooth₂ (i j : Fin 2) : ContDiff ℝ ∞ (coordDeriv (coordDeriv f i) j) :=
    coordDeriv_contDiff (hsmooth i) j
  have hperiodic₂ (i j : Fin 2) :
      TangentiallyPeriodic (coordDeriv (coordDeriv f i) j) (2 * Real.pi) :=
    secondCoordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp i j
  simp only [scaledCircleSliceEnergy, actualJet, literalScaledCircleEnergy]
  rw [integral_sq_circleLp hf hp s,
    integral_sq_circleLp (hsmooth 1) (hperiodic 1) s,
    integral_sq_circleLp (hsmooth₂ 1 1) (hperiodic₂ 1 1) s,
    integral_sq_circleLp (hsmooth 0) (hperiodic 0) s,
    integral_sq_circleLp (hsmooth₂ 0 1) (hperiodic₂ 0 1) s,
    integral_sq_circleLp (hsmooth₂ 0 0) (hperiodic₂ 0 0) s]

/-- The Bessel density over one physical fundamental window is exactly the normalized scaled
circle energy, including the physical Jacobian. -/
theorem integral_besselScaledDensity_window_eq
    {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) {scale : ℝ}
    (hscale : 0 < scale) (s : ℝ) :
    (∫ t in Icc (-(scale * Real.pi)) (scale * Real.pi),
      besselScaledDensity scale f s t) =
      (2 * Real.pi * scale) * literalScaledCircleEnergy scale f s := by
  let W := Icc (-(scale * Real.pi)) (scale * Real.pi)
  have hsmooth (i : Fin 2) : ContDiff ℝ ∞ (coordDeriv f i) :=
    coordDeriv_contDiff hf i
  have hperiodic (i : Fin 2) : TangentiallyPeriodic (coordDeriv f i) (2 * Real.pi) :=
    coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp i
  have hsmooth₂ (i j : Fin 2) : ContDiff ℝ ∞ (coordDeriv (coordDeriv f i) j) :=
    coordDeriv_contDiff (hsmooth i) j
  have hperiodic₂ (i j : Fin 2) :
      TangentiallyPeriodic (coordDeriv (coordDeriv f i) j) (2 * Real.pi) :=
    secondCoordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp i j
  have hint {q : CoordinatePlane → ℝ} (hq : ContDiff ℝ ∞ q) :
      IntegrableOn (fun t ↦ slice q s (t / scale + Real.pi) ^ 2) W := by
    have hc : Continuous (fun t ↦ slice q s (t / scale + Real.pi) ^ 2) :=
      ((hq.comp (cle.symm.contDiff.comp
        (contDiff_const.prodMk
          ((contDiff_id.div_const scale).add contDiff_const)))).continuous).pow 2
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have h0 := hint hf
  have ht := (hint (hsmooth 1)).const_mul (2 * scale⁻¹ ^ 2)
  have htt := (hint (hsmooth₂ 1 1)).const_mul (scale⁻¹ ^ 4)
  have hn := hint (hsmooth 0)
  have hm := (hint (hsmooth₂ 0 1)).const_mul (scale⁻¹ ^ 2)
  have hnn := hint (hsmooth₂ 0 0)
  change (∫ t in W, besselScaledDensity scale f s t) = _
  unfold besselScaledDensity
  have e01 := MeasureTheory.integral_add (μ := volume.restrict W) h0 ht
  have e012 := MeasureTheory.integral_add (μ := volume.restrict W) (h0.add ht) htt
  have e012n := MeasureTheory.integral_add (μ := volume.restrict W)
    ((h0.add ht).add htt) hn
  have e012nm := MeasureTheory.integral_add (μ := volume.restrict W)
    (((h0.add ht).add htt).add hn) hm
  have e012nmn := MeasureTheory.integral_add (μ := volume.restrict W)
    ((((h0.add ht).add htt).add hn).add hm) hnn
  simp only [Pi.add_apply] at e01 e012 e012n e012nm e012nmn ⊢
  rw [e012nmn, e012nm, e012n, e012, e01]
  simp only [MeasureTheory.integral_const_mul]
  rw [integral_slice_sq_scaled_window_eq hf hp hscale s,
    integral_slice_sq_scaled_window_eq (hsmooth 1) (hperiodic 1) hscale s,
    integral_slice_sq_scaled_window_eq (hsmooth₂ 1 1) (hperiodic₂ 1 1) hscale s,
    integral_slice_sq_scaled_window_eq (hsmooth 0) (hperiodic 0) hscale s,
    integral_slice_sq_scaled_window_eq (hsmooth₂ 0 1) (hperiodic₂ 0 1) hscale s,
    integral_slice_sq_scaled_window_eq (hsmooth₂ 0 0) (hperiodic₂ 0 0) hscale s]
  unfold literalScaledCircleEnergy
  ring

/-- The full ordered classical jet on a compact physical tangential range is controlled by twice
the Bessel-normalized circle energy.  All representative and mixed-derivative issues are resolved
inside the theorem. -/
theorem compactClassicalScaledSliceEnergy_le
    {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) {scale : ℝ}
    (hscale : 0 < scale) (s : ℝ) {K : Set ℝ} (hK : IsCompact K) (n : ℕ)
    (hsub : K ⊆ Icc (-(n * (scale * Real.pi))) (n * (scale * Real.pi))) :
    compactClassicalScaledSliceEnergy scale K f s ≤
      2 * (n * ((2 * Real.pi * scale) *
        scaledCircleSliceEnergy scale (actualJet hf hp s))) := by
  have hmap : ContDiff ℝ ∞ (physicalAngleMap scale) := by
    unfold physicalAngleMap
    exact cle.symm.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).prodMk
        (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).div_const scale).add contDiff_const))
  have hscaled : ContDiff ℝ ∞ (f ∘ physicalAngleMap scale) := hf.comp hmap
  have hclassCont : Continuous (fun t ↦
      energy (classicalJet (f ∘ physicalAngleMap scale) (cle.symm (s, t)))) :=
    (continuous_energy_classicalJet (hscaled.of_le (by norm_num))).comp
      (cle.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hsmooth (i : Fin 2) : ContDiff ℝ ∞ (coordDeriv f i) :=
    coordDeriv_contDiff hf i
  have hperiodic (i : Fin 2) : TangentiallyPeriodic (coordDeriv f i) (2 * Real.pi) :=
    coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp i
  have hsmooth₂ (i j : Fin 2) : ContDiff ℝ ∞ (coordDeriv (coordDeriv f i) j) :=
    coordDeriv_contDiff (hsmooth i) j
  have hperiodic₂ (i j : Fin 2) :
      TangentiallyPeriodic (coordDeriv (coordDeriv f i) j) (2 * Real.pi) :=
    secondCoordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp i j
  have hsper {q : CoordinatePlane → ℝ} (hq : TangentiallyPeriodic q (2 * Real.pi)) :
      Periodic (fun t ↦ slice q s (t / scale + Real.pi) ^ 2)
        (2 * (scale * Real.pi)) := by
    intro t
    have he : (t + 2 * (scale * Real.pi)) / scale + Real.pi =
        (t / scale + Real.pi) + 2 * Real.pi := by
      field_simp
      ring
    change slice q s ((t + 2 * (scale * Real.pi)) / scale + Real.pi) ^ 2 = _
    rw [he, slice_periodic hq s]
  have hbper : Periodic (besselScaledDensity scale f s) (2 * (scale * Real.pi)) := by
    have ht : Periodic (fun t ↦ 2 * scale⁻¹ ^ 2 *
        slice (coordDeriv f 1) s (t / scale + Real.pi) ^ 2)
        (2 * (scale * Real.pi)) := by
      change Periodic ((2 * scale⁻¹ ^ 2) •
        (fun t ↦ slice (coordDeriv f 1) s (t / scale + Real.pi) ^ 2)) _
      exact (hsper (hperiodic 1)).smul (2 * scale⁻¹ ^ 2)
    have htt : Periodic (fun t ↦ scale⁻¹ ^ 4 *
        slice (coordDeriv (coordDeriv f 1) 1) s (t / scale + Real.pi) ^ 2)
        (2 * (scale * Real.pi)) := by
      change Periodic ((scale⁻¹ ^ 4) •
        (fun t ↦ slice (coordDeriv (coordDeriv f 1) 1) s
          (t / scale + Real.pi) ^ 2)) _
      exact (hsper (hperiodic₂ 1 1)).smul (scale⁻¹ ^ 4)
    have hm : Periodic (fun t ↦ scale⁻¹ ^ 2 *
        slice (coordDeriv (coordDeriv f 0) 1) s (t / scale + Real.pi) ^ 2)
        (2 * (scale * Real.pi)) := by
      change Periodic ((scale⁻¹ ^ 2) •
        (fun t ↦ slice (coordDeriv (coordDeriv f 0) 1) s
          (t / scale + Real.pi) ^ 2)) _
      exact (hsper (hperiodic₂ 0 1)).smul (scale⁻¹ ^ 2)
    unfold besselScaledDensity
    exact (((((hsper hp).add ht).add htt).add (hsper (hperiodic 0))).add hm).add
      (hsper (hperiodic₂ 0 0))
  have hscont {q : CoordinatePlane → ℝ} (hq : ContDiff ℝ ∞ q) :
      Continuous (fun t ↦ slice q s (t / scale + Real.pi) ^ 2) :=
    ((hq.comp (cle.symm.contDiff.comp
      (contDiff_const.prodMk
        ((contDiff_id.div_const scale).add contDiff_const)))).continuous).pow 2
  have hbcont : Continuous (besselScaledDensity scale f s) := by
    unfold besselScaledDensity
    exact (((((hscont hf).add (continuous_const.mul (hscont (hsmooth 1)))).add
      (continuous_const.mul (hscont (hsmooth₂ 1 1)))).add (hscont (hsmooth 0))).add
      (continuous_const.mul (hscont (hsmooth₂ 0 1)))).add (hscont (hsmooth₂ 0 0))
  have hclassInt : IntegrableOn (fun t ↦
      energy (classicalJet (f ∘ physicalAngleMap scale) (cle.symm (s, t)))) K :=
    hclassCont.continuousOn.integrableOn_compact hK
  have hbInt : IntegrableOn (besselScaledDensity scale f s) K :=
    hbcont.continuousOn.integrableOn_compact hK
  have hb2Int : IntegrableOn (fun t ↦ 2 * besselScaledDensity scale f s t) K :=
    hbInt.const_mul 2
  have hmono : compactClassicalScaledSliceEnergy scale K f s ≤
      2 * ∫ t in K, besselScaledDensity scale f s t := by
    unfold compactClassicalScaledSliceEnergy
    calc
      _ ≤ ∫ t in K, 2 * besselScaledDensity scale f s t :=
        setIntegral_mono_on hclassInt hb2Int hK.measurableSet
          (fun t ht ↦ energy_classicalJet_comp_physicalAngleMap_cle_le_bessel hf scale s t)
      _ = 2 * ∫ t in K, besselScaledDensity scale f s t := by
        rw [MeasureTheory.integral_const_mul]
  have hT : 0 < scale * Real.pi := mul_pos hscale Real.pi_pos
  have hbWindowInt : IntervalIntegrable (besselScaledDensity scale f s) volume
      (-(scale * Real.pi)) (scale * Real.pi) := hbcont.intervalIntegrable _ _
  have hbnonneg : ∀ t, 0 ≤ besselScaledDensity scale f s t := by
    intro t
    unfold besselScaledDensity
    positivity
  have hbset := setIntegral_le_n_periods (besselScaledDensity scale f s) hT hbper
    hbWindowInt hbnonneg n hsub
  rw [integral_besselScaledDensity_window_eq hf hp hscale s] at hbset
  calc
    compactClassicalScaledSliceEnergy scale K f s ≤
        2 * ∫ t in K, besselScaledDensity scale f s t := hmono
    _ ≤ 2 * (n * ((2 * Real.pi * scale) * literalScaledCircleEnergy scale f s)) :=
      mul_le_mul_of_nonneg_left hbset (by norm_num)
    _ = 2 * (n * ((2 * Real.pi * scale) *
        scaledCircleSliceEnergy scale (actualJet hf hp s))) := by
      rw [scaledCircleSliceEnergy_actualJet_eq_literal hf hp]

/-- A single compact-window count controls the literal ordered classical jet of every finite
Poisson truncation on every normal slice. -/
theorem exists_uniform_compactClassicalFinitePoissonSliceEnergy_le
    {r : ℕ} {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale)
    (g : Data r (3 / 2)) (i : Fin r) {K : Set ℝ} (hK : IsCompact K) :
    ∃ n : ℕ, 0 < n ∧ ∀ (N : ℕ) (s : ℝ),
      compactClassicalScaledSliceEnergy scale K
        (unscaledFinitePoisson ha g N i) s ≤
      2 * (n * ((2 * Real.pi * scale) *
        ((1 + scale⁻¹ ^ 2 + scale⁻¹ ^ 4) *
          fullPhysicalSliceEnergy
            ((finiteCutoffPoissonJet ha (g i) () N).slice s)))) := by
  obtain ⟨n, hn, hsub⟩ := exists_nat_window_cover hK (mul_pos hscale Real.pi_pos)
  refine ⟨n, hn, fun N s ↦ ?_⟩
  let f := unscaledFinitePoisson ha g N i
  let hf := unscaledFinitePoisson_smooth ha g N i
  let hp := unscaledFinitePoisson_tangentiallyPeriodic ha g N i
  have hclass := compactClassicalScaledSliceEnergy_le hf hp hscale s hK n hsub
  refine hclass.trans ?_
  have hcircle := scaledCircleSliceEnergy_le scale (actualJet hf hp s)
  have hfactor : 0 ≤ 2 * (n * (2 * Real.pi * scale)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcircle hfactor
  have henergy : fullPhysicalSliceEnergy (actualJet hf hp s) =
      fullPhysicalSliceEnergy ((finiteCutoffPoissonJet ha (g i) () N).slice s) :=
    congrArg fullPhysicalSliceEnergy (actualJet_eq_finiteCutoffPoissonJet ha g N i s)
  rw [henergy] at hmul
  simpa only [Nat.cast_ofNat, mul_assoc] using hmul

/-- The synthesized six-slot energy of a finite Poisson truncation is continuous in the normal
coordinate.  The proof uses its finite Fourier support, so no continuity of chosen `L²`
representatives is assumed. -/
theorem finiteCutoffPoissonJet_physicalEnergy_continuous
    {a : ℝ} (ha : 0 < a)
    (f : BoundaryCircle.ActualBoundarySobolevScale.B32 Unit) (N : ℕ) :
    Continuous (fun s ↦
      fullPhysicalSliceEnergy ((finiteCutoffPoissonJet ha f () N).slice s)) := by
  let P := finiteCutoffPoissonJet ha f () N
  have hc (m : ℤ) : Continuous (P.coeff m) :=
    (finiteCutoffPoissonCoeff_contDiff_two ha f () N m).continuous
  have hcn (m : ℤ) : Continuous (P.normalCoeff m) :=
    (finiteCutoffPoissonCoeff_contDiff_two ha f () N m).continuous_deriv (by norm_num)
  have hcn₂ (m : ℤ) : Continuous (P.normal₂Coeff m) := by
    change Continuous (deriv (deriv (finiteCutoffPoissonCoeff ha f () N m)))
    simpa [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ] using
      (finiteCutoffPoissonCoeff_contDiff_two ha f () N m).continuous_iteratedDeriv 2
        (by norm_num)
  have hsum : Continuous (fun s ↦ ∑ m ∈ frequencyWindow N, P.modeDensity m s) := by
    apply continuous_finsetSum
    intro m hm
    exact P.continuous_modeDensity m (hc m) (hcn m) (hcn₂ m)
  convert hsum using 1
  funext s
  rw [← tsum_eq_sum (L := SummationFilter.unconditional ℤ)
      (s := frequencyWindow N) (f := fun m ↦ P.modeDensity m s)]
  · calc
      fullPhysicalSliceEnergy ((finiteCutoffPoissonJet ha f () N).slice s) =
          fullFourierSliceEnergy (fun m ↦ P.coeff m s)
            (fun m ↦ P.normalCoeff m s) (fun m ↦ P.normal₂Coeff m s) := by
        exact (fullFourierSliceEnergy_eq_fullPhysicalSliceEnergy
          (P.slice s) (P.readings s)).symm
      _ = ∑' m : ℤ, P.modeDensity m s := by
        exact (tsum_sliceModeDensity_eq_fullFourierSliceEnergy _ _ _
          (finiteCutoffPoissonCoeff_sliceH2Summable ha f () N s)).symm
  · intro m hm
    change sliceModeDensity
      (fun k ↦ finiteCutoffPoissonCoeff ha f () N k s)
      (fun k ↦ deriv (finiteCutoffPoissonCoeff ha f () N k) s)
      (fun k ↦ deriv (deriv (finiteCutoffPoissonCoeff ha f () N k)) s) m = 0
    simp [sliceModeDensity, finiteCutoffPoissonCoeff, hm]

/-- The slice estimate integrates over the complete normal collar.  The same window count works
for every Fourier cutoff, and both sides are honest interval integrals of continuous functions. -/
theorem exists_uniform_integral_compactClassicalFinitePoissonEnergy_le
    {r : ℕ} {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale)
    (g : Data r (3 / 2)) (i : Fin r) {K : Set ℝ} (hK : IsCompact K) :
    ∃ n : ℕ, 0 < n ∧ ∀ N : ℕ,
      (∫ s in (0 : ℝ)..a, compactClassicalScaledSliceEnergy scale K
        (unscaledFinitePoisson ha g N i) s) ≤
      2 * (n * ((2 * Real.pi * scale) *
        (1 + scale⁻¹ ^ 2 + scale⁻¹ ^ 4))) *
        ∫ s in (0 : ℝ)..a,
          fullPhysicalSliceEnergy ((finiteCutoffPoissonJet ha (g i) () N).slice s) := by
  obtain ⟨n, hn, hslice⟩ :=
    exists_uniform_compactClassicalFinitePoissonSliceEnergy_le ha hscale g i hK
  refine ⟨n, hn, fun N ↦ ?_⟩
  let f := unscaledFinitePoisson ha g N i
  have hleft : IntervalIntegrable (compactClassicalScaledSliceEnergy scale K f)
      volume 0 a :=
    (compactClassicalScaledSliceEnergy_continuous
      (unscaledFinitePoisson_smooth ha g N i) scale hK).intervalIntegrable _ _
  have hright : IntervalIntegrable (fun s ↦
      2 * (n * ((2 * Real.pi * scale) *
        (1 + scale⁻¹ ^ 2 + scale⁻¹ ^ 4))) *
        fullPhysicalSliceEnergy ((finiteCutoffPoissonJet ha (g i) () N).slice s))
      volume 0 a :=
    ((finiteCutoffPoissonJet_physicalEnergy_continuous ha (g i) N).const_mul _).intervalIntegrable
      _ _
  calc
    (∫ s in (0 : ℝ)..a, compactClassicalScaledSliceEnergy scale K f s) ≤
        ∫ s in (0 : ℝ)..a,
          2 * (n * ((2 * Real.pi * scale) *
            (1 + scale⁻¹ ^ 2 + scale⁻¹ ^ 4))) *
            fullPhysicalSliceEnergy
              ((finiteCutoffPoissonJet ha (g i) () N).slice s) := by
      apply intervalIntegral.integral_mono_on ha.le hleft hright
      intro s hs
      simpa only [mul_assoc] using hslice N s
    _ = 2 * (n * ((2 * Real.pi * scale) *
          (1 + scale⁻¹ ^ 2 + scale⁻¹ ^ 4))) *
        ∫ s in (0 : ℝ)..a,
          fullPhysicalSliceEnergy
            ((finiteCutoffPoissonJet ha (g i) () N).slice s) := by
      rw [intervalIntegral.integral_const_mul]

/-- Consequently the literal ordered classical two-jet has a uniform compact-collar `W²,²`
energy bound depending only on the collar geometry and the boundary datum norm. -/
theorem exists_integral_compactClassicalFinitePoissonEnergy_le_boundaryNorm
    {r : ℕ} {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (g : Data r (3 / 2)) (i : Fin r) (N : ℕ),
      (∫ s in (0 : ℝ)..a, compactClassicalScaledSliceEnergy scale K
        (unscaledFinitePoisson ha g N i) s) ≤ D * ‖g i‖ ^ 2 := by
  obtain ⟨n, hn, hwindow⟩ := exists_nat_window_cover hK (mul_pos hscale Real.pi_pos)
  obtain ⟨C, hC, henergy⟩ :=
    exists_integral_physicalEnergy_finiteCutoffPoissonJet_le_boundaryNorm
      (κ := Unit) ha
  let A : ℝ := 2 * (n * ((2 * Real.pi * scale) *
    (1 + scale⁻¹ ^ 2 + scale⁻¹ ^ 4)))
  refine ⟨A * (15 * C ^ 2), by dsimp [A]; positivity, fun g i N ↦ ?_⟩
  have hslice := compactClassicalScaledSliceEnergy_le
    (unscaledFinitePoisson_smooth ha g N i)
    (unscaledFinitePoisson_tangentiallyPeriodic ha g N i)
    hscale
  have huniform : ∀ s : ℝ,
      compactClassicalScaledSliceEnergy scale K
          (unscaledFinitePoisson ha g N i) s ≤
        A * fullPhysicalSliceEnergy
          ((finiteCutoffPoissonJet ha (g i) () N).slice s) := by
    intro s
    have h := hslice s hK n hwindow
    have hcircle := scaledCircleSliceEnergy_le scale
      (actualJet (unscaledFinitePoisson_smooth ha g N i)
        (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s)
    have hfactor : 0 ≤ 2 * (n * (2 * Real.pi * scale)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcircle hfactor
    rw [congrArg fullPhysicalSliceEnergy
      (actualJet_eq_finiteCutoffPoissonJet ha g N i s)] at hmul
    exact h.trans (by simpa [A, mul_assoc] using hmul)
  have hleft : IntervalIntegrable (compactClassicalScaledSliceEnergy scale K
      (unscaledFinitePoisson ha g N i)) volume 0 a :=
    (compactClassicalScaledSliceEnergy_continuous
      (unscaledFinitePoisson_smooth ha g N i) scale hK).intervalIntegrable 0 a
  have hright : IntervalIntegrable (fun s ↦ A * fullPhysicalSliceEnergy
      ((finiteCutoffPoissonJet ha (g i) () N).slice s)) volume 0 a :=
    ((finiteCutoffPoissonJet_physicalEnergy_continuous ha (g i) N).const_mul A).intervalIntegrable
      0 a
  calc
    (∫ s in (0 : ℝ)..a, compactClassicalScaledSliceEnergy scale K
        (unscaledFinitePoisson ha g N i) s) ≤
        ∫ s in (0 : ℝ)..a, A * fullPhysicalSliceEnergy
          ((finiteCutoffPoissonJet ha (g i) () N).slice s) :=
      intervalIntegral.integral_mono_on ha.le hleft hright (fun s _ ↦ huniform s)
    _ = A * ∫ s in (0 : ℝ)..a, fullPhysicalSliceEnergy
          ((finiteCutoffPoissonJet ha (g i) () N).slice s) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ A * (15 * C ^ 2 * ‖g i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (henergy (g i) () N) (by dsimp [A]; positivity)
    _ = A * (15 * C ^ 2) * ‖g i‖ ^ 2 := by ring

end SteklovLean.FinitePoissonClassicalCompactEnergy

section AxiomCheck

/-- info: 'SteklovLean.FinitePoissonClassicalCompactEnergy.energy_classicalJet_comp_physicalAngleMap_cle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalCompactEnergy.energy_classicalJet_comp_physicalAngleMap_cle

/-- info: 'SteklovLean.FinitePoissonClassicalCompactEnergy.integral_slice_sq_scaled_le_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalCompactEnergy.integral_slice_sq_scaled_le_n

/-- info: 'SteklovLean.FinitePoissonClassicalCompactEnergy.integral_slice_sq_scaled_window_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalCompactEnergy.integral_slice_sq_scaled_window_eq

/-- info: 'SteklovLean.FinitePoissonClassicalCompactEnergy.coordDeriv_zero_one_eq_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalCompactEnergy.coordDeriv_zero_one_eq_one_zero

/-- info: 'SteklovLean.FinitePoissonClassicalCompactEnergy.energy_classicalJet_comp_physicalAngleMap_cle_le_bessel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalCompactEnergy.energy_classicalJet_comp_physicalAngleMap_cle_le_bessel

/-- info: 'SteklovLean.FinitePoissonClassicalCompactEnergy.integral_besselScaledDensity_window_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalCompactEnergy.integral_besselScaledDensity_window_eq

/-- info: 'SteklovLean.FinitePoissonClassicalCompactEnergy.compactClassicalScaledSliceEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalCompactEnergy.compactClassicalScaledSliceEnergy_le

/-- info: 'SteklovLean.FinitePoissonClassicalCompactEnergy.exists_uniform_compactClassicalFinitePoissonSliceEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalCompactEnergy.exists_uniform_compactClassicalFinitePoissonSliceEnergy_le

/-- info: 'SteklovLean.FinitePoissonClassicalCompactEnergy.compactClassicalScaledSliceEnergy_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalCompactEnergy.compactClassicalScaledSliceEnergy_continuous

/-- info: 'SteklovLean.FinitePoissonClassicalCompactEnergy.finiteCutoffPoissonJet_physicalEnergy_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalCompactEnergy.finiteCutoffPoissonJet_physicalEnergy_continuous

/-- info: 'SteklovLean.FinitePoissonClassicalCompactEnergy.exists_uniform_integral_compactClassicalFinitePoissonEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalCompactEnergy.exists_uniform_integral_compactClassicalFinitePoissonEnergy_le

/-- info: 'SteklovLean.FinitePoissonClassicalCompactEnergy.exists_integral_compactClassicalFinitePoissonEnergy_le_boundaryNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalCompactEnergy.exists_integral_compactClassicalFinitePoissonEnergy_le_boundaryNorm

end AxiomCheck
