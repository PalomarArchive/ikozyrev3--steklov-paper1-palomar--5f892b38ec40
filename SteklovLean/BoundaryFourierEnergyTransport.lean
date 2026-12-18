module

public import SteklovLean.SmoothBoundaryFourierTrace

@[expose] public section

/-!
# Exact Haar and tangential affine transport of boundary Fourier energy

The angular Haar measure is normalized to mass one. Rescaling the tangential
coordinate therefore contributes the factor (2*pi*scale)^{-1}. Fubini and
nonnegativity bound the finite collar rectangle by the whole upper half-plane.
-/

noncomputable section

open MeasureTheory Set Function
open scoped Topology

namespace SteklovLean.BoundaryFourierEnergyTransport

open HalfSpaceW22Extension HalfSpaceSmoothGreenWitness SmoothBoundaryFourierReading
open SmoothBoundaryFourierJet CircleFourierL2

/-- Normalized Haar energy is the interval average of the actual real scalar. -/
theorem sliceL2Energy_eq_interval (f : CoordinatePlane → ℝ) (scale s : ℝ) :
    sliceL2Energy f scale s = (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (slicePoint scale s θ) ^ 2 := by
  have he : (fun θ : AddCircle (2 * Real.pi) ↦ ‖circleSlice f scale s θ‖ ^ 2) =
      AddCircle.liftIoc (2 * Real.pi) 0 (fun θ ↦ f (slicePoint scale s θ) ^ 2) := by
    funext θ
    simp only [circleSlice, slice, AddCircle.liftIoc, comp_apply, domRestrict_apply,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [sliceL2Energy, AddCircle.integral_haarAddCircle, he,
    AddCircle.integral_liftIoc_eq_intervalIntegral]
  simp only [zero_add, smul_eq_mul]

/-- The exact positive-scale Jacobian, with both interval endpoints explicit. -/
theorem sliceL2Energy_eq_rescaled_interval (f : CoordinatePlane → ℝ)
    {scale : ℝ} (hscale : 0 < scale) (s : ℝ) :
    sliceL2Energy f scale s = (2 * Real.pi * scale)⁻¹ *
      ∫ t in -(scale * Real.pi)..scale * Real.pi, f (cle.symm (s, t)) ^ 2 := by
  rw [sliceL2Energy_eq_interval]
  have hp : ∀ θ : ℝ, scale * (θ - Real.pi) = scale * θ + -(scale * Real.pi) := fun θ ↦ by ring
  simp_rw [slicePoint, hp]
  rw [intervalIntegral.integral_comp_mul_add (fun t ↦ f (cle.symm (s, t)) ^ 2)
    hscale.ne' (-(scale * Real.pi))]
  have hleft : scale * (0 : ℝ) + -(scale * Real.pi) = -(scale * Real.pi) := by ring
  have hright : scale * (2 * Real.pi) + -(scale * Real.pi) = scale * Real.pi := by ring
  rw [hleft, hright]
  simp only [smul_eq_mul, mul_inv_rev]
  ring

/-- An arbitrary L² scalar on the upper half-plane controls every finite
nonnegative-normal-coordinate rectangle. -/
theorem rectangle_sq_le_upper {f : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..a, ∫ t in -r..r, f (cle.symm (s, t)) ^ 2) ≤
      ∫ x in upperHalfPlane, f x ^ 2 := by
  let q : ℝ × ℝ → ℝ := fun p ↦ f (cle.symm p) ^ 2
  have hcomp : IntegrableOn (q ∘ cle) upperHalfPlane volume := by
    simpa only [q, comp_def, ContinuousLinearEquiv.symm_apply_apply, IntegrableOn]
      using hf.integrable_sq
  have hU : IntegrableOn q (Ici 0 ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
    have h := (measurePreserving_cle.integrableOn_image measurableEmbedding_cle).mpr hcomp
    simpa only [image_upperHalfPlane, Measure.volume_eq_prod] using h
  have hsub : Ioc (0 : ℝ) a ×ˢ Ioc (-r) r ⊆ Ici 0 ×ˢ (univ : Set ℝ) :=
    fun p hp ↦ ⟨hp.1.1.le, mem_univ p.2⟩
  have hrect := hU.mono_set hsub
  have he : (∫ s in (0 : ℝ)..a, ∫ t in -r..r, q (s, t)) =
      ∫ p in Ioc (0 : ℝ) a ×ˢ Ioc (-r) r, q p ∂volume.prod volume := by
    simp_rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    exact (setIntegral_prod q hrect).symm
  have hu : (∫ p in Ici 0 ×ˢ (univ : Set ℝ), q p ∂volume.prod volume) =
      ∫ x in upperHalfPlane, f x ^ 2 := by
    have h := measurePreserving_cle.setIntegral_image_emb measurableEmbedding_cle q upperHalfPlane
    simpa only [image_upperHalfPlane, Measure.volume_eq_prod, q,
      ContinuousLinearEquiv.symm_apply_apply] using h
  change (∫ s in (0 : ℝ)..a, ∫ t in -r..r, q (s, t)) ≤ _
  rw [he, ← hu]
  exact setIntegral_mono_set hU (.of_forall fun p ↦ sq_nonneg _)
    (.of_forall fun p hp ↦ hsub hp)

/-- If the upper-half-plane support is contained in a compact coordinate rectangle, that
rectangle contains the entire squared `L²` energy. -/
theorem upper_sq_eq_rectangle_of_support {f : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hs : tsupport f ∩ upperHalfPlane ⊆
      cle.symm '' (Icc (0 : ℝ) a ×ˢ Icc (-r) r)) :
    (∫ x in upperHalfPlane, f x ^ 2) =
      ∫ s in (0 : ℝ)..a, ∫ t in -r..r, f (cle.symm (s, t)) ^ 2 := by
  let q : ℝ × ℝ → ℝ := fun p ↦ f (cle.symm p) ^ 2
  let U : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ (univ : Set ℝ)
  let D : Set (ℝ × ℝ) := Icc (0 : ℝ) a ×ˢ Icc (-r) r
  have hcomp : IntegrableOn (q ∘ cle) upperHalfPlane volume := by
    simpa only [q, comp_def, ContinuousLinearEquiv.symm_apply_apply, IntegrableOn]
      using hf.integrable_sq
  have hU : IntegrableOn q U (volume.prod volume) := by
    have h := (measurePreserving_cle.integrableOn_image measurableEmbedding_cle).mpr hcomp
    simpa only [U, image_upperHalfPlane, Measure.volume_eq_prod] using h
  have hDU : D ⊆ U := by
    rintro p ⟨hp0, hp1⟩
    exact ⟨hp0.1, mem_univ p.2⟩
  have hzero : ∀ p ∈ U \ D, q p = 0 := by
    intro p hp
    by_contra hn
    have hfne : f (cle.symm p) ≠ 0 := by
      intro hz
      exact hn (by simp [q, hz])
    have hxU : cle.symm p ∈ upperHalfPlane := by
      change 0 ≤ (cle.symm p) 0
      simpa only [cle_symm_apply_zero, mem_Ici] using hp.1.1
    obtain ⟨z, hzD, hzx⟩ := hs ⟨subset_tsupport _ hfne, hxU⟩
    have hpD : p ∈ D := by
      have hzp : z = p := cle.symm.injective hzx
      simpa only [D, hzp] using hzD
    exact hp.2 hpD
  have hlocal : (∫ p in U, q p ∂volume.prod volume) =
      ∫ p in D, q p ∂volume.prod volume := by
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (μ := volume.prod volume) (f := q) (s := D) (t := U)
      (measurableSet_Ici.prod MeasurableSet.univ) hDU hzero
  have hu : (∫ p in U, q p ∂volume.prod volume) =
      ∫ x in upperHalfPlane, f x ^ 2 := by
    have h := measurePreserving_cle.setIntegral_image_emb measurableEmbedding_cle q upperHalfPlane
    simpa only [U, image_upperHalfPlane, Measure.volume_eq_prod, q,
      ContinuousLinearEquiv.symm_apply_apply] using h
  have hrect : (∫ p in D, q p ∂volume.prod volume) =
      ∫ s in (0 : ℝ)..a, ∫ t in -r..r, q (s, t) := by
    have hm : (volume.restrict (Icc (0 : ℝ) a)).prod
        (volume.restrict (Icc (-r) r)) = (volume.prod volume).restrict D := by
      rw [Measure.prod_restrict]
    have hD : Integrable q ((volume.prod volume).restrict D) := hU.mono_set hDU
    rw [← hm] at hD
    rw [← hm, integral_prod _ hD]
    simp only [intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      integral_Icc_eq_integral_Ioc]
  rw [← hu, hlocal, hrect]

/-- Norm form of reverse localization, ready for each value, first, or second jet reading. -/
theorem upper_eLpNorm_sq_eq_rectangle_of_support {f : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hs : tsupport f ∩ upperHalfPlane ⊆
      cle.symm '' (Icc (0 : ℝ) a ×ˢ Icc (-r) r)) :
    (eLpNorm f 2 (volume.restrict upperHalfPlane)).toReal ^ 2 =
      ∫ s in (0 : ℝ)..a, ∫ t in -r..r, f (cle.symm (s, t)) ^ 2 := by
  rw [HalfSpaceMollifierApprox.toReal_eLpNorm_sq hf,
    upper_sq_eq_rectangle_of_support hf ha hr hs]

/-- The finite collar energy is controlled by the genuine upper-half-plane
L² energy, with the exact normalized-Haar and tangential Jacobian factor. -/
theorem integral_sliceL2Energy_le_upper {f : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    {scale a : ℝ} (hscale : 0 < scale) (ha : 0 ≤ a) :
    (∫ s in (0 : ℝ)..a, sliceL2Energy f scale s) ≤
      (2 * Real.pi * scale)⁻¹ * ∫ x in upperHalfPlane, f x ^ 2 := by
  simp_rw [sliceL2Energy_eq_rescaled_interval f hscale]
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (rectangle_sq_le_upper hf ha (mul_nonneg hscale.le Real.pi_pos.le)) (by positivity)

/-- info: 'SteklovLean.BoundaryFourierEnergyTransport.sliceL2Energy_eq_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sliceL2Energy_eq_interval

/-- info: 'SteklovLean.BoundaryFourierEnergyTransport.sliceL2Energy_eq_rescaled_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sliceL2Energy_eq_rescaled_interval

/-- info: 'SteklovLean.BoundaryFourierEnergyTransport.rectangle_sq_le_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rectangle_sq_le_upper

/-- info: 'SteklovLean.BoundaryFourierEnergyTransport.upper_sq_eq_rectangle_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_sq_eq_rectangle_of_support

/-- info: 'SteklovLean.BoundaryFourierEnergyTransport.upper_eLpNorm_sq_eq_rectangle_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_eLpNorm_sq_eq_rectangle_of_support

/-- info: 'SteklovLean.BoundaryFourierEnergyTransport.integral_sliceL2Energy_le_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_sliceL2Energy_le_upper

end SteklovLean.BoundaryFourierEnergyTransport
