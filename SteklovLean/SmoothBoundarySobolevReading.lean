module

public import SteklovLean.HalfSpaceGraphCauchy
public import SteklovLean.BoundaryFourierCompleteness

@[expose] public section

/-!
# Actual smooth boundary readings in the real coefficient Sobolev carrier

The coefficients are read from the original real scalar on the rescaled
boundary circle. Summability constructs their weighted L² class; reality,
the exact norm formula, and subtraction are proved from that reading.
The carrier here is local to a chart, not an identification of the physical
boundary with one circle.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ContDiff ComplexConjugate

namespace SteklovLean.SmoothBoundarySobolevReading

open HalfSpaceW22Extension SmoothBoundaryFourierReading SmoothBoundaryFourierJet
open BoundaryCircle

theorem circleSlice_sub (f g : CoordinatePlane → ℝ) (scale t : ℝ) :
    circleSlice (f - g) scale t = circleSlice f scale t - circleSlice g scale t := by
  funext θ
  simp only [circleSlice, AddCircle.liftIoc, comp_apply, domRestrict_apply, slice,
    Pi.sub_apply, Complex.ofReal_sub]

theorem coeff_conjugate (f : CoordinatePlane → ℝ) (scale t : ℝ) (n : ℤ) :
    coeff f scale (-n) t = conj (coeff f scale n t) := by
  exact CircleFourierL2.fourierCoeff_neg_eq_conj_of_real
    (AddCircle.liftIoc (2 * Real.pi) 0 (fun θ ↦ f (slicePoint scale t θ))) n

theorem coeff_sub {f g : CoordinatePlane → ℝ} {R scale : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : tsupport f ⊆ {x | |x 1| ≤ R}) (hgs : tsupport g ⊆ {x | |x 1| ≤ R})
    (hfit : R < scale * Real.pi) (n : ℤ) (t : ℝ) :
    coeff (f - g) scale n t = coeff f scale n t - coeff g scale n t := by
  have hfi := (circleSlice_memLp hf hfs hfit t).integrable (by norm_num)
  have hgi := (circleSlice_memLp hg hgs hfit t).integrable (by norm_num)
  simp only [coeff, circleSlice_sub, fourierCoeff, Pi.sub_apply, smul_sub]
  exact integral_sub (hfi.fourier_smul _) (hgi.fourier_smul _)

/-- The complex weighted class of the actual boundary coefficients. -/
def finiteReading (f : CoordinatePlane → ℝ) (scale s : ℝ)
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖coeff f scale n 0‖ ^ 2) :
    FiniteHs Unit s :=
  (finiteHs_memLp_of_summable s (fun p : Unit × ℤ ↦ coeff f scale p.2 0)
    ((Equiv.uniqueProd ℤ Unit).summable_iff.mpr hsum)).toLp
    (fun p : Unit × ℤ ↦ coeff f scale p.2 0)

theorem finiteReading_apply (f : CoordinatePlane → ℝ) (scale s : ℝ)
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖coeff f scale n 0‖ ^ 2)
    (p : Unit × ℤ) : finiteReading f scale s hsum p = coeff f scale p.2 0 := by
  exact finiteHs_ae_eq_pointwise_functions (MemLp.coeFn_toLp _) p

/-- The actual reading lies in the complete real conjugate-symmetric carrier. -/
def reading (f : CoordinatePlane → ℝ) (scale s : ℝ)
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖coeff f scale n 0‖ ^ 2) :
    ConjugateSymmetricFiniteHs Unit s :=
  ⟨finiteReading f scale s hsum, by
    intro p
    rw [finiteReading_apply, finiteReading_apply]
    exact coeff_conjugate f scale 0 p.2⟩

theorem reading_apply (f : CoordinatePlane → ℝ) (scale s : ℝ)
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖coeff f scale n 0‖ ^ 2)
    (p : Unit × ℤ) : (reading f scale s hsum).1 p = coeff f scale p.2 0 :=
  finiteReading_apply f scale s hsum p

theorem norm_reading_sq (f : CoordinatePlane → ℝ) (scale s : ℝ)
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖coeff f scale n 0‖ ^ 2) :
    ‖reading f scale s hsum‖ ^ 2 =
      ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖coeff f scale n 0‖ ^ 2 := by
  change ‖finiteReading f scale s hsum‖ ^ 2 = _
  rw [finiteHs_norm_sq_eq_tsum]
  simp_rw [finiteReading_apply]
  exact (Equiv.uniqueProd ℤ Unit).tsum_eq
    (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖coeff f scale n 0‖ ^ 2)

/-- The norm of a difference is the Fourier energy of the difference of
the original smooth functions, with no summability premise on that difference. -/
theorem norm_reading_sub_sq {f g : CoordinatePlane → ℝ} {R scale : ℝ} (s : ℝ)
    (hfsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖coeff f scale n 0‖ ^ 2)
    (hgsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖coeff g scale n 0‖ ^ 2)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : tsupport f ⊆ {x | |x 1| ≤ R}) (hgs : tsupport g ⊆ {x | |x 1| ≤ R})
    (hfit : R < scale * Real.pi) :
    ‖reading f scale s hfsum - reading g scale s hgsum‖ ^ 2 =
      ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖coeff (f - g) scale n 0‖ ^ 2 := by
  change ‖finiteReading f scale s hfsum - finiteReading g scale s hgsum‖ ^ 2 = _
  rw [finiteHs_norm_sq_eq_tsum]
  calc
    _ = ∑' p : Unit × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ s *
        ‖coeff (f - g) scale p.2 0‖ ^ 2 := by
      apply tsum_congr
      intro p
      rw [finiteHs_ae_eq_pointwise_functions (Lp.coeFn_sub _ _) p]
      simp only [Pi.sub_apply, finiteReading_apply, coeff_sub hf hg hfs hgs hfit]
    _ = _ := (Equiv.uniqueProd ℤ Unit).tsum_eq
      (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖coeff (f - g) scale n 0‖ ^ 2)

/-- Vanishing actual difference energies imply a Cauchy sequence in the
complete real Sobolev carrier. -/
theorem cauchySeq_reading {u : ℕ → CoordinatePlane → ℝ} {R scale s : ℝ}
    (hsum : ∀ k, Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖coeff (u k) scale n 0‖ ^ 2)
    (hu : ∀ k, ContDiff ℝ ∞ (u k))
    (hs : ∀ k, tsupport (u k) ⊆ {x | |x 1| ≤ R}) (hfit : R < scale * Real.pi)
    (he : Tendsto (fun p : ℕ × ℕ ↦ ∑' n : ℤ,
      (1 + (n : ℝ) ^ 2) ^ s * ‖coeff (u p.1 - u p.2) scale n 0‖ ^ 2)
      (atTop ×ˢ atTop) (𝓝 0)) :
    CauchySeq (fun k ↦ reading (u k) scale s (hsum k)) := by
  have hn : Tendsto (fun p : ℕ × ℕ ↦
      ‖reading (u p.1) scale s (hsum p.1) - reading (u p.2) scale s (hsum p.2)‖ ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [norm_reading_sub_sq _ _ _ (hu _) (hu _) (hs _) (hs _) hfit] using he
  have H := hn.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at H
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simpa only [dist_eq_norm, prod_atTop_atTop_eq] using H

/-- info: 'SteklovLean.SmoothBoundarySobolevReading.circleSlice_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleSlice_sub

/-- info: 'SteklovLean.SmoothBoundarySobolevReading.coeff_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coeff_conjugate

/-- info: 'SteklovLean.SmoothBoundarySobolevReading.coeff_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coeff_sub

/-- info: 'SteklovLean.SmoothBoundarySobolevReading.finiteReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteReading

/-- info: 'SteklovLean.SmoothBoundarySobolevReading.finiteReading_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteReading_apply

/-- info: 'SteklovLean.SmoothBoundarySobolevReading.reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reading

/-- info: 'SteklovLean.SmoothBoundarySobolevReading.reading_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reading_apply

/-- info: 'SteklovLean.SmoothBoundarySobolevReading.norm_reading_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_reading_sq

/-- info: 'SteklovLean.SmoothBoundarySobolevReading.norm_reading_sub_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_reading_sub_sq

/-- info: 'SteklovLean.SmoothBoundarySobolevReading.cauchySeq_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchySeq_reading

end SteklovLean.SmoothBoundarySobolevReading
