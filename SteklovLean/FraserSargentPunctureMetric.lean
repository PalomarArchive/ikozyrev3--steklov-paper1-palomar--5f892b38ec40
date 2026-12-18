module

public import SteklovLean.FraserSargentPunctureParametrization
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

/-! # The actual induced metric in the Fraser–Sargent puncture coordinate

Chain-rule transport from the literal cylinder position identifies the full
pullback Gram tensor on the puncture plane, for arbitrary tangent vectors.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.FraserSargentPunctureMetric
open FraserSargentParametrization FraserSargentPunctureParametrization HuberOssermanBridge

/-- The full cylinder differential is the actual time/angular combination. -/
theorem fderiv_position_apply (k l s : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ position k l s q.1 q.2) p v =
      v.1 • timeVector k l s p.1 p.2 + v.2 • angleVector k l s p.1 p.2 := by
  let f := fun q : ℝ × ℝ ↦ position k l s q.1 q.2
  have hf : DifferentiableAt ℝ f p := (position_contDiff k l s).contDiffAt.differentiableAt (by simp)
  have htime : fderiv ℝ f p (1,0) = timeVector k l s p.1 p.2 := by
    have hslice : HasDerivAt (fun t : ℝ ↦ (t,p.2)) (1,0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h := hf.hasFDerivAt.comp_hasDerivAt p.1 hslice
    exact h.deriv.symm.trans (hasDerivAt_position_time k l s p.1 p.2).deriv
  have hangle : fderiv ℝ f p (0,1) = angleVector k l s p.1 p.2 := by
    have hslice : HasDerivAt (fun θ : ℝ ↦ (p.1,θ)) (0,1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h := hf.hasFDerivAt.comp_hasDerivAt p.2 hslice
    exact h.deriv.symm.trans (hasDerivAt_position_angle k l s p.1 p.2).deriv
  have hv : v = v.1 • (1,0) + v.2 • (0,1) := by ext <;> simp
  change fderiv ℝ f p v = _
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, htime, hangle]

/-- Full cylinder tensor identity, with actual Frechet derivatives. -/
theorem inner_fderiv_position (k l s : ℝ) (p v w : ℝ × ℝ) :
    inner ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ position k l s q.1 q.2) p v)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ position k l s q.1 q.2) p w) =
      metricFactor k l s p.1 * (v.1*w.1 + v.2*w.2) := by
  rw [fderiv_position_apply, fderiv_position_apply]
  exact inner_tangentCombination k l s p.1 p.2 v w

/-- Every complex tangent vector has a preimage under the actual puncture
coordinate differential. Nonzero exponential multiplication is inverted. -/
theorem cylinderPunctureCoordUncurriedFDeriv_surjective (p : ℝ × ℝ) :
    Function.Surjective (cylinderPunctureCoordUncurriedFDeriv p) := by
  intro z
  refine ⟨Complex.equivRealProdCLM ((-cylinderPunctureCoord p.1 p.2)⁻¹*z), ?_⟩
  have hn : -cylinderPunctureCoord p.1 p.2 ≠ 0 :=
    neg_ne_zero.mpr (cylinderPunctureCoord_ne_zero p.1 p.2)
  change (-cylinderPunctureCoord p.1 p.2) *
    Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM
      ((-cylinderPunctureCoord p.1 p.2)⁻¹*z)) = z
  rw [ContinuousLinearEquiv.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- Literal chain-rule reading of the puncture-position derivative. -/
theorem fderiv_puncturePosition_cylinder (k l : ℕ) (s : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (puncturePosition k l s) (cylinderPunctureCoord p.1 p.2)
      (cylinderPunctureCoordUncurriedFDeriv p v) =
        fderiv ℝ (fun q : ℝ × ℝ ↦ position (k : ℝ) (l : ℝ) s q.1 q.2) p v := by
  have hf := (puncturePosition_contDiffAt k l s _
    (cylinderPunctureCoord_ne_zero p.1 p.2)).differentiableAt (by simp)
  have hcomp := hf.hasFDerivAt.comp p (hasFDerivAt_cylinderPunctureCoordUncurried p)
  have hfun : puncturePosition k l s ∘ cylinderPunctureCoordUncurried =
      (fun q : ℝ × ℝ ↦ position (k : ℝ) (l : ℝ) s q.1 q.2) := by
    funext q
    exact puncturePosition_cylinder k l s q.1 q.2
  rw [hfun] at hcomp
  exact (congrArg (fun L : (ℝ × ℝ) →L[ℝ] Ambient ↦ L v) hcomp.fderiv).symm

/-- The candidate coefficient is the actual induced tensor metric, on all
nonzero puncture points and arbitrary real tangent vectors in the complex plane. -/
theorem inner_fderiv_puncturePosition (k l : ℕ) (s : ℝ) (z : ℂ) (hz : z ≠ 0)
    (u v : ℂ) :
    inner ℝ (fderiv ℝ (puncturePosition k l s) z u)
      (fderiv ℝ (puncturePosition k l s) z v) =
      punctureFactor k l s z * inner ℝ u v := by
  let p : ℝ × ℝ := (-Real.log ‖z‖, -Complex.arg z)
  have hzread : cylinderPunctureCoord p.1 p.2 = z := cylinderPunctureCoord_eq_of_nonzero hz
  obtain ⟨a, ha⟩ := cylinderPunctureCoordUncurriedFDeriv_surjective p u
  obtain ⟨b, hb⟩ := cylinderPunctureCoordUncurriedFDeriv_surjective p v
  have hfactor : punctureFactor k l s z * Real.exp (-2*p.1) =
      metricFactor (k : ℝ) (l : ℝ) s p.1 := by
    have h := cylinderMetricFactor_punctureFactor k l s p.1 p.2
    unfold IntrinsicRegularEndDefinition.cylinderMetricFactor at h
    rw [hzread] at h
    exact h
  rw [← ha, ← hb, ← hzread, fderiv_puncturePosition_cylinder,
    fderiv_puncturePosition_cylinder, inner_fderiv_position,
    real_inner_cylinderPunctureCoordUncurriedFDeriv_apply, hzread, ← mul_assoc, hfactor]

/-- Nondegeneracy of the actual puncture-position differential follows from
its positive Gram coefficient, at every nonzero point. -/
theorem fderiv_puncturePosition_injective (k l : ℕ) (s : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (z : ℂ) (hz : z ≠ 0) :
    Function.Injective (fderiv ℝ (puncturePosition k l s) z) := by
  intro u v huv
  have h := inner_fderiv_puncturePosition k l s z hz (u-v) (u-v)
  rw [map_sub, huv, sub_self, inner_zero_left] at h
  have hp := punctureFactor_pos k l s hk hl hs z hz
  have hzero : inner ℝ (u-v) (u-v) = 0 := by nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Every literal ambient coordinate is harmonic on the actual puncture
plane. Both growing poles and conjugated decaying powers are included. -/
theorem harmonicAt_punctureCoordinates (k l : ℕ) (s : ℝ) (z : ℂ) (hz : z ≠ 0)
    (i : Fin 4) : HarmonicAt (fun w : ℂ ↦ punctureCoordinates k l s w i) z := by
  have hil : AnalyticAt ℂ (fun w : ℂ ↦ (w⁻¹)^l) z := (analyticAt_id.inv hz).pow l
  have hik : AnalyticAt ℂ (fun w : ℂ ↦ (w⁻¹)^k) z := (analyticAt_id.inv hz).pow k
  have hpl : AnalyticAt ℂ (fun w : ℂ ↦ w^l) z := analyticAt_id.pow l
  have hpk : AnalyticAt ℂ (fun w : ℂ ↦ w^k) z := analyticAt_id.pow k
  fin_cases i
  · change HarmonicAt (fun w : ℂ ↦ s*(k : ℝ)/2 * ((w⁻¹)^l - star (w^l)).re) z
    have h : HarmonicAt (fun w : ℂ ↦ s*(k : ℝ)/2 *
        (((w⁻¹)^l).re - (w^l).re)) z :=
      (hil.harmonicAt_re.sub hpl.harmonicAt_re).const_smul
    simpa only [Complex.sub_re, Complex.star_def, Complex.conj_re] using h
  · change HarmonicAt (fun w : ℂ ↦ s*(k : ℝ)/2 * ((w⁻¹)^l - star (w^l)).im) z
    have h : HarmonicAt (fun w : ℂ ↦ s*(k : ℝ)/2 *
        (((w⁻¹)^l).im + (w^l).im)) z :=
      (hil.harmonicAt_im.add hpl.harmonicAt_im).const_smul
    simpa only [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add] using h
  · change HarmonicAt (fun w : ℂ ↦ s*(l : ℝ)/2 * ((w⁻¹)^k + star (w^k)).re) z
    have h : HarmonicAt (fun w : ℂ ↦ s*(l : ℝ)/2 *
        (((w⁻¹)^k).re + (w^k).re)) z :=
      (hik.harmonicAt_re.add hpk.harmonicAt_re).const_smul
    simpa only [Complex.add_re, Complex.star_def, Complex.conj_re] using h
  · change HarmonicAt (fun w : ℂ ↦ s*(l : ℝ)/2 * ((w⁻¹)^k + star (w^k)).im) z
    have h : HarmonicAt (fun w : ℂ ↦ s*(l : ℝ)/2 *
        (((w⁻¹)^k).im - (w^k).im)) z :=
      (hik.harmonicAt_im.sub hpk.harmonicAt_im).const_smul
    simpa only [Complex.add_im, Complex.star_def, Complex.conj_im, ← sub_eq_add_neg] using h

/-- Harmonicity is stated directly for the actual Euclidean ambient position
components, not a separately supplied coordinate family. -/
theorem harmonicAt_puncturePosition_component (k l : ℕ) (s : ℝ) (z : ℂ)
    (hz : z ≠ 0) (i : Fin 4) :
    HarmonicAt (fun w : ℂ ↦ puncturePosition k l s w i) z :=
  harmonicAt_punctureCoordinates k l s z hz i

end SteklovLean.FraserSargentPunctureMetric

/-- info: 'SteklovLean.FraserSargentPunctureMetric.fderiv_position_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureMetric.fderiv_position_apply

/-- info: 'SteklovLean.FraserSargentPunctureMetric.inner_fderiv_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureMetric.inner_fderiv_position

/-- info: 'SteklovLean.FraserSargentPunctureMetric.cylinderPunctureCoordUncurriedFDeriv_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureMetric.cylinderPunctureCoordUncurriedFDeriv_surjective

/-- info: 'SteklovLean.FraserSargentPunctureMetric.fderiv_puncturePosition_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureMetric.fderiv_puncturePosition_cylinder

/-- info: 'SteklovLean.FraserSargentPunctureMetric.inner_fderiv_puncturePosition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureMetric.inner_fderiv_puncturePosition

/-- info: 'SteklovLean.FraserSargentPunctureMetric.fderiv_puncturePosition_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureMetric.fderiv_puncturePosition_injective

/-- info: 'SteklovLean.FraserSargentPunctureMetric.harmonicAt_punctureCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureMetric.harmonicAt_punctureCoordinates

/-- info: 'SteklovLean.FraserSargentPunctureMetric.harmonicAt_puncturePosition_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureMetric.harmonicAt_puncturePosition_component
