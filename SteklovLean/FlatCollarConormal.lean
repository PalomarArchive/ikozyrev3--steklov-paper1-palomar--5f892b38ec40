module

public import SteklovLean.BoundaryFourierCompleteness

@[expose] public section

/-!
# The oriented conormal trace on a flat Fourier collar

This module turns the modewise estimate in `BoundaryCircle` into an element of the actual real
`H^(1/2)` Fourier carrier.  The geometric identification of an arbitrary curved boundary collar
with this product model is deliberately not made here.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace SteklovLean.FlatCollarConormal

open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

public theorem memLp_two_finiteHs_of_summable (s : ℝ) (f : κ × ℤ → ℂ)
    (hs : Summable fun p : κ × ℤ =>
      (1 + (p.2 : ℝ) ^ 2) ^ s * ‖f p‖ ^ 2) :
    MemLp f 2 (finiteHsMeasure κ s) := by
  have hmeas : AEStronglyMeasurable f (finiteHsMeasure κ s) :=
    (measurable_of_countable f).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  rw [finiteHsMeasure, integrable_withDensity_iff]
  rw [integrable_count_iff]
  have hpow : ∀ p : κ × ℤ, 0 ≤ (1 + (p.2 : ℝ) ^ 2) ^ s := fun p =>
    Real.rpow_nonneg (by nlinarith [sq_nonneg ((p.2 : ℝ))]) s
  simpa only [finiteJapDensity, ENNReal.toReal_ofReal (hpow _), norm_mul, norm_pow,
    norm_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (hpow _),
    mul_comm] using hs
  · exact measurable_of_countable _
  · filter_upwards [] with p
    simp [finiteJapDensity]

/-- A summable conjugate-symmetric coefficient family defines an actual real `H^(1/2)` element. -/
noncomputable def actualB12OfSummable (f : κ × ℤ → ℂ)
    (hs : Summable fun p : κ × ℤ =>
      (1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖f p‖ ^ 2)
    (hreal : ∀ p, f (p.1, -p.2) = conj (f p)) : B12 κ :=
  ⟨(memLp_two_finiteHs_of_summable (1 / 2 : ℝ) f hs).toLp f, by
    intro p
    have hpt (q : κ × ℤ) :
        ((memLp_two_finiteHs_of_summable (1 / 2 : ℝ) f hs).toLp f) q = f q :=
      finiteHs_ae_eq_pointwise_functions
        ((memLp_two_finiteHs_of_summable (1 / 2 : ℝ) f hs).coeFn_toLp) q
    rw [hpt (p.1, -p.2), hpt p]
    exact hreal p⟩

@[simp] theorem actualB12OfSummable_apply (f : κ × ℤ → ℂ)
    (hs : Summable fun p : κ × ℤ =>
      (1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖f p‖ ^ 2)
    (hreal : ∀ p, f (p.1, -p.2) = conj (f p)) (p : κ × ℤ) :
    (actualB12OfSummable f hs hreal).1 p = f p := by
  exact finiteHs_ae_eq_pointwise_functions
    ((memLp_two_finiteHs_of_summable (1 / 2 : ℝ) f hs).coeFn_toLp) p

/-- The actual `B12` norm is exactly the weighted square-sum used by the collar estimate. -/
theorem norm_sq_actualB12OfSummable (f : κ × ℤ → ℂ)
    (hs : Summable fun p : κ × ℤ =>
      (1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖f p‖ ^ 2)
    (hreal : ∀ p, f (p.1, -p.2) = conj (f p)) :
    ‖actualB12OfSummable f hs hreal‖ ^ 2 =
      ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖f p‖ ^ 2 := by
  change ‖(memLp_two_finiteHs_of_summable (1 / 2 : ℝ) f hs).toLp f‖ ^ 2 = _
  rw [Lp.norm_def, eLpNorm_congr_ae
    (memLp_two_finiteHs_of_summable (1 / 2 : ℝ) f hs).coeFn_toLp]
  rw [(memLp_two_finiteHs_of_summable (1 / 2 : ℝ) f hs).eLpNorm_eq_integral_rpow_norm
    (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  have hI : 0 ≤ ∫ a : κ × ℤ, ‖f a‖ ^ (2 : ℝ) ∂finiteHsMeasure κ (1 / 2) :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have htoReal :
      (ENNReal.ofReal ((∫ a : κ × ℤ, ‖f a‖ ^ (2 : ℝ) ∂finiteHsMeasure κ (1 / 2)) ^
        (1 / 2 : ℝ))).toReal = _ := ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)
  calc
    _ = ((∫ a : κ × ℤ, ‖f a‖ ^ (2 : ℝ) ∂finiteHsMeasure κ (1 / 2)) ^
        (1 / 2 : ℝ)) ^ 2 := congrArg (fun x : ℝ => x ^ 2) htoReal
    _ = ∫ a : κ × ℤ, ‖f a‖ ^ (2 : ℝ) ∂finiteHsMeasure κ (1 / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hI]
      norm_num
    _ = _ := by
      rw [finiteHsMeasure, integral_withDensity_eq_integral_toReal_smul₀
        (measurable_of_countable _).aemeasurable (by
          filter_upwards [] with p
          simp [finiteJapDensity])]
      rw [integral_countable]
      · apply tsum_congr
        intro p
        have hp : 0 ≤ (1 + (p.2 : ℝ) ^ 2) ^ (2 : ℝ)⁻¹ :=
          Real.rpow_nonneg (by nlinarith [sq_nonneg ((p.2 : ℝ))]) _
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        simp [finiteJapDensity, ENNReal.toReal_ofReal hp, mul_comm]
      · rw [integrable_count_iff]
        apply hs.congr
        intro p
        have hp : 0 ≤ (1 + (p.2 : ℝ) ^ 2) ^ (2 : ℝ)⁻¹ :=
          Real.rpow_nonneg (by nlinarith [sq_nonneg ((p.2 : ℝ))]) _
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        simp only [finiteJapDensity, norm_smul, Real.norm_eq_abs,
          ENNReal.toReal_ofReal hp, abs_of_nonneg hp, mul_comm]
        rw [abs_of_nonneg (by positivity)]
        rw [Real.rpow_two]

end SteklovLean.FlatCollarConormal

section AxiomCheck

/-- info: 'SteklovLean.FlatCollarConormal.actualB12OfSummable_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCollarConormal.actualB12OfSummable_apply

/-- info: 'SteklovLean.FlatCollarConormal.norm_sq_actualB12OfSummable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCollarConormal.norm_sq_actualB12OfSummable

end AxiomCheck
