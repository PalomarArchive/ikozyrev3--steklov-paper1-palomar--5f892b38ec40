module

public import SteklovLean.ScaledPeriodicJetEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
# Finite-period control of scaled circle readings

A compact chart need not fit inside one prescribed Fourier window.  This module proves the
correct replacement: a nonnegative periodic energy integrated over any set contained in `n`
centered fundamental windows is bounded by `n` copies of its one-window energy.  The specialization
to an `L²` circle reading then uses the exact normalized-Haar factor from
`ScaledPeriodicJetEnergy`.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace SteklovLean.PeriodicWindowEnergy

open BoundaryInverseParameter BoundaryRealL2
open ScaledPeriodicJetEnergy

/-- The physical inverse-angle map has physical period `2 * scale * π`. -/
theorem angleParameter_periodic {scale : ℝ} (hscale : 0 < scale) :
    Periodic (angleParameter scale) (2 * (scale * Real.pi)) := by
  intro t
  unfold angleParameter
  have he : (t + 2 * (scale * Real.pi)) / scale + Real.pi =
      (t / scale + Real.pi) + 2 * Real.pi := by
    field_simp
    ring
  rw [he]
  exact AddCircle.coe_add_period _ _

/-- A periodic integral over `n` centered periods is exactly `n` times the integral over one
centered period. -/
theorem integral_Icc_n_periods (q : ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (hper : Periodic q (2 * T))
    (hint : IntervalIntegrable q volume (-T) T) (n : ℕ) :
    (∫ t in Icc (-(n * T)) (n * T), q t) =
      n * ∫ t in Icc (-T) T, q t := by
  have hperiod : (2 * T) ≠ 0 := by positivity
  have hbase : IntervalIntegrable q volume (-T) (-T + 2 * T) := by
    convert hint using 1 <;> ring
  have hall : ∀ a b : ℝ, IntervalIntegrable q volume a b :=
    hper.intervalIntegrable hperiod hbase
  have hn : (0 : ℝ) ≤ n * T := mul_nonneg (Nat.cast_nonneg n) hT.le
  rw [← restrict_Ioc_eq_restrict_Icc, ← restrict_Ioc_eq_restrict_Icc]
  rw [← intervalIntegral.integral_of_le (neg_le_self hn),
      ← intervalIntegral.integral_of_le (neg_le_self hT.le)]
  have hz := hper.intervalIntegral_add_zsmul_eq (n : ℤ) (-(n * T)) hall
  have hshift := hper.intervalIntegral_add_eq (-(n * T)) (-T)
  rw [hshift] at hz
  norm_num at hz ⊢
  convert hz using 1 <;> ring_nf

/-- Restricting a nonnegative periodic energy to an arbitrary subset of `n` centered periods costs
at most the factor `n`. -/
theorem setIntegral_le_n_periods (q : ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (hper : Periodic q (2 * T))
    (hint : IntervalIntegrable q volume (-T) T) (hnonneg : ∀ t, 0 ≤ q t)
    {K : Set ℝ} (n : ℕ) (hsub : K ⊆ Icc (-(n * T)) (n * T)) :
    (∫ t in K, q t) ≤ n * ∫ t in Icc (-T) T, q t := by
  have hperiod : (2 * T) ≠ 0 := by positivity
  have hbase : IntervalIntegrable q volume (-T) (-T + 2 * T) := by
    convert hint using 1 <;> ring
  have hall : ∀ a b : ℝ, IntervalIntegrable q volume a b :=
    hper.intervalIntegrable hperiod hbase
  have hbig : IntegrableOn q (Icc (-(n * T)) (n * T)) := by
    change Integrable q (volume.restrict (Icc (-(n * T)) (n * T)))
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (hall _ _).1
  calc
    (∫ t in K, q t) ≤ ∫ t in Icc (-(n * T)) (n * T), q t :=
      setIntegral_mono_set hbig (.of_forall hnonneg) (.of_forall hsub)
    _ = n * ∫ t in Icc (-T) T, q t :=
      integral_Icc_n_periods q hT hper hint n

/-- Every compact physical tangential range is contained in finitely many centered periods. -/
theorem exists_nat_window_cover {K : Set ℝ} (hK : IsCompact K) {T : ℝ} (hT : 0 < T) :
    ∃ n : ℕ, 0 < n ∧ K ⊆ Icc (-(n * T)) (n * T) := by
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_nat_ge (R / T)
  have hnT : R ≤ n * T := by
    exact (div_le_iff₀ hT).mp hn
  have hnpos : 0 < n := by
    by_contra hz
    simp only [not_lt, Nat.le_zero] at hz
    subst n
    simp only [Nat.cast_zero, zero_mul] at hnT
    linarith
  refine ⟨n, hnpos, fun t ht ↦ ?_⟩
  have habs : |t| ≤ R := by
    simpa only [Real.norm_eq_abs] using hbound t ht
  exact (abs_le.mp (habs.trans hnT))

/-- Any `L²` circle reading pulled back to a compact physical range contained in `n` centered
windows has the explicit `n * 2π * scale` energy bound. -/
theorem integral_norm_sq_comp_angleParameter_le_n
    {G : Type*} [NormedAddCommGroup G] {scale : ℝ} (hscale : 0 < scale)
    (F : Lp G 2 CircleMeasure) {K : Set ℝ} (n : ℕ)
    (hsub : K ⊆ Icc (-(n * (scale * Real.pi))) (n * (scale * Real.pi))) :
    (∫ t in K, ‖F (angleParameter scale t)‖ ^ 2) ≤
      n * ((2 * Real.pi * scale) * ∫ θ, ‖F θ‖ ^ 2 ∂CircleMeasure) := by
  let q : ℝ → ℝ := fun t ↦ ‖F (angleParameter scale t)‖ ^ 2
  have hT : 0 < scale * Real.pi := mul_pos hscale Real.pi_pos
  have hper : Periodic q (2 * (scale * Real.pi)) := by
    intro t
    unfold q
    rw [angleParameter_periodic hscale t]
  have hcircle : Integrable (fun θ ↦ ‖F θ‖ ^ 2) CircleMeasure :=
    (Lp.memLp F).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hmapint : Integrable (fun θ ↦ ‖F θ‖ ^ 2)
      (Measure.map (angleParameter scale)
        (volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi)))) := by
    rw [map_angleParameter_window hscale]
    exact hcircle.smul_measure (by finiteness)
  have hcomp : Integrable q
      (volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi))) := by
    exact (integrable_map_measure hmapint.aestronglyMeasurable
      (angleParameter_measurable scale).aemeasurable).mp hmapint
  have hint : IntervalIntegrable q volume (-(scale * Real.pi)) (scale * Real.pi) := by
    rw [intervalIntegrable_iff, uIoc_of_le (neg_le_self hT.le)]
    apply hcomp.mono_measure
    convert Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume) using 1 <;> ring
  calc
    (∫ t in K, ‖F (angleParameter scale t)‖ ^ 2) ≤
        n * ∫ t in Icc (-(scale * Real.pi)) (scale * Real.pi), q t :=
      setIntegral_le_n_periods q hT hper hint (fun _ ↦ sq_nonneg _) n hsub
    _ = n * ((2 * Real.pi * scale) *
        ∫ θ, ‖F θ‖ ^ 2 ∂CircleMeasure) := by
      unfold q
      rw [show -(scale * Real.pi) = -scale * Real.pi by ring,
        integral_norm_sq_comp_angleParameter_window hscale F
        (Lp.stronglyMeasurable F).aestronglyMeasurable]

end SteklovLean.PeriodicWindowEnergy

section AxiomCheck

/-- info: 'SteklovLean.PeriodicWindowEnergy.angleParameter_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicWindowEnergy.angleParameter_periodic

/-- info: 'SteklovLean.PeriodicWindowEnergy.integral_Icc_n_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicWindowEnergy.integral_Icc_n_periods

/-- info: 'SteklovLean.PeriodicWindowEnergy.setIntegral_le_n_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicWindowEnergy.setIntegral_le_n_periods

/-- info: 'SteklovLean.PeriodicWindowEnergy.exists_nat_window_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicWindowEnergy.exists_nat_window_cover

/-- info: 'SteklovLean.PeriodicWindowEnergy.integral_norm_sq_comp_angleParameter_le_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicWindowEnergy.integral_norm_sq_comp_angleParameter_le_n

end AxiomCheck
