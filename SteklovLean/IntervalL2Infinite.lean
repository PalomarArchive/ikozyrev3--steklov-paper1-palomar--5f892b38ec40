module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace SteklovLean.IntervalL2Infinite

variable (a b : ℝ)

/-- Every polynomial is in L2 on an actual compact interval. -/
theorem polynomial_memLp (p : Polynomial ℝ) :
    MemLp (fun t ↦ p.eval t) 2 (volume.restrict (Icc a b)) := by
  have hcont : Continuous (fun t ↦ p.eval t) := p.continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  apply MemLp.of_bound hcont.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hB t ht

/-- Polynomials enter the real L2 quotient by their literal values. -/
def polynomialMap : Polynomial ℝ →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) where
  toFun p := (polynomial_memLp a b p).toLp (fun t ↦ p.eval t)
  map_add' p q := by
    apply Lp.ext
    filter_upwards [(polynomial_memLp a b (p + q)).coeFn_toLp,
      (polynomial_memLp a b p).coeFn_toLp, (polynomial_memLp a b q).coeFn_toLp,
      Lp.coeFn_add ((polynomial_memLp a b p).toLp _) ((polynomial_memLp a b q).toLp _)]
      with t hpq hp hq hadd
    rw [hpq, hadd, Pi.add_apply, hp, hq, Polynomial.eval_add]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [(polynomial_memLp a b (c • p)).coeFn_toLp,
      (polynomial_memLp a b p).coeFn_toLp,
      Lp.coeFn_smul c ((polynomial_memLp a b p).toLp _)] with t hcp hp hsmul
    simp only [RingHom.id_apply]
    rw [hcp, hsmul, Pi.smul_apply, hp]
    simp

/-- Positive interval length prevents distinct polynomials from becoming
equal in the L2 quotient: continuity removes the null set on the interior. -/
theorem polynomialMap_injective (hab : a < b) : Injective (polynomialMap a b) := by
  intro p q hpq
  have hp := (polynomial_memLp a b p).coeFn_toLp
  have hq := (polynomial_memLp a b q).coeFn_toLp
  change polynomialMap a b p = polynomialMap a b q at hpq
  have he : (fun t ↦ p.eval t) =ᵐ[volume.restrict (Icc a b)] (fun t ↦ q.eval t) := by
    have hp' : (polynomialMap a b p : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
        (fun t ↦ p.eval t) := hp
    rw [hpq] at hp'
    exact hp'.symm.trans hq
  have ho : EqOn (fun t ↦ p.eval t) (fun t ↦ q.eval t) (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self he)
      isOpen_Ioo p.continuous.continuousOn q.continuous.continuousOn
  exact p.eq_of_infinite_eval_eq q ((Set.Ioo_infinite hab).mono ho)

/-- The full real L2 space of every interval of positive length is infinite
dimensional. No Fourier identification or spectral theorem is used. -/
theorem not_finiteDimensional (hab : a < b) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Icc a b))) := by
  intro hfinite
  let : FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Icc a b))) := hfinite
  exact Polynomial.not_finite (FiniteDimensional.of_injective
    (polynomialMap a b) (polynomialMap_injective a b hab))

end SteklovLean.IntervalL2Infinite

/-- info: 'SteklovLean.IntervalL2Infinite.polynomial_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntervalL2Infinite.polynomial_memLp

/-- info: 'SteklovLean.IntervalL2Infinite.polynomialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntervalL2Infinite.polynomialMap

/-- info: 'SteklovLean.IntervalL2Infinite.polynomialMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntervalL2Infinite.polynomialMap_injective

/-- info: 'SteklovLean.IntervalL2Infinite.not_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntervalL2Infinite.not_finiteDimensional
