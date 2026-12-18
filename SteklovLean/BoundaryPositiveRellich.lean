module

public import SteklovLean.BoundaryRellichEmbedding

@[expose] public section

/-! # Compact Fourier inclusion for every strictly positive Sobolev order

The coefficient-preserving inclusion factors through a diagonal sequence
multiplier tending to zero. This includes the scalar H¹/² trace space.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace SteklovLean.BoundaryPositiveRellich
open BoundaryCircle

variable {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]

def weight (s : ℝ) (p : κ × ℤ) : ℝ := (1 + (p.2 : ℝ) ^ 2) ^ (s / 2)

theorem weight_sq (s : ℝ) (p : κ × ℤ) : weight s p ^ 2 = (1 + (p.2 : ℝ) ^ 2) ^ s := by
  rw [weight, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem norm_weight_smul_sq (s : ℝ) (p : κ × ℤ) (z : ℂ) :
    ‖weight s p • z‖ ^ 2 = (1 + (p.2 : ℝ) ^ 2) ^ s * ‖z‖ ^ 2 := by
  have hw : 0 ≤ weight s p := Real.rpow_nonneg (by positivity) _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw,
    mul_pow, weight_sq]

private theorem weighted_mem (s : ℝ) (f : FiniteHs κ s) :
    Memℓp (fun p : κ × ℤ ↦ weight s p • (f p : ℂ)) 2 := by
  refine memℓp_gen ?_
  refine (summable_finiteHs_weight f).congr (fun p ↦ ?_)
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two]
  exact (norm_weight_smul_sq s p (f p)).symm

/-- Isometric weighting of the genuine coefficients, as a bounded real map. -/
def weightedLM (s : ℝ) : FiniteHs κ s →ₗ[ℝ] lp (fun _ : κ × ℤ ↦ ℂ) 2 where
  toFun f := ⟨fun p ↦ weight s p • (f p : ℂ), by exact weighted_mem s f⟩
  map_add' f g := by
    apply lp.ext
    funext p
    change weight s p • (f + g) p = weight s p • f p + weight s p • g p
    rw [finiteHs_ae_eq_pointwise_functions (Lp.coeFn_add f g) p, Pi.add_apply, smul_add]
  map_smul' r f := by
    apply lp.ext
    funext p
    change weight s p • (r • f) p = r • (weight s p • f p)
    rw [finiteHs_ae_eq_pointwise_functions (Lp.coeFn_smul r f) p, Pi.smul_apply, smul_comm]

theorem weightedLM_norm_le (s : ℝ) (f : FiniteHs κ s) : ‖weightedLM s f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (fun t ↦ ?_)
  calc
    _ = ∑ p ∈ t, (1 + (p.2 : ℝ) ^ 2) ^ s * ‖f p‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two]
      exact norm_weight_smul_sq s p (f p)
    _ ≤ ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ s * ‖f p‖ ^ 2 :=
      Summable.sum_le_tsum t (fun p _ ↦ by positivity) (summable_finiteHs_weight f)
    _ = ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [← norm_sq_finiteHs_eq_tsum]
      norm_num [Real.rpow_two]

def weightedCLM (s : ℝ) : FiniteHs κ s →L[ℝ] lp (fun _ : κ × ℤ ↦ ℂ) 2 :=
  (weightedLM s).mkContinuous 1 (weightedLM_norm_le s)

theorem weightedCLM_apply (s : ℝ) (f : FiniteHs κ s) (p : κ × ℤ) :
    weightedCLM s f p = weight s p • (f p : ℂ) := rfl

private theorem inv_bound {s : ℝ} (hs : 0 ≤ s) (p : κ × ℤ) : |japInv p.2 ^ s| ≤ 1 := by
  rw [abs_of_nonneg (Real.rpow_nonneg (by unfold japInv; positivity) _)]
  exact Real.rpow_le_one (by unfold japInv; positivity)
    ((le_abs_self _).trans (japInv_le_one p.2)) hs

private theorem weight_mul_inv (s : ℝ) (p : κ × ℤ) : weight s p * japInv p.2 ^ s = 1 := by
  rw [weight, japInv, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
  convert Real.rpow_zero (1 + (p.2 : ℝ) ^ 2) using 1 <;> congr 1 <;> ring

/-- Compactness for every positive order, including order one half. -/
theorem isCompact_inclusion {s : ℝ} (hs : 0 < s) :
    IsCompactOperator (finiteHsInclusion (κ := κ) hs.le) := by
  let D := ComplexDiag.cdiagCLM (fun p : κ × ℤ ↦ japInv p.2 ^ s) 1
    (inv_bound hs.le) zero_le_one
  have hD : IsCompactOperator D :=
    ComplexDiag.isCompactOperator_cdiagCLM (inv_bound hs.le) zero_le_one
      (tendsto_japInv_component.rpow_const_nhds_zero hs)
  let Q : lp (fun _ : κ × ℤ ↦ ℂ) 2 →L[ℝ] FiniteHs κ 0 :=
    ((finiteHsZeroEquivLp κ).symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
  have H := (hD.comp_clm (weightedCLM (κ := κ) s)).clm_comp Q
  have he : (fun f : FiniteHs κ s ↦ Q (D (weightedCLM s f))) = finiteHsInclusion hs.le := by
    funext f
    apply (finiteHsZeroEquivLp κ).injective
    change (finiteHsZeroEquivLp κ) ((finiteHsZeroEquivLp κ).symm (D (weightedCLM s f))) = _
    rw [(finiteHsZeroEquivLp κ).apply_symm_apply]
    apply lp.ext
    funext p
    rw [finiteHsZeroEquivLp_apply, finiteHsInclusion_apply]
    change japInv p.2 ^ s • (weight s p • (f p : ℂ)) = f p
    rw [smul_smul, mul_comm, weight_mul_inv, one_smul]
  exact he ▸ H

/-- The same compact inclusion on real, conjugate-symmetric coefficients. -/
theorem isCompact_real_inclusion {s : ℝ} (hs : 0 < s) :
    IsCompactOperator (conjugateSymmetricFiniteHsInclusion (κ := κ) hs.le) := by
  have H := (isCompact_inclusion (κ := κ) hs).comp_clm
    (conjugateSymmetricSubmodule (κ := κ) (s := s)).subtypeL
  exact H.codRestrict (V := conjugateSymmetricSubmodule (κ := κ) (s := (0 : ℝ)))
    (fun x ↦ conjugateSymmetricFiniteHsInclusion_mem hs.le x) isClosed_conjugateSymmetricSubmodule

end SteklovLean.BoundaryPositiveRellich

/-- info: 'SteklovLean.BoundaryPositiveRellich.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPositiveRellich.weight

/-- info: 'SteklovLean.BoundaryPositiveRellich.weight_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPositiveRellich.weight_sq

/-- info: 'SteklovLean.BoundaryPositiveRellich.norm_weight_smul_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPositiveRellich.norm_weight_smul_sq

/-- info: 'SteklovLean.BoundaryPositiveRellich.weightedLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPositiveRellich.weightedLM

/-- info: 'SteklovLean.BoundaryPositiveRellich.weightedLM_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPositiveRellich.weightedLM_norm_le

/-- info: 'SteklovLean.BoundaryPositiveRellich.weightedCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPositiveRellich.weightedCLM

/-- info: 'SteklovLean.BoundaryPositiveRellich.weightedCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPositiveRellich.weightedCLM_apply

/-- info: 'SteklovLean.BoundaryPositiveRellich.isCompact_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPositiveRellich.isCompact_inclusion

/-- info: 'SteklovLean.BoundaryPositiveRellich.isCompact_real_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPositiveRellich.isCompact_real_inclusion
