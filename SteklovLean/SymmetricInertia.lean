module

public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-!
# Positive and negative inertia of a finite-dimensional symmetric operator

The signs are counted in Mathlib's genuine eigenvalue list, which includes
each eigenspace dimension. Vanishing of the negative (positive) eigenbasis
coordinates makes the quadratic form nonnegative (nonpositive).
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.SymmetricInertia

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (M : E →ₗ[ℝ] E) (hM : M.IsSymmetric)

abbrev NegativeIndex := {i : Fin (Module.finrank ℝ E) // hM.eigenvalues rfl i < 0}

abbrev PositiveIndex := {i : Fin (Module.finrank ℝ E) // 0 < hM.eigenvalues rfl i}

/-- The negative inertia, counted with actual eigenvalue multiplicity. -/
def nMinus : ℕ := Nat.card (NegativeIndex M hM)

/-- The positive inertia, counted with actual eigenvalue multiplicity. -/
def nPlus : ℕ := Nat.card (PositiveIndex M hM)

def negativeReading : E →ₗ[ℝ] (NegativeIndex M hM → ℝ) :=
  LinearMap.pi (fun i ↦ (innerSL ℝ (hM.eigenvectorBasis rfl i)).toLinearMap)

def positiveReading : E →ₗ[ℝ] (PositiveIndex M hM → ℝ) :=
  LinearMap.pi (fun i ↦ (innerSL ℝ (hM.eigenvectorBasis rfl i)).toLinearMap)

theorem quadratic_eq_sum (x : E) : inner ℝ (M x) x =
    ∑ i : Fin (Module.finrank ℝ E), hM.eigenvalues rfl i *
      (inner ℝ (hM.eigenvectorBasis rfl i) x) ^ 2 := by
  rw [← (hM.eigenvectorBasis rfl).sum_inner_mul_inner (M x) x]
  apply Finset.sum_congr rfl
  intro i _
  rw [hM x _, hM.apply_eigenvectorBasis rfl i, real_inner_smul_right,
    real_inner_comm (hM.eigenvectorBasis rfl i)]
  change hM.eigenvalues rfl i * inner ℝ (hM.eigenvectorBasis rfl i) x *
    inner ℝ (hM.eigenvectorBasis rfl i) x =
    hM.eigenvalues rfl i * (inner ℝ (hM.eigenvectorBasis rfl i) x) ^ 2
  ring

theorem nonneg_of_negativeReading_zero (x : E) (hx : negativeReading M hM x = 0) :
    0 ≤ inner ℝ (M x) x := by
  rw [quadratic_eq_sum M hM]
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : hM.eigenvalues rfl i < 0
  · have hz : inner ℝ (hM.eigenvectorBasis rfl i) x = 0 := congrFun hx ⟨i, hi⟩
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
  · exact mul_nonneg (le_of_not_gt hi) (sq_nonneg _)

theorem nonpos_of_positiveReading_zero (x : E) (hx : positiveReading M hM x = 0) :
    inner ℝ (M x) x ≤ 0 := by
  rw [quadratic_eq_sum M hM]
  apply Finset.sum_nonpos
  intro i _
  by_cases hi : 0 < hM.eigenvalues rfl i
  · have hz : inner ℝ (hM.eigenvectorBasis rfl i) x = 0 := congrFun hx ⟨i, hi⟩
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)

theorem nMinus_le_finrank : nMinus M hM ≤ Module.finrank ℝ E := by
  classical
  rw [nMinus, Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective (fun i : NegativeIndex M hM ↦ i.val)
    Subtype.val_injective).trans_eq (Fintype.card_fin _)

theorem nPlus_le_finrank : nPlus M hM ≤ Module.finrank ℝ E := by
  classical
  rw [nPlus, Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective (fun i : PositiveIndex M hM ↦ i.val)
    Subtype.val_injective).trans_eq (Fintype.card_fin _)

/-- The eigenvalue list underlying the inertia has exactly the true multiplicities. -/
theorem eigenvalues_multiplicity (s : ℝ) :
    Nat.card {i : Fin (Module.finrank ℝ E) // hM.eigenvalues rfl i = s} =
      Module.finrank ℝ (Module.End.eigenspace M s) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hM.card_filter_eigenvalues_eq rfl s

/-- Nonzero eigenvalues count the rank, by the zero multiplicity and rank-nullity. -/
theorem nonzero_eigenvalues_card :
    Nat.card {i : Fin (Module.finrank ℝ E) // hM.eigenvalues rfl i ≠ 0} =
      Module.finrank ℝ (LinearMap.range M) := by
  classical
  have hz := eigenvalues_multiplicity M hM 0
  rw [Module.End.eigenspace_zero] at hz
  have hr := M.finrank_range_add_finrank_ker
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, hz]
  omega

theorem nMinus_le_rank : nMinus M hM ≤ Module.finrank ℝ (LinearMap.range M) := by
  classical
  rw [← nonzero_eigenvalues_card M hM, nMinus, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective
    (fun i : NegativeIndex M hM ↦ (⟨i.val, ne_of_lt i.property⟩ :
      {i : Fin (Module.finrank ℝ E) // hM.eigenvalues rfl i ≠ 0}))
    (fun i j h ↦ Subtype.ext (congrArg
      (fun z : {i : Fin (Module.finrank ℝ E) // hM.eigenvalues rfl i ≠ 0} ↦ z.val) h))

theorem nPlus_le_rank : nPlus M hM ≤ Module.finrank ℝ (LinearMap.range M) := by
  classical
  rw [← nonzero_eigenvalues_card M hM, nPlus, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective
    (fun i : PositiveIndex M hM ↦ (⟨i.val, ne_of_gt i.property⟩ :
      {i : Fin (Module.finrank ℝ E) // hM.eigenvalues rfl i ≠ 0}))
    (fun i j h ↦ Subtype.ext (congrArg
      (fun z : {i : Fin (Module.finrank ℝ E) // hM.eigenvalues rfl i ≠ 0} ↦ z.val) h))

end SteklovLean.SymmetricInertia

/-- info: 'SteklovLean.SymmetricInertia.nonneg_of_negativeReading_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SymmetricInertia.nonneg_of_negativeReading_zero

/-- info: 'SteklovLean.SymmetricInertia.eigenvalues_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SymmetricInertia.eigenvalues_multiplicity
