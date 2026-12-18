module

public import SteklovLean.PMapEigenbasis

@[expose] public section

/-!
# The quadratic form in the genuine eigenfunction basis

Diagonalize the form on the original unbounded domain. The series identity
is derived from the complete Hilbert basis and formal symmetry; no termwise
application of the unbounded operator to an infinite series is assumed.
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.PMapQuadraticForm

open PMapEigenbasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (D : PMapSpectral.SteklovOperator H)

/-- The existing eigenbasis with its proved membership in the original domain. -/
def basisDomain (i : Index D) : D.S.domain :=
  ⟨basis D i, (basis_eigenfunction D i).choose⟩

@[simp] theorem coe_basisDomain (i : Index D) : (basisDomain D i : H) = basis D i := rfl

@[simp] theorem apply_basisDomain (i : Index D) :
    D.S (basisDomain D i) = (i.1 : ℝ) • basis D i := (basis_eigenfunction D i).choose_spec

/-- The shifted form is read on actual domain vectors. -/
def form (τ : ℝ) (x : D.S.domain) : ℝ :=
  inner ℝ (D.S x) (x : H) - τ * ‖(x : H)‖ ^ 2

theorem inner_apply_basis (x : D.S.domain) (i : Index D) :
    inner ℝ (D.S x) (basis D i) = (i.1 : ℝ) * inner ℝ (basis D i) (x : H) := by
  have he := D.symm x (basisDomain D i)
  rw [coe_basisDomain, apply_basisDomain, real_inner_smul_right] at he
  simpa only [real_inner_comm (basis D i)] using he

/-- Parseval gives a convergent series for the unbounded form, including the shift. -/
theorem hasSum_form (τ : ℝ) (x : D.S.domain) :
    HasSum (fun i : Index D ↦ ((i.1 : ℝ) - τ) * (inner ℝ (basis D i) (x : H)) ^ 2)
      (form D τ x) := by
  have h := (basis D).hasSum_inner_mul_inner (D.S x - τ • (x : H)) (x : H)
  have hv : inner ℝ (D.S x - τ • (x : H)) (x : H) = form D τ x := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rfl
  rw [hv] at h
  have he : (fun i : Index D ↦ inner ℝ (D.S x - τ • (x : H)) (basis D i) *
      inner ℝ (basis D i) (x : H)) =
      (fun i : Index D ↦ ((i.1 : ℝ) - τ) * (inner ℝ (basis D i) (x : H)) ^ 2) := by
    funext i
    rw [inner_sub_left, real_inner_smul_left, inner_apply_basis, real_inner_comm (basis D i)]
    ring
  rwa [he] at h

/-- Vanishing below the threshold forces the form to be nonnegative. -/
theorem form_nonneg_of_low_coefficients_zero (τ : ℝ) (x : D.S.domain)
    (hx : ∀ i : Index D, (i.1 : ℝ) < τ → inner ℝ (basis D i) (x : H) = 0) :
    0 ≤ form D τ x := by
  rw [← (hasSum_form D τ x).tsum_eq]
  apply tsum_nonneg
  intro i
  by_cases hi : (i.1 : ℝ) < τ
  · rw [hx i hi, zero_pow (by decide : 2 ≠ 0), mul_zero]
  · exact mul_nonneg (sub_nonneg.mpr (le_of_not_gt hi)) (sq_nonneg _)

/-- All Fourier coefficients vanishing forces the original vector to vanish. -/
theorem eq_zero_of_coefficients_zero (x : H)
    (hx : ∀ i : Index D, inner ℝ (basis D i) x = 0) : x = 0 := by
  apply (basis D).repr.injective
  apply lp.ext
  funext i
  simpa [HilbertBasis.repr_apply_apply] using hx i

/-- Nonzero vectors supported strictly below the threshold have negative form. -/
theorem form_neg_of_high_coefficients_zero (τ : ℝ) (x : D.S.domain) (hx0 : (x : H) ≠ 0)
    (hx : ∀ i : Index D, τ ≤ (i.1 : ℝ) → inner ℝ (basis D i) (x : H) = 0) :
    form D τ x < 0 := by
  have hn (i : Index D) : ((i.1 : ℝ) - τ) * (inner ℝ (basis D i) (x : H)) ^ 2 ≤ 0 := by
    by_cases hi : τ ≤ (i.1 : ℝ)
    · rw [hx i hi, zero_pow (by decide : 2 ≠ 0), mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hi)) (sq_nonneg _)
  have hex : ∃ i : Index D, inner ℝ (basis D i) (x : H) ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (eq_zero_of_coefficients_zero D (x : H) h)
  obtain ⟨i, hi⟩ := hex
  have hlt : (i.1 : ℝ) < τ := lt_of_not_ge (fun h ↦ hi (hx i h))
  exact hasSum_lt hn (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sq_pos_of_ne_zero hi))
    (hasSum_form D τ x) hasSum_zero

end SteklovLean.PMapQuadraticForm

/-- info: 'SteklovLean.PMapQuadraticForm.hasSum_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapQuadraticForm.hasSum_form

/-- info: 'SteklovLean.PMapQuadraticForm.form_nonneg_of_low_coefficients_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapQuadraticForm.form_nonneg_of_low_coefficients_zero
