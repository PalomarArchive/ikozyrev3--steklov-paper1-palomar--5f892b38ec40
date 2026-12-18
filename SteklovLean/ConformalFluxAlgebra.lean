module

public import SteklovLean.BasisPairJacobian

@[expose] public section

/-! # Conformal normalization identifies flux with the inverse covector

The inverse matrix is read from the genuine inverse differential. Its left
inverse identity and the normalized metric identity determine the pushed flux.
No inner product on the default normed real coordinate pair is assumed.
-/

noncomputable section
open Module
open scoped BigOperators Matrix
namespace SteklovLean.ConformalFluxAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (b : Basis (Fin 2) ℝ E)

/-- Coordinates of a genuine left inverse multiply the forward matrix to one. -/
theorem inverse_matrix_mul (D : E →L[ℝ] ℝ × ℝ) (K : (ℝ × ℝ) →L[ℝ] E)
    (J : Matrix (Fin 2) (Fin 2) ℝ)
    (hKD : ∀ x, K (D x) = x)
    (hcols : ∀ i, D (b i) = (J 0 i, J 1 i)) :
    (show Matrix (Fin 2) (Fin 2) ℝ from
      fun i j ↦ b.coord i (K (if j = 0 then (1, 0) else (0, 1)))) * J = 1 := by
  have hpair (y : ℝ × ℝ) : y = y.1 • (1, 0) + y.2 • (0, 1) := by ext <;> simp
  ext i j
  change (∑ k, b.coord i (K (if k = 0 then (1, 0) else (0, 1))) * J k j) =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  have h := congrArg (b.coord i) (hKD (b j))
  rw [hcols j, hpair (J 0 j, J 1 j), map_add, map_smul, map_smul,
    map_add, map_smul, map_smul] at h
  simpa [Fin.sum_univ_two, Basis.coord_apply, Finsupp.single_apply, Matrix.one_apply, mul_comm,
    eq_comm] using h

/-- Normalization and an actual left inverse force the inverse transpose. -/
theorem normalized_mul_eq_inverse_transpose
    (J A P : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ)
    (hP : P * J = 1) (hn : r • (J * A * J.transpose) = 1) :
    r • (J * A) = P.transpose := by
  have ht : J.transpose * P.transpose = 1 := by
    rw [← Matrix.transpose_mul, hP, Matrix.transpose_one]
  calc
    r • (J * A) = (r • (J * A)) * (J.transpose * P.transpose) := by rw [ht, Matrix.mul_one]
    _ = (r • (J * A * J.transpose)) * P.transpose := by
      rw [← Matrix.mul_assoc, Matrix.smul_mul]
    _ = P.transpose := by rw [hn, Matrix.one_mul]

/-- The pushed metric flux is exactly the pair of inverse covector readings. -/
theorem flux_eq_inverse_covector (D : E →L[ℝ] ℝ × ℝ) (K : (ℝ × ℝ) →L[ℝ] E)
    (J A : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ)
    (hKD : ∀ x, K (D x) = x)
    (hcols : ∀ i, D (b i) = (J 0 i, J 1 i))
    (hn : r • (J * A * J.transpose) = 1) (q : Fin 2 → ℝ) :
    r • D (∑ i, (∑ j, A i j * q j) • b i) =
      (∑ i, b.coord i (K (1, 0)) * q i, ∑ i, b.coord i (K (0, 1)) * q i) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i j ↦ b.coord i (K (if j = 0 then (1, 0) else (0, 1)))
  have hm := normalized_mul_eq_inverse_transpose J A P r
    (inverse_matrix_mul b D K J hKD hcols) hn
  have he (i j : Fin 2) := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N i j) hm
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply] at he
  apply Prod.ext
  · have h0 := he 0 0
    have h1 := he 0 1
    simp only [P, ite_true] at h0 h1
    simp only [map_add, map_smul, hcols, Fin.sum_univ_two]
    change r * ((A 0 0 * q 0 + A 0 1 * q 1) * J 0 0 +
      (A 1 0 * q 0 + A 1 1 * q 1) * J 0 1) = _
    linear_combination q 0 * h0 + q 1 * h1
  · have h0 := he 1 0
    have h1 := he 1 1
    simp only [P, Fin.reduceEq, ite_false] at h0 h1
    simp only [map_add, map_smul, hcols, Fin.sum_univ_two]
    change r * ((A 0 0 * q 0 + A 0 1 * q 1) * J 1 0 +
      (A 1 0 * q 0 + A 1 1 * q 1) * J 1 1) = _
    linear_combination q 0 * h0 + q 1 * h1

end SteklovLean.ConformalFluxAlgebra

/-- info: 'SteklovLean.ConformalFluxAlgebra.inverse_matrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFluxAlgebra.inverse_matrix_mul

/-- info: 'SteklovLean.ConformalFluxAlgebra.normalized_mul_eq_inverse_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFluxAlgebra.normalized_mul_eq_inverse_transpose

/-- info: 'SteklovLean.ConformalFluxAlgebra.flux_eq_inverse_covector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFluxAlgebra.flux_eq_inverse_covector
