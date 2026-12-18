module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The two-dimensional metric identity for a conjugate differential

The second row is the rotation of the actual metric flux of the first.
For a symmetric coefficient matrix of determinant one, its change-of-variables
formula is precisely a scalar identity matrix, with the signed Jacobian factor.
-/

noncomputable section
open Matrix
open scoped BigOperators Matrix
namespace SteklovLean.ConjugateMetricMatrix

/-- The differential rows of a scalar and its metric-flux conjugate. -/
def conjugateRows (A : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![d 0, d 1; -(A 1 0 * d 0 + A 1 1 * d 1), A 0 0 * d 0 + A 0 1 * d 1]

/-- The Jacobian is the exact quadratic pairing of the first derivative
with its original metric flux. -/
theorem det_conjugateRows (A : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ) :
    (conjugateRows A d).det = ∑ i, ∑ j, d i * A i j * d j := by
  simp [conjugateRows, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

/-- No flat metric is assumed: the actual symmetric determinant-one matrix
is transformed by the two explicitly constructed rows. -/
theorem transformed_matrix (A : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ)
    (hs : A 1 0 = A 0 1) (hd : A.det = 1) :
    conjugateRows A d * A * (conjugateRows A d).transpose =
      (conjugateRows A d).det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp only [Matrix.det_fin_two, hs] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugateRows, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.det_fin_two, hs]
  · ring
  · ring
  · ring
  · linear_combination
      (A 0 0 * (d 0)^2 + 2 * A 0 1 * d 0 * d 1 + A 1 1 * (d 1)^2) * hd

/-- The canonical linear normalization at a flat boundary point.  Its first
row is the normal coordinate itself, so this change of variables preserves
the boundary line and each of its two sides. -/
def boundaryNormalizer (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  conjugateRows A ![1, 0]

@[simp] theorem boundaryNormalizer_apply_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) :
    (boundaryNormalizer A).mulVec x 0 = x 0 := by
  simp [boundaryNormalizer, conjugateRows, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Its Jacobian is the normal-normal coefficient of the frozen flux
matrix. -/
theorem det_boundaryNormalizer (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (boundaryNormalizer A).det = A 0 0 := by
  simp [boundaryNormalizer, conjugateRows, Matrix.det_fin_two]

/-- The boundary-preserving normalizer makes every symmetric determinant-one
two-dimensional flux matrix conformally Euclidean. -/
theorem boundaryNormalizer_transformed (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hs : A 1 0 = A 0 1) (hd : A.det = 1) :
    boundaryNormalizer A * A * (boundaryNormalizer A).transpose =
      A 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [boundaryNormalizer, transformed_matrix A ![1, 0] hs hd,
    det_conjugateRows, Fin.sum_univ_two]
  simp

/-- If the normal coefficient is positive, division by the Jacobian gives
the identity matrix exactly. -/
theorem boundaryNormalizer_normalized (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hs : A 1 0 = A 0 1) (hd : A.det = 1) (h00 : 0 < A 0 0) :
    (A 0 0)⁻¹ •
        (boundaryNormalizer A * A * (boundaryNormalizer A).transpose) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [boundaryNormalizer_transformed A hs hd, smul_smul,
    inv_mul_cancel₀ h00.ne', one_smul]

/-- The variable coefficient matrix written in coordinates normalized at
the frozen matrix `A₀`. -/
def boundaryNormalizedMatrix (A₀ A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (A₀ 0 0)⁻¹ •
    (boundaryNormalizer A₀ * A * (boundaryNormalizer A₀).transpose)

/-- The transformed variable coefficient differs from the identity by the
same normalized congruence applied to the original coefficient difference.
This is the exact algebraic error used by boundary freezing. -/
theorem boundaryNormalizedMatrix_sub_one
    (A₀ A : Matrix (Fin 2) (Fin 2) ℝ)
    (hs : A₀ 1 0 = A₀ 0 1) (hd : A₀.det = 1) (h00 : 0 < A₀ 0 0) :
    boundaryNormalizedMatrix A₀ A - (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (A₀ 0 0)⁻¹ •
        (boundaryNormalizer A₀ * (A - A₀) *
          (boundaryNormalizer A₀).transpose) := by
  have hbase := boundaryNormalizer_normalized A₀ hs hd h00
  unfold boundaryNormalizedMatrix
  rw [← hbase]
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply]
  simp only [Fin.sum_univ_two]
  ring

/-- A uniform entrywise amplification factor for the frozen boundary
normalization. -/
def boundaryNormalizationErrorConstant (A₀ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  |(A₀ 0 0)⁻¹| * (1 + |A₀ 1 0| + |A₀ 0 0|) ^ 2

theorem boundaryNormalizationErrorConstant_nonneg
    (A₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ boundaryNormalizationErrorConstant A₀ := by
  unfold boundaryNormalizationErrorConstant
  positivity

/-- Entrywise `ε`-closeness of the original coefficient matrix to its
frozen value implies entrywise `C ε`-closeness of the normalized matrix to
the identity, with one explicit constant for all four entries. -/
theorem norm_boundaryNormalizedMatrix_sub_one_apply_le
    (A₀ A : Matrix (Fin 2) (Fin 2) ℝ)
    (hs : A₀ 1 0 = A₀ 0 1) (hd : A₀.det = 1) (h00 : 0 < A₀ 0 0)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : ∀ k l : Fin 2, ‖A k l - A₀ k l‖ ≤ ε) (i j : Fin 2) :
    ‖(boundaryNormalizedMatrix A₀ A -
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j‖ ≤
      boundaryNormalizationErrorConstant A₀ * ε := by
  rw [boundaryNormalizedMatrix_sub_one A₀ A hs hd h00]
  let B := boundaryNormalizer A₀
  let S := 1 + |A₀ 1 0| + |A₀ 0 0|
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hrow (k : Fin 2) : ∑ l, |B k l| ≤ S := by
    fin_cases k <;>
      simp [B, S, boundaryNormalizer, conjugateRows, Fin.sum_univ_two] <;>
      linarith [abs_nonneg (A₀ 1 0), abs_nonneg (A₀ 0 0)]
  have hterm (k l : Fin 2) :
      ‖B i k * (A k l - A₀ k l) * B j l‖ ≤
        |B i k| * ε * |B j l| := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    gcongr
    simpa only [Real.norm_eq_abs] using hclose k l
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.sub_apply,
    transpose_apply]
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |(A₀ 0 0)⁻¹| *
          |∑ x, (∑ x_1, B i x_1 * (A x_1 x - A₀ x_1 x)) * B j x| ≤
        |(A₀ 0 0)⁻¹| *
          ∑ x, ∑ x_1, |B i x_1| * ε * |B j x| := by
      gcongr
      calc
        _ ≤ ∑ x, ‖(∑ x_1, B i x_1 * (A x_1 x - A₀ x_1 x)) * B j x‖ :=
          norm_sum_le _ _
        _ ≤ ∑ x, ∑ x_1, ‖B i x_1 * (A x_1 x - A₀ x_1 x) * B j x‖ := by
          apply Finset.sum_le_sum
          intro x _
          rw [Finset.sum_mul]
          exact norm_sum_le _ _
        _ ≤ _ := Finset.sum_le_sum fun x _ ↦
          Finset.sum_le_sum fun x_1 _ ↦ hterm x_1 x
    _ = |(A₀ 0 0)⁻¹| * ((∑ k, |B i k|) * (∑ l, |B j l|) * ε) := by
      simp only [Fin.sum_univ_two]
      ring
    _ ≤ |(A₀ 0 0)⁻¹| * (S * S * ε) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hε
      exact mul_le_mul (hrow i) (hrow j)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hS
    _ = boundaryNormalizationErrorConstant A₀ * ε := by
      simp [boundaryNormalizationErrorConstant, S, pow_two]
      ring

/-- The boundary normalizer as an invertible linear coordinate change. -/
def boundaryNormalizerLinearEquiv (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : A 0 0 ≠ 0) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.mk (Matrix.toLin' (boundaryNormalizer A))
    (fun y ↦ ![y 0, (y 1 + A 1 0 * y 0) / A 0 0])
    (by
      intro x
      ext i
      fin_cases i <;>
        simp [Matrix.toLin'_apply, boundaryNormalizer, conjugateRows,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00]
      )
    (by
      intro y
      ext i
      fin_cases i <;>
        simp [Matrix.toLin'_apply, boundaryNormalizer, conjugateRows,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring)

@[simp] theorem boundaryNormalizerLinearEquiv_apply_zero
    (A : Matrix (Fin 2) (Fin 2) ℝ) (h00 : A 0 0 ≠ 0) (x : Fin 2 → ℝ) :
    boundaryNormalizerLinearEquiv A h00 x 0 = x 0 := by
  simp [boundaryNormalizerLinearEquiv, Matrix.toLin'_apply]

end SteklovLean.ConjugateMetricMatrix

/-- info: 'SteklovLean.ConjugateMetricMatrix.conjugateRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateMetricMatrix.conjugateRows

/-- info: 'SteklovLean.ConjugateMetricMatrix.det_conjugateRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateMetricMatrix.det_conjugateRows

/-- info: 'SteklovLean.ConjugateMetricMatrix.transformed_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateMetricMatrix.transformed_matrix

/-- info: 'SteklovLean.ConjugateMetricMatrix.boundaryNormalizedMatrix_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateMetricMatrix.boundaryNormalizedMatrix_sub_one

/-- info: 'SteklovLean.ConjugateMetricMatrix.norm_boundaryNormalizedMatrix_sub_one_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConjugateMetricMatrix.norm_boundaryNormalizedMatrix_sub_one_apply_le
