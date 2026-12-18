module

public import SteklovLean.FrozenSmallBeltrami

@[expose] public section

/-! Exact ellipticity and determinant of the frozen normalized coefficient. -/
noncomputable section
open scoped Matrix
namespace SteklovLean.FrozenNormalizedMetric
open ConjugateMetricMatrix

/-- True positive determinant and positive definite coefficient survive the
literal Jacobian-normalized congruence; the matrices are not replaced by identity. -/
theorem properties (A₀ A : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : 0 < A₀ 0 0) (hp : A.PosDef) (hd : A.det = 1) :
    (boundaryNormalizedMatrix A₀ A).PosDef ∧
      (boundaryNormalizedMatrix A₀ A).det = 1 := by
  have hB : IsUnit (boundaryNormalizer A₀) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [det_boundaryNormalizer]
      exact isUnit_iff_ne_zero.mpr h00.ne')
  have hpos : (boundaryNormalizer A₀ * A * (boundaryNormalizer A₀).transpose).PosDef := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using (Matrix.IsUnit.posDef_star_right_conjugate_iff hB).mpr hp
  refine ⟨hpos.smul (inv_pos.mpr h00),?_⟩
  simp only [boundaryNormalizedMatrix, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_mul, Matrix.det_transpose, det_boundaryNormalizer, hd, mul_one]
  field_simp

/-- The actual normalized matrix is symmetric, from its true positivity. -/
theorem symmetric (A₀ A : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : 0 < A₀ 0 0) (hp : A.PosDef) (hd : A.det = 1) :
    boundaryNormalizedMatrix A₀ A 1 0 = boundaryNormalizedMatrix A₀ A 0 1 := by
  have h := (properties A₀ A h00 hp hd).1.isHermitian.apply 0 1
  simpa using h
end SteklovLean.FrozenNormalizedMetric
/-- info: 'SteklovLean.FrozenNormalizedMetric.properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenNormalizedMetric.properties
/-- info: 'SteklovLean.FrozenNormalizedMetric.symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenNormalizedMetric.symmetric
