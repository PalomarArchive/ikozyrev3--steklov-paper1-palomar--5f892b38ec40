module

public import SteklovLean.ConjugateMetricMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Exact two-dimensional covariance under scaled frozen normalization. -/
noncomputable section
open Matrix
open scoped Matrix
namespace SteklovLean.NormalizedAffineMetricCovariance

def compositeMatrix (J B : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) := t⁻¹ • (J*B)

/-- The two-dimensional scale appears TWICE in the actual Jacobian. -/
theorem determinant (J B : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (compositeMatrix J B t).det = (t⁻¹)^2 * (J.det*B.det) := by
  simp [compositeMatrix,Matrix.det_smul,Matrix.det_mul]

/-- Exact signed Jacobian normalization commutes with affine scaling and
frozen coordinate congruence. All carriers and nonzero factors are explicit. -/
theorem covariance (J B A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (hJ : J.det ≠ 0) (hB : B.det ≠ 0) (ht : t ≠ 0) :
    (compositeMatrix J B t).det⁻¹ •
      (compositeMatrix J B t * A * (compositeMatrix J B t).transpose) =
    J.det⁻¹ • (J * (B.det⁻¹ • (B*A*B.transpose)) * J.transpose) := by
  simp only [compositeMatrix,Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,
    Matrix.transpose_smul,Matrix.transpose_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Matrix.mul_assoc]
  have hc : ((t⁻¹)^2 * (J.det*B.det))⁻¹ * (t⁻¹*t⁻¹) = J.det⁻¹*B.det⁻¹ := by
    field_simp
    <;> ring
  rw [hc]

/-- Normalized conformality of an actual normalized chart transfers to the
original coefficient under the exact composite matrix. -/
theorem transfer (A₀ A J : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (h00 : A₀ 0 0 ≠ 0) (hJ : J.det ≠ 0) (ht : t ≠ 0)
    (hconformal : J.det⁻¹ • (J * ConjugateMetricMatrix.boundaryNormalizedMatrix A₀ A *
      J.transpose) = 1) :
    (compositeMatrix J (ConjugateMetricMatrix.boundaryNormalizer A₀) t).det⁻¹ •
      (compositeMatrix J (ConjugateMetricMatrix.boundaryNormalizer A₀) t * A *
        (compositeMatrix J (ConjugateMetricMatrix.boundaryNormalizer A₀) t).transpose) = 1 := by
  rw [covariance J _ A t hJ (by rwa [ConjugateMetricMatrix.det_boundaryNormalizer]) ht,
    ConjugateMetricMatrix.det_boundaryNormalizer]
  exact hconformal

end SteklovLean.NormalizedAffineMetricCovariance
/-- info: 'SteklovLean.NormalizedAffineMetricCovariance.determinant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalizedAffineMetricCovariance.determinant
/-- info: 'SteklovLean.NormalizedAffineMetricCovariance.covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalizedAffineMetricCovariance.covariance
/-- info: 'SteklovLean.NormalizedAffineMetricCovariance.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalizedAffineMetricCovariance.transfer
