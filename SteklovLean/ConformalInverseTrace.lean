module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-! # Minimal graph traces in actual inverse conformal coordinates

The inverse is a genuine left inverse of the forward derivative. Its matrix
is therefore determined, and the original graph cofactor equation forces the
trace in the inverse coordinate directions to vanish.
-/
noncomputable section
open InnerProductSpace
open scoped BigOperators Matrix RealInnerProductSpace
namespace SteklovLean.ConformalInverseTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The original graph cofactor equation gives zero trace in the actual
inverse conformal directions; no new inverse tensor equation is assumed. -/
theorem trace_eq_zero (b : OrthonormalBasis (Fin 2) ℝ E)
    (q : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ a d, B a d = B d a) (L K : E →L[ℝ] E) (hKL : ∀ a, K (L a) = a)
    (c : ℝ) (hm : ∀ a d, inner ℝ (L a) (L d) = c * (inner ℝ a d + q a * q d))
    (hz : (1 + (q (b 1)) ^ 2) * B (b 0) (b 0) -
      2 * q (b 0) * q (b 1) * B (b 0) (b 1) +
      (1 + (q (b 0)) ^ 2) * B (b 1) (b 1) = 0) :
    B (K (b 0)) (K (b 0)) + B (K (b 1)) (K (b 1)) = 0 := by
  let J := LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap
  let P := LinearMap.toMatrix b.toBasis b.toBasis K.toLinearMap
  have hcomp : K.toLinearMap.comp L.toLinearMap = LinearMap.id := by
    ext a
    exact hKL a
  have hPJ : P * J = 1 := by
    rw [← LinearMap.toMatrix_comp, hcomp, LinearMap.toMatrix_id]
  have hP : P = J⁻¹ := (Matrix.inv_eq_left_inv hPJ).symm
  have hread (A : E →L[ℝ] E) (i j : Fin 2) :
      LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap i j = b.repr (A (b j)) i := by
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis_repr_apply]
  have hgram (i j : Fin 2) :
      J 0 i * J 0 j + J 1 i * J 1 j = c * (inner ℝ (b i) (b j) + q (b i) * q (b j)) := by
    have h := b.sum_inner_mul_inner (L (b i)) (L (b j))
    simpa only [J, hread, b.repr_apply_apply, Fin.sum_univ_two, real_inner_comm, hm] using h
  have h00 := hgram 0 0
  have h11 := hgram 1 1
  have h01 := hgram 0 1
  rw [b.inner_eq_one] at h00 h11
  rw [b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), zero_add] at h01
  have hK (i : Fin 2) : K (b i) = P 0 i • b 0 + P 1 i • b 1 := by
    simp only [P, hread]
    exact (b.sum_repr (K (b i))).symm.trans (by rw [Fin.sum_univ_two])
  rw [hK 0, hK 1, hP, Matrix.inv_def, Matrix.adjugate_fin_two]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, map_add, map_smul, add_apply, smul_apply]
  rw [hB (b 1) (b 0)]
  calc
    _ = (Ring.inverse J.det) ^ 2 *
        ((J 0 1 * J 0 1 + J 1 1 * J 1 1) * B (b 0) (b 0) -
          2 * (J 0 0 * J 0 1 + J 1 0 * J 1 1) * B (b 0) (b 1) +
          (J 0 0 * J 0 0 + J 1 0 * J 1 0) * B (b 1) (b 1)) := by ring
    _ = (Ring.inverse J.det) ^ 2 * c *
        ((1 + (q (b 1)) ^ 2) * B (b 0) (b 0) -
          2 * q (b 0) * q (b 1) * B (b 0) (b 1) +
          (1 + (q (b 0)) ^ 2) * B (b 1) (b 1)) := by rw [h00, h11, h01]; ring
    _ = 0 := by rw [hz, mul_zero]

end SteklovLean.ConformalInverseTrace

/-- info: 'SteklovLean.ConformalInverseTrace.trace_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalInverseTrace.trace_eq_zero
